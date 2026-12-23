//! What a commit's trees add against other trees, and exact content sizes, independent of
//! intent policy.
//!
//! Every raw tree side is read, including directory sides of conflicts, and only where a
//! subtree differs from the trees it is compared with: the cost follows the difference, not
//! the size of the tree or of the history.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Arc;

use jj_lib::backend::CommitId;
use jj_lib::backend::FileId;
use jj_lib::backend::SymlinkId;
use jj_lib::backend::TreeId;
use jj_lib::backend::TreeValue;
use jj_lib::merge::Merge;
use jj_lib::object_id::ObjectId as _;
use jj_lib::repo_path::RepoPath;
use jj_lib::repo_path::RepoPathBuf;
use jj_lib::repo_path::RepoPathComponent;
use jj_lib::store::Store;
use jj_lib::tree::Tree;
use pollster::FutureExt as _;

use super::NodeError;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct FileVersion {
    pub(super) path: RepoPathBuf,
    pub(super) id: ContentId,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum ContentId {
    File(FileId),
    Symlink(SymlinkId),
    Submodule(CommitId),
}

impl ContentId {
    fn of(value: &TreeValue) -> Option<Self> {
        match value {
            TreeValue::File { id, .. } => Some(Self::File(id.clone())),
            TreeValue::Symlink(id) => Some(Self::Symlink(id.clone())),
            TreeValue::GitSubmodule(id) => Some(Self::Submodule(id.clone())),
            TreeValue::Tree(_) => None,
        }
    }
}

/// The distinct raw sides of a tree, adds and removes alike.
pub(super) fn sides(tree_ids: &Merge<TreeId>) -> BTreeSet<TreeId> {
    tree_ids.iter().cloned().collect()
}

/// What a commit adds against the trees it is compared with.
#[derive(Default)]
pub(super) struct Added {
    /// Versions in the commit's trees that none of the others have at the same path.
    pub(super) versions: BTreeSet<FileVersion>,
    /// Content that a free other has at a path where the commit doesn't: the hub has or gets
    /// it anyway, so a new path to it costs no bytes.
    pub(super) free: BTreeSet<ContentId>,
}

/// A directory still to compare: the tree ids each side has there.
struct Level {
    dir: RepoPathBuf,
    mine: BTreeSet<TreeId>,
    others: BTreeSet<TreeId>,
    free: BTreeSet<TreeId>,
}

/// Group the paths once for all the trees that need checking.
pub(super) type Paths<'a> =
    BTreeMap<&'a RepoPath, BTreeMap<&'a RepoPathComponent, &'a RepoPathBuf>>;

pub(super) fn paths_by_dir(files: &BTreeSet<FileVersion>) -> Paths<'_> {
    let mut dirs = Paths::new();
    for file in files {
        if let Some((dir, name)) = file.path.split() {
            dirs.entry(dir).or_default().insert(name, &file.path);
        }
    }
    dirs
}

/// Object access used by both intent classification and publication accounting.
pub(super) struct ContentGraph<'a> {
    store: &'a Arc<Store>,
    repo_path: &'a Path,
}

impl<'a> ContentGraph<'a> {
    pub(super) fn new(store: &'a Arc<Store>, repo_path: &'a Path) -> Self {
        Self { store, repo_path }
    }

    pub(super) fn commits(
        &self,
        roots: impl IntoIterator<Item = CommitId>,
    ) -> Result<BTreeSet<CommitId>, NodeError> {
        let mut pending: Vec<_> = roots.into_iter().collect();
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if seen.insert(id.clone()) {
                pending.extend(self.store.get_commit(&id)?.parent_ids().iter().cloned());
            }
        }
        Ok(seen)
    }

    fn tree(&self, dir: &RepoPath, id: &TreeId) -> Result<Tree, NodeError> {
        Ok(self.store.get_tree(dir.to_owned(), id).block_on()?)
    }

    /// Compares `mine`, a commit's raw tree sides, with `others`' and `free`'s, the sides of
    /// the trees it is compared with; `free` are also in `others`. Descends only where a
    /// subtree of `mine` isn't one of `others`' at the same path, or one of `free`'s isn't
    /// one of `mine`'s.
    pub(super) fn added(
        &self,
        mine: BTreeSet<TreeId>,
        others: BTreeSet<TreeId>,
        free: BTreeSet<TreeId>,
    ) -> Result<Added, NodeError> {
        let mut added = Added::default();
        let mut levels = vec![Level {
            dir: RepoPathBuf::root(),
            mine,
            others,
            free,
        }];
        while let Some(Level {
            dir,
            mine,
            others,
            free,
        }) = levels.pop()
        {
            if mine.is_subset(&others) && free.is_subset(&mine) {
                continue;
            }
            #[derive(Default)]
            struct Entry {
                mine: BTreeSet<ContentId>,
                others: BTreeSet<ContentId>,
                free: BTreeSet<ContentId>,
                mine_trees: BTreeSet<TreeId>,
                other_trees: BTreeSet<TreeId>,
                free_trees: BTreeSet<TreeId>,
            }
            let mut entries: BTreeMap<RepoPathBuf, Entry> = BTreeMap::new();
            let ids: BTreeSet<&TreeId> = mine.iter().chain(&others).collect();
            for id in ids {
                let in_mine = mine.contains(id);
                let in_others = others.contains(id);
                let in_free = free.contains(id);
                let tree = self.tree(&dir, id)?;
                for entry in tree.entries_non_recursive() {
                    let path = dir.join(entry.name());
                    let slot = entries.entry(path).or_default();
                    match (ContentId::of(entry.value()), entry.value()) {
                        (Some(content), _) => {
                            if in_mine {
                                slot.mine.insert(content.clone());
                            }
                            if in_others {
                                slot.others.insert(content.clone());
                            }
                            if in_free {
                                slot.free.insert(content);
                            }
                        }
                        (None, TreeValue::Tree(sub)) => {
                            if in_mine {
                                slot.mine_trees.insert(sub.clone());
                            }
                            if in_others {
                                slot.other_trees.insert(sub.clone());
                            }
                            if in_free {
                                slot.free_trees.insert(sub.clone());
                            }
                        }
                        (None, _) => {}
                    }
                }
            }
            for (path, entry) in entries {
                for id in entry.mine.difference(&entry.others) {
                    added.versions.insert(FileVersion {
                        path: path.clone(),
                        id: id.clone(),
                    });
                }
                added
                    .free
                    .extend(entry.free.difference(&entry.mine).cloned());
                if !entry.mine_trees.is_empty() || !entry.free_trees.is_empty() {
                    levels.push(Level {
                        dir: path,
                        mine: entry.mine_trees,
                        others: entry.other_trees,
                        free: entry.free_trees,
                    });
                }
            }
        }
        Ok(added)
    }

    /// The content each of `sides`, raw tree sides, has at each of `paths`.
    pub(super) fn values_at(
        &self,
        sides: &BTreeSet<TreeId>,
        dirs: &Paths<'_>,
    ) -> Result<BTreeSet<FileVersion>, NodeError> {
        let mut found = BTreeSet::new();
        for side in sides {
            let root = self.tree(RepoPath::root(), side)?;
            for (dir, paths) in dirs {
                let Some(tree) = root.sub_tree_recursive(dir).block_on()? else {
                    continue;
                };
                for (name, path) in paths {
                    if let Some(id) = tree.value(name).and_then(ContentId::of) {
                        found.insert(FileVersion {
                            path: (*path).clone(),
                            id,
                        });
                    }
                }
            }
        }
        Ok(found)
    }

    /// The content's size. A Git object's comes from its header, without reading it.
    pub(super) fn content_bytes(&self, file: &FileVersion) -> Result<u64, NodeError> {
        match &file.id {
            ContentId::File(id) => {
                if let Ok(git) = jj_lib::git::get_git_backend(self.store)
                    && let Ok(oid) = gix::ObjectId::try_from(id.as_bytes())
                    && let Ok(header) = git.git_repo().find_header(oid)
                {
                    return Ok(header.size());
                }
                let mut reader = self.store.read_file(&file.path, id).block_on()?;
                futures::io::copy(&mut reader, &mut futures::io::sink())
                    .block_on()
                    .map_err(|source| NodeError::Io {
                        path: self.repo_path.to_path_buf(),
                        source,
                    })
            }
            ContentId::Symlink(id) => {
                Ok(self.store.read_symlink(&file.path, id).block_on()?.len() as u64)
            }
            ContentId::Submodule(_) => Ok(0),
        }
    }
}
