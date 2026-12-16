//! Exact publication reports of what pending commits add, and the last one, reused while
//! nothing it depends on changes.
//!
//! Policy facts come from `intent`; tree differences and sizes come from `content`. This
//! module finds the pending commits through jj's index and combines the two without changing
//! either interpretation or provenance. `Musubi.Publication` and `Musubi.PublicationDelta`
//! specify what it counts.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::HashSet;
use std::sync::Arc;

use futures::TryStreamExt as _;
use jj_lib::backend::CommitId;
use jj_lib::backend::TreeId;
use jj_lib::commit::Commit;
use jj_lib::config::ConfigGetResultExt as _;
use jj_lib::object_id::ObjectId as _;
use jj_lib::repo::ReadonlyRepo;
use jj_lib::repo::Repo as _;
use jj_lib::revset::ResolvedRevsetExpression;
use pollster::FutureExt as _;
use serde::Deserialize;
use serde::Serialize;
use thiserror::Error;

use super::Checkpoint;
use super::NodeError;
use super::NodeRepo;
use super::content::ContentGraph;
use super::content::ContentId;
use super::content::FileVersion;
use super::content::sides;
use super::intent::Intent;
use super::intent::Uncertain;
use super::intent::view_roots;
use crate::node::PublicationError;
use crate::op_id::CanonicalOp;

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PublicationLimits {
    pub files: u64,
    pub bytes: u64,
}

impl PublicationLimits {
    pub fn load(settings: &jj_lib::settings::UserSettings) -> Result<Self, NodeError> {
        let config = settings.config();
        Ok(Self {
            files: config
                .get("musubi.publication.max-files")
                .optional()?
                .unwrap_or(1000),
            bytes: config
                .get_value_with(
                    "musubi.publication.max-bytes",
                    jj_lib::settings::HumanByteSize::try_from,
                )
                .optional()?
                .map_or(64 * 1024 * 1024, |bytes| bytes.0),
        })
    }

    pub fn fits(self, files: u64, bytes: u64) -> bool {
        (self.files == 0 || files <= self.files) && (self.bytes == 0 || bytes <= self.bytes)
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct PublicationFile {
    pub path: String,
    pub bytes: u64,
    pub versions: usize,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct PublicationOperation {
    /// An unambiguous local jj operation prefix, usable with jj and the cleanup selector.
    pub id: String,
    pub description: String,
    pub snapshot: bool,
    pub files: usize,
    pub bytes: u64,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct PublicationReport {
    pub token: String,
    pub files: Vec<PublicationFile>,
    pub bytes: u64,
    pub operations: Vec<PublicationOperation>,
    pub limits: PublicationLimits,
    pub cleanup_available: bool,
    /// The operations that keep cleanup from being available, if any.
    pub uncertain: Vec<Uncertain>,
    /// Every pending operation, by its local jj id where it has one, sorted, so that a later
    /// report can say which operations are new.
    pub pending: Vec<String>,
    /// The hive operation the report counts from.
    pub basis: String,
    #[serde(skip)]
    pub(super) content: BTreeSet<FileVersion>,
}

impl PublicationReport {
    pub fn held(&self) -> bool {
        !self.limits.fits(self.files.len() as u64, self.bytes)
    }
}

#[derive(Debug, Error)]
pub struct PublicationHeld {
    pub files: usize,
    pub bytes: u64,
}

impl std::fmt::Display for PublicationHeld {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Self { files, bytes } = self;
        let s = if *files == 1 { "" } else { "s" };
        write!(
            f,
            "sending held: snapshots retain {files} file{s} ({bytes} bytes) beyond intentional \
             history, more than this repo's limits allow"
        )
    }
}

/// The last report, reused while the operations, basis and limits are the same.
#[derive(Default)]
pub struct PublicationCache {
    last: Option<(
        Vec<CanonicalOp>,
        CanonicalOp,
        PublicationLimits,
        PublicationReport,
    )>,
}

/// What the hub has: jj's index at the accepted basis holds every commit the operations up to
/// it refer to, and their ancestors, as musubi sends them.
struct Known {
    repos: Vec<Arc<ReadonlyRepo>>,
}

impl Known {
    /// The repository at the basis's local image. Without one, at its nearest ancestors that
    /// have one: they know no more than the basis, so this can only count more as pending.
    fn at(node: &NodeRepo, base: &CanonicalOp) -> Result<Self, NodeError> {
        let mut locals = vec![];
        let mut stack = vec![base.clone()];
        let mut seen = HashSet::new();
        while let Some(id) = stack.pop() {
            if !seen.insert(id.clone()) {
                continue;
            }
            match node.local_of(&id) {
                Some(local) => locals.push(local),
                None => stack.extend(node.canonical.parents(&id)?),
            }
        }
        let repos = locals
            .iter()
            .map(|local| node.repo_at(local))
            .collect::<Result<_, _>>()?;
        Ok(Self { repos })
    }

    fn has(&self, id: &CommitId) -> Result<bool, NodeError> {
        for repo in &self.repos {
            if repo.index().has_id(id).block_on().map_err(index_error)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The versions of `commit`'s change visible at the basis.
    fn versions(&self, commit: &Commit) -> Result<BTreeSet<CommitId>, NodeError> {
        let mut versions = BTreeSet::new();
        for repo in &self.repos {
            if let Some(targets) = repo
                .resolve_change_id(commit.change_id())
                .block_on()
                .map_err(index_error)?
            {
                versions.extend(targets.visible_with_offsets().map(|(_, id)| id.clone()));
            }
        }
        versions.remove(commit.id());
        Ok(versions)
    }
}

fn index_error(err: impl std::error::Error + Send + Sync + 'static) -> NodeError {
    PublicationError::Index(err.to_string()).into()
}

/// The repositories at this copy's local op heads, whose indexes hold every commit the pending
/// operations refer to.
struct Current {
    repos: Vec<Arc<ReadonlyRepo>>,
}

impl Current {
    fn open(node: &NodeRepo) -> Result<Self, NodeError> {
        let repos = node
            .local_heads()?
            .iter()
            .map(|head| node.repo_at(head))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self { repos })
    }

    /// The repository whose index has `id`, if any.
    fn having(&self, id: &CommitId) -> Result<Option<&Arc<ReadonlyRepo>>, NodeError> {
        for repo in &self.repos {
            if repo.index().has_id(id).block_on().map_err(index_error)? {
                return Ok(Some(repo));
            }
        }
        Ok(None)
    }

    /// The commits reachable from `roots` but not from `stops`, through jj's index.
    fn range(
        &self,
        stops: Vec<CommitId>,
        roots: Vec<CommitId>,
    ) -> Result<Vec<CommitId>, NodeError> {
        let Some((first, others)) = self.repos.split_first() else {
            return Ok(vec![]);
        };
        let expression = ResolvedRevsetExpression::commits(stops)
            .range(&ResolvedRevsetExpression::commits(roots));
        let revset = expression
            .evaluate_unoptimized(first.as_ref(), others)
            .map_err(index_error)?;
        revset
            .stream()
            .try_collect()
            .block_on()
            .map_err(index_error)
    }
}

/// The commits `roots` retain that are pending: neither intentional, as ancestors of
/// `protected` are, nor known to the hub. The walk through jj's index stops at intentional
/// history and at what the basis's view refers to, which the hub has; what it reaches beyond
/// them that the hub has, it drops.
fn pending_commits(
    node: &NodeRepo,
    base: &CanonicalOp,
    roots: BTreeSet<CommitId>,
    protected: &BTreeSet<CommitId>,
) -> Result<(Known, Current, Vec<Commit>), NodeError> {
    let known = Known::at(node, base)?;
    let current = Current::open(node)?;
    let mut stops: BTreeSet<CommitId> = protected.clone();
    stops.extend(view_roots(&node.canonical.read_operation_view(base)?));
    let present = |ids: BTreeSet<CommitId>, fail: bool| -> Result<Vec<CommitId>, NodeError> {
        let mut found = vec![];
        for id in ids {
            if current.having(&id)?.is_some() {
                found.push(id);
            } else if fail {
                return Err(PublicationError::Unindexed(id.hex()[..12].to_owned()).into());
            }
        }
        Ok(found)
    };
    let stops = present(stops, false)?;
    let roots = present(roots, true)?;
    let mut pending = vec![];
    for id in current.range(stops, roots)? {
        if !known.has(&id)? {
            pending.push(node.loader.store().get_commit(&id)?);
        }
    }
    Ok((known, current, pending))
}

/// The pending commits of `ops`, as a report finds them.
#[cfg(test)]
pub(super) fn pending(
    node: &NodeRepo,
    ops: &[CanonicalOp],
    base: &CanonicalOp,
) -> Result<BTreeSet<CommitId>, NodeError> {
    let intent = Intent::new(node);
    let mut protected = BTreeSet::new();
    for id in ops {
        let op = node.canonical.read_operation(id)?;
        let view = node.canonical.read_view(&op.view_id)?;
        protected.extend(intent.facts(id, &op, &view)?.0);
    }
    let roots = node.required_commits(ops)?;
    let (_, _, pending) = pending_commits(node, base, roots, &protected)?;
    Ok(pending.iter().map(|c| c.id().clone()).collect())
}

/// A pending commit, and what it adds.
struct Pending {
    commit: Commit,
    added: BTreeSet<FileVersion>,
}

pub(super) fn report(
    node: &NodeRepo,
    ops: &[CanonicalOp],
    base: &CanonicalOp,
    cache: &mut PublicationCache,
    checkpoint: Option<Checkpoint>,
) -> Result<PublicationReport, NodeError> {
    let limits = PublicationLimits::load(node.loader.settings())?;
    let projected = checkpoint.is_some();
    if !projected
        && let Some((previous, basis, old_limits, report)) = &cache.last
        && previous == ops
        && basis == base
        && *old_limits == limits
    {
        return Ok(report.clone());
    }
    let store = node.loader.store();
    let graph = ContentGraph::new(store, &node.repo_path);
    let intent = Intent::new(node);
    let mut details = vec![];
    let mut protected = BTreeSet::new();
    let mut uncertain = vec![];
    // The versions each commit was written from, as the operations recorded them.
    let mut previous: HashMap<CommitId, BTreeSet<CommitId>> = HashMap::new();
    for id in ops {
        let op = node.canonical.read_operation(id)?;
        let view = node.canonical.read_view(&op.view_id)?;
        let (intentional, unknown) = intent.facts(id, &op, &view)?;
        protected.extend(intentional);
        uncertain.extend(unknown);
        for (commit, earlier) in op.commit_predecessors.iter().flatten() {
            previous
                .entry(commit.clone())
                .or_default()
                .extend(earlier.iter().cloned());
        }
        let roots = node.required_commits(std::slice::from_ref(id))?;
        details.push((id.clone(), op, roots));
    }
    if let Some(checkpoint) = checkpoint {
        protected.extend(checkpoint.intentional);
        // As the installed checkpoint's own record would give them. They link intentional
        // commits only, which are never pending, so they change no charge.
        for (commit, earlier) in checkpoint.predecessors {
            previous.entry(commit).or_default().extend(earlier);
        }
        details.push((checkpoint.id, checkpoint.operation, checkpoint.required));
    }
    let mut roots = BTreeSet::new();
    for (_, _, required) in &details {
        roots.extend(required.iter().cloned());
    }
    let (known, current, pending) = pending_commits(node, base, roots, &protected)?;
    let pending_ids: HashSet<CommitId> = pending.iter().map(|c| c.id().clone()).collect();
    // Only pending commits give an operation a share: an operation's view can name thousands.
    for (_, _, required) in &mut details {
        required.retain(|id| pending_ids.contains(id));
    }
    let free = |id: &CommitId| !pending_ids.contains(id);

    // What each adds against its parents, their merge and its earlier versions.
    let mut freed = BTreeSet::new();
    let mut added = vec![];
    for commit in pending {
        let mut others = BTreeSet::new();
        let mut free_sides = BTreeSet::new();
        let mut compare = |id: &CommitId, others: &mut BTreeSet<TreeId>| -> Result<(), NodeError> {
            let tree_ids = sides(store.get_commit(id)?.tree_ids());
            if free(id) {
                free_sides.extend(tree_ids.iter().cloned());
            }
            others.extend(tree_ids);
            Ok(())
        };
        for parent in commit.parent_ids() {
            compare(parent, &mut others)?;
        }
        let mut earlier = known.versions(&commit)?;
        earlier.extend(previous.get(commit.id()).into_iter().flatten().cloned());
        for id in &earlier {
            compare(id, &mut others)?;
        }
        if commit.parent_ids().len() > 1 {
            let repo = current
                .having(commit.id())?
                .ok_or_else(|| PublicationError::Unindexed(commit.id().hex()[..12].to_owned()))?;
            let base = commit.parent_tree(repo.index()).block_on()?;
            others.extend(sides(base.tree_ids()));
        }
        let result = graph.added(sides(commit.tree_ids()), others, free_sides)?;
        freed.extend(result.free);
        added.push(Pending {
            commit,
            added: result.versions,
        });
    }

    // Charged: what they add, but for what an intentional commit the hub lacks has at the
    // same path.
    let mut candidates: BTreeSet<FileVersion> = BTreeSet::new();
    for pending in &added {
        candidates.extend(pending.added.iter().cloned());
    }
    if !candidates.is_empty() {
        let paths: BTreeSet<_> = candidates.iter().map(|f| &f.path).collect();
        let mut kept = BTreeSet::new();
        for id in &protected {
            if known.has(id)? {
                continue;
            }
            let ref_sides = sides(store.get_commit(id)?.tree_ids());
            kept.extend(graph.values_at(&ref_sides, &paths)?);
        }
        candidates.retain(|f| !kept.contains(&(f.path.clone(), f.id.clone())));
    }
    let all = candidates;

    let mut sizes = BTreeMap::new();
    for file in &all {
        if !sizes.contains_key(&file.id) {
            let bytes = if freed.contains(&file.id) {
                0
            } else {
                graph.content_bytes(file)?
            };
            sizes.insert(file.id.clone(), bytes);
        }
    }
    let bytes = all
        .iter()
        .map(|f| &f.id)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|id| sizes[id])
        .fold(0_u64, u64::saturating_add);
    let mut paths: BTreeMap<String, (u64, usize)> = BTreeMap::new();
    for file in &all {
        let total = paths
            .entry(file.path.as_internal_file_string().to_owned())
            .or_default();
        total.0 = total.0.saturating_add(sizes[&file.id]);
        total.1 += 1;
    }

    // Each operation's share: the charged versions in the pending commits it retains. Pruning
    // every operation that retains one of them clears it; the version a commit's earlier
    // version introduced is its own once that earlier version goes. Versions are numbered by
    // their place in `charged`, so that many commits holding many versions stay cheap.
    let charged: Vec<&FileVersion> = all.iter().collect();
    let charged_paths: BTreeSet<_> = all.iter().map(|f| &f.path).collect();
    let mut holds: HashMap<&CommitId, Vec<usize>> = HashMap::new();
    for pending in &added {
        let mut held = vec![];
        if !all.is_empty() {
            for (path, id) in graph.values_at(&sides(pending.commit.tree_ids()), &charged_paths)? {
                if let Ok(at) = charged.binary_search(&&FileVersion { path, id }) {
                    held.push(at);
                }
            }
        }
        holds.insert(pending.commit.id(), held);
    }
    let parents: HashMap<&CommitId, &[CommitId]> = added
        .iter()
        .map(|p| (p.commit.id(), p.commit.parent_ids()))
        .collect();
    let mut marked = vec![false; charged.len()];
    let mut contributions = vec![];
    for (id, op, required) in details {
        let mut files = vec![];
        let mut stack: Vec<_> = required.iter().filter(|c| holds.contains_key(c)).collect();
        let mut seen = HashSet::new();
        while let Some(commit) = stack.pop() {
            if !seen.insert(commit) {
                continue;
            }
            for &at in &holds[commit] {
                if !marked[at] {
                    marked[at] = true;
                    files.push(at);
                }
            }
            stack.extend(
                parents[commit]
                    .iter()
                    .filter(|parent| holds.contains_key(parent)),
            );
        }
        for &at in &files {
            marked[at] = false;
        }
        let paths = files
            .iter()
            .map(|&at| &charged[at].path)
            .collect::<BTreeSet<_>>()
            .len();
        let bytes = files
            .iter()
            .map(|&at| &charged[at].id)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|id| sizes[id])
            .fold(0_u64, u64::saturating_add);
        contributions.push((id, op, paths, bytes));
    }

    let pending_ops: Vec<_> = ops
        .iter()
        .map(|id| {
            node.local_of(id)
                .map_or_else(|| id.0.hex(), |local| local.0.hex())
        })
        .collect();
    let prefix = |id: String| {
        let length = (12..=id.len())
            .find(|length| {
                pending_ops
                    .iter()
                    .filter(|other| other.starts_with(&id[..*length]))
                    .count()
                    == 1
            })
            .unwrap_or(id.len());
        id[..length].to_owned()
    };
    let operations = contributions
        .into_iter()
        .filter(|(_, _, files, _)| *files > 0)
        .map(|(id, op, files, bytes)| PublicationOperation {
            id: prefix(
                node.local_of(&id)
                    .map_or_else(|| id.0.hex(), |local| local.0.hex()),
            ),
            description: op.metadata.description,
            snapshot: op.metadata.is_snapshot,
            files,
            bytes,
        })
        .collect();
    let mut hash = blake3::Hasher::new();
    // What a report counts changed from the first form, which charged everything outgoing
    // history retained beyond all the hub had: its tokens are not this form's.
    hash.update(b"musubi-publication-v2\0");
    hash.update(node.machine.key().as_bytes());
    hash.update(base.0.as_bytes());
    hash.update(&limits.files.to_le_bytes());
    hash.update(&limits.bytes.to_le_bytes());
    let mut ordered = ops.to_vec();
    ordered.sort();
    for id in &ordered {
        hash.update(id.0.as_bytes());
    }
    hash.update(&bytes.to_le_bytes());
    hash.update(&(all.len() as u64).to_le_bytes());
    for file in &all {
        let path = file.path.as_internal_file_string();
        hash.update(&(path.len() as u64).to_le_bytes());
        hash.update(path.as_bytes());
        let (kind, id) = match &file.id {
            ContentId::File(id) => (0_u8, id.as_bytes()),
            ContentId::Symlink(id) => (1_u8, id.as_bytes()),
            ContentId::Submodule(id) => (2_u8, id.as_bytes()),
        };
        hash.update(&[kind]);
        hash.update(&(id.len() as u64).to_le_bytes());
        hash.update(id);
    }
    let token = hash.finalize().to_hex().to_string();
    // Joins whose histories overlap find the same operations.
    let mut seen = BTreeSet::new();
    uncertain.retain(|op| seen.insert(op.id.clone()));
    let mut pending = pending_ops;
    pending.sort();
    let report = PublicationReport {
        pending,
        basis: base.0.hex(),
        content: all,
        token,
        bytes,
        limits,
        cleanup_available: uncertain.is_empty(),
        uncertain,
        operations,
        files: paths
            .into_iter()
            .map(|(path, (bytes, versions))| PublicationFile {
                path,
                bytes,
                versions,
            })
            .collect(),
    };
    if !projected {
        cache.last = Some((ops.to_vec(), base.clone(), limits, report.clone()));
    }
    Ok(report)
}

/// Whether jj's index at the basis has `id`, and the versions of its change visible there.
#[cfg(test)]
pub(super) fn basis(
    node: &NodeRepo,
    base: &CanonicalOp,
    id: &CommitId,
) -> Result<(bool, BTreeSet<CommitId>), NodeError> {
    let known = Known::at(node, base)?;
    Ok((
        known.has(id)?,
        known.versions(&node.loader.store().get_commit(id)?)?,
    ))
}
