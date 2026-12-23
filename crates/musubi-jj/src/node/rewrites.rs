//! Moving the operation each workspace of this repository recorded, where musubi rewrote local
//! operations.

use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::HashSet;
use std::path::Path;
use std::path::PathBuf;

use pollster::FutureExt as _;

use super::NodeError;
use super::NodeRepo;
use super::join::fingerprint;
use crate::op_id::LocalOp;

impl NodeRepo {
    /// Moves the operation each of this repository's workspaces recorded to its rewrite, as
    /// `locals` has it, as jj's own `jj op abandon` moves the workspace it runs
    /// in: otherwise jj takes the working copy for a sibling of the history the next time its
    /// commit changes. Only the record moves; no file changes. A workspace this can't load is
    /// left, and jj's `jj workspace update-stale` moves it.
    pub(super) fn move_workspaces(
        &self,
        locals: &HashMap<LocalOp, LocalOp>,
    ) -> Result<(), NodeError> {
        if locals.is_empty() {
            return Ok(());
        }
        let mut roots: BTreeSet<PathBuf> = BTreeSet::new();
        let mut names = BTreeSet::new();
        for head in self.local_heads()? {
            let view = self.repo_at(&head)?;
            names.extend(view.view().wc_commit_ids().keys().cloned());
        }
        for name in &names {
            if let Ok(Some(path)) = self.loader.workspace_store().get_workspace_path(name) {
                roots.insert(path);
            }
        }
        // Where `.jj/repo` is a directory, the workspace around it.
        if let Some(root) = self.repo_path.parent().and_then(Path::parent) {
            roots.insert(root.to_owned());
        }
        // Worked out only if a working copy needs it.
        let by_content = std::cell::OnceCell::new();
        for root in roots {
            if let Err(err) = self.move_workspace(&root, locals, &by_content) {
                tracing::warn!(
                    "recording {}'s operation as rewritten: {err}",
                    root.display()
                );
            }
        }
        Ok(())
    }

    /// The rewrites `locals` makes, by the fingerprint of what each rewrites: its content but
    /// for its parents, which jj's own rewrite of an operation keeps. None for a fingerprint
    /// with different rewrites.
    fn rewrites_by_content(
        &self,
        locals: &HashMap<LocalOp, LocalOp>,
    ) -> HashMap<String, Option<LocalOp>> {
        let op_store = self.loader.op_store();
        let mut by_content: HashMap<String, Option<LocalOp>> = HashMap::new();
        for (old, new) in locals {
            // One that can't be read stands for nothing here.
            let Ok(op) = op_store.read_operation(&old.0).block_on() else {
                continue;
            };
            by_content
                .entry(fingerprint(&op))
                .and_modify(|found| {
                    if found.as_ref() != Some(new) {
                        *found = None;
                    }
                })
                .or_insert_with(|| Some(new.clone()));
        }
        by_content
    }

    /// Only a working copy that lost its place can follow a rewrite by content.
    fn still_reachable(&self, recorded: &LocalOp) -> Result<bool, NodeError> {
        let mut stack = self.local_heads()?;
        let mut seen = HashSet::new();
        while let Some(local) = stack.pop() {
            if local == *recorded {
                return Ok(true);
            }
            if !seen.insert(local.clone()) {
                continue;
            }
            let op = self.loader.op_store().read_operation(&local.0).block_on()?;
            stack.extend(LocalOp::parents_of(&op));
        }
        Ok(false)
    }

    fn move_workspace(
        &self,
        root: &Path,
        locals: &HashMap<LocalOp, LocalOp>,
        by_content: &std::cell::OnceCell<HashMap<String, Option<LocalOp>>>,
    ) -> Result<(), Box<dyn std::error::Error>> {
        if !root.join(".jj").join("working_copy").is_dir() {
            return Ok(());
        }
        let mut workspace = self.load_workspace(root)?;
        let same = |a: &Path, b: &Path| match (a.canonicalize(), b.canonicalize()) {
            (Ok(a), Ok(b)) => a == b,
            _ => false,
        };
        if !same(workspace.repo_path(), &self.repo_path) {
            return Ok(());
        }
        let name = workspace.workspace_name().to_owned();
        // Read under the lock, so that a `jj` command that records another meanwhile isn't
        // moved back.
        let mut locked = workspace.start_working_copy_mutation().block_on()?;
        let recorded = LocalOp(locked.locked_wc().old_operation_id().clone());
        let store = self.loader.op_store();
        let old_op = match store.read_operation(&recorded.0).block_on() {
            Ok(op) => op,
            Err(jj_lib::op_store::OpStoreError::ObjectNotFound { .. }) => return Ok(()),
            Err(err) => return Err(err.into()),
        };
        let rewrite = match locals.get(&recorded) {
            Some(rewrite) => rewrite,
            None => {
                // jj op abandon can reparent an operation without moving a secondary
                // workspace off the original. Following a unique match keeps its next
                // snapshot from merging the abandoned history back in.
                let index = by_content.get_or_init(|| self.rewrites_by_content(locals));
                let Some(Some(rewrite)) = index.get(&fingerprint(&old_op)) else {
                    return Ok(());
                };
                if self.still_reachable(&recorded)? {
                    return Ok(());
                }
                rewrite
            }
        };
        if *rewrite == recorded {
            return Ok(());
        }
        let old_view = store.read_view(&old_op.view_id).block_on()?;
        let Some(commit) = old_view.wc_commit_ids.get(&name) else {
            return Ok(());
        };
        // Prefer the rewrite, but only an operation recording the same commit can
        // be the basis for the next snapshot of these files.
        let mut pending = self.local_heads()?;
        pending.push(rewrite.clone());
        let mut seen = HashSet::new();
        while let Some(candidate) = pending.pop() {
            if !seen.insert(candidate.clone()) {
                continue;
            }
            let op = store.read_operation(&candidate.0).block_on()?;
            let view = store.read_view(&op.view_id).block_on()?;
            if view.wc_commit_ids.get(&name) == Some(commit) {
                locked.finish(candidate.0).block_on()?;
                return Ok(());
            }
            pending.extend(LocalOp::parents_of(&op));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;

    #[test]
    fn translating_a_late_command_moves_its_working_copy_with_it() {
        let env = musubi_testutil::TestEnv::new();
        let repo = env.init_simple_repo("alpha");
        let mut node = NodeRepo::open(&repo.repo_path(), &repo.settings()).unwrap();
        let join = node.create_join_operation("alpha joins").unwrap();
        let original = node.local_of(&join).unwrap();

        // As when jj op abandon rewrites the join while a command is still
        // running on the original, musubi learns the new parent first.
        let store = node.loader.op_store().clone();
        let mut copy = store.read_operation(&original.0).block_on().unwrap();
        copy.parents = vec![store.root_operation_id().clone()];
        let preferred = LocalOp(store.write_operation(&copy).block_on().unwrap());
        assert_eq!(node.canonicalize(&preferred).unwrap(), join);
        repo.jj(&["new", "-m", "late"]);
        let late = node.local_heads().unwrap().pop().unwrap();

        node.canonical_heads().unwrap();
        let heads = node.local_heads().unwrap();
        let [head] = heads.as_slice() else {
            panic!("{heads:?}");
        };
        assert_ne!(head, &late);
        let rewritten = store.read_operation(&head.0).block_on().unwrap();
        assert_eq!(rewritten.parents, [preferred.0]);
        let workspace = node.load_workspace(repo.path()).unwrap();
        assert_eq!(workspace.working_copy().operation_id(), &head.0);
    }

    #[test]
    fn a_working_copy_follows_only_an_unambiguous_rewrite_of_its_commit() {
        let env = musubi_testutil::TestEnv::new();
        let repo = env.init_repo("alpha");
        repo.jj(&["new", "-m", "first"]);
        repo.jj(&["new", "-m", "second"]);
        let node = NodeRepo::open(&repo.repo_path(), &repo.settings()).unwrap();
        let recorded = || {
            let ws = node.load_workspace(repo.path()).unwrap();
            LocalOp(ws.working_copy().operation_id().clone())
        };
        let old = recorded();
        let store = node.loader.op_store();
        let op = store.read_operation(&old.0).block_on().unwrap();
        let parent = store.read_operation(&op.parents[0]).block_on().unwrap();
        let reparent = |parents| {
            let mut copy = op.clone();
            copy.parents = parents;
            LocalOp(store.write_operation(&copy).block_on().unwrap())
        };
        let middle = reparent(parent.parents);
        let last = reparent(vec![store.root_operation_id().clone()]);
        let replace = |from, to| {
            assert!(
                node.replace_heads(std::slice::from_ref(from), std::slice::from_ref(to), true)
                    .unwrap()
            );
        };
        // A command can advance the head without moving the workspace record.
        repo.jj(&[
            "--ignore-working-copy",
            "bookmark",
            "create",
            "pin",
            "-r",
            "@",
        ]);
        let head = node.local_heads().unwrap().pop().unwrap();
        assert_ne!(head, old);
        repo.write_file("pending", "edit");

        // A matching fingerprint alone can't displace a still reachable record.
        let indirect = HashMap::from([(middle.clone(), last.clone())]);
        node.move_workspaces(&indirect).unwrap();
        assert_eq!(recorded(), old);
        replace(&head, &last);
        let mut ambiguous = indirect.clone();
        ambiguous.insert(last.clone(), LocalOp(store.root_operation_id().clone()));
        node.move_workspaces(&ambiguous).unwrap();
        assert_eq!(recorded(), old);
        node.move_workspaces(&indirect).unwrap();
        assert_eq!(recorded(), last);

        // A direct rewrite takes precedence. Its target records this workspace
        // at the previous commit and the root records none. Only the head fits.
        replace(&last, &middle);
        let previous = LocalOp(op.parents[0].clone());
        let direct = HashMap::from([(old, middle.clone()), (last, previous)]);
        node.move_workspaces(&direct).unwrap();
        assert_eq!(recorded(), middle);
        repo.jj(&["status"]);
        assert_eq!(
            std::fs::read_to_string(repo.path().join("pending")).unwrap(),
            "edit"
        );
        assert_eq!(node.local_heads().unwrap().len(), 1);
    }
}
