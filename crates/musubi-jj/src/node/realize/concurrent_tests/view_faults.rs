//! A ref can move before its new value is recorded. A working copy can still
//! need repair after the operation recording that move has been published.

use std::fs;
use std::path::PathBuf;
use std::time::Duration;

use jj_lib::commit::Commit;
use jj_lib::ref_name::GitRefName;

use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum During {
    ExportWrite,
    PublishedRead,
    RepairWrite,
    RepairWriteWithLock,
}

pub(super) struct Fault {
    during: During,
    views: PathBuf,
    old_head: PathBuf,
    rewrite: String,
    working_copy: CommitId,
}

pub(super) struct HiddenViews(PathBuf);

impl Drop for HiddenViews {
    fn drop(&mut self) {
        fs::rename(self.0.with_extension("hidden"), &self.0).unwrap();
    }
}

impl Interpose {
    /// Make the real view store unavailable for exactly one call, selected by its
    /// contents or the head change, without guessing the number of earlier calls.
    pub(super) fn interrupt_view(&self, write: Option<&View>) -> Option<HiddenViews> {
        let mut hooks = self.hooks.lock().unwrap();
        let fault = hooks.view_fault.as_ref()?;
        let published = !fault.old_head.try_exists().unwrap();
        let interrupt = match (fault.during, write) {
            (During::ExportWrite, Some(view)) if !published => {
                git_record(view).is_some_and(|id| id.hex() == fault.rewrite)
            }
            (During::PublishedRead, None) => published,
            (During::RepairWrite | During::RepairWriteWithLock, Some(view)) if published => {
                view.wc_commit_ids[WorkspaceName::new("a")] != fault.working_copy
            }
            _ => false,
        };
        if !interrupt {
            return None;
        }
        let views = hooks.view_fault.take().unwrap().views;
        fs::rename(&views, views.with_extension("hidden")).unwrap();
        Some(HiddenViews(views))
    }
}

fn git_record(view: &View) -> Option<&CommitId> {
    view.git_refs
        .get(GitRefName::new("refs/heads/x"))?
        .as_normal()
}

fn inspect(node: &NodeRepo, bookmark: &str, record: &str) -> (LocalOp, Commit) {
    let heads = node.local_heads().unwrap();
    let [head] = heads.as_slice() else {
        panic!("expected one head, got {heads:?}");
    };
    let repo = node.repo_at(head).unwrap();
    let view = repo.view().store_view();
    let x = view.local_bookmarks[RefName::new("x")].as_normal().unwrap();
    assert_eq!(x.hex(), bookmark);
    assert_eq!(git_record(view).unwrap().hex(), record);
    let wc = &view.wc_commit_ids[WorkspaceName::new("a")];
    (head.clone(), repo.store().get_commit(wc).unwrap())
}

#[test]
fn export_and_repair_failures_survive_reopening() {
    // Alpha forgets beta and rewrites the parent of beta's now hidden working copy.
    // Beta must rebase that child itself. Alpha no longer sees it.
    let saved = musubi_testutil::tempdir();
    let (incoming, old, rewrite) = {
        let env = TestEnv::new();
        let alpha = env.init_repo("alpha");
        let beta = env.init_repo_with_workspace("beta", "a");
        beta.jj(&["commit", "-m", "before rewrite"]);
        beta.jj(&["bookmark", "create", "x", "-r", "@-"]);
        let old = git_bookmark(&beta, "x");
        let mut source = open(&alpha);
        let mut node = open(&beta);
        let initial = single_head(&mut node);
        transfer(&node, &mut source, &initial);
        source.advance(&initial).unwrap();
        assert!(source.forget_copy(node.machine().key(), "beta").unwrap());
        alpha.jj(&["describe", "-r", "x", "-m", "alpha rewrote x"]);
        let rewrite = git_bookmark(&alpha, "x");
        assert_ne!(old, rewrite);
        let incoming = single_head(&mut source);
        transfer(&source, &mut node, &incoming);
        env.save(saved.path());
        (incoming, old, rewrite)
    };

    use During::{ExportWrite, PublishedRead, RepairWrite, RepairWriteWithLock};
    for during in [ExportWrite, PublishedRead, RepairWrite, RepairWriteWithLock] {
        let env = TestEnv::restore(saved.path());
        let beta = env.repo_handle("beta");
        let mut node = open(&beta);
        let (before, wc) = inspect(&node, &old, &old);
        assert_eq!(wc.parent_ids()[0].hex(), old);
        let locked = during == RepairWriteWithLock;
        let lock = beta.path().join(".git/refs/heads/x.lock");
        if locked {
            // A fresh lock left by an interrupted Git transaction.
            fs::File::create_new(&lock).unwrap();
        }
        let stores = interpose(&mut node);
        stores.hooks.lock().unwrap().view_fault = Some(Fault {
            during,
            views: beta.repo_path().join("op_store/views"),
            old_head: beta.repo_path().join("op_heads/heads").join(before.0.hex()),
            rewrite: rewrite.clone(),
            working_copy: wc.id().clone(),
        });
        let error = node.advance(&incoming).unwrap_err();
        assert!(
            stores.hooks.lock().unwrap().view_fault.is_none(),
            "{during:?}: {error:?}"
        );
        let mut cause: &(dyn std::error::Error + 'static) = &error;
        while let Some(source) = cause.source() {
            cause = source;
        }
        assert_eq!(
            cause
                .downcast_ref::<std::io::Error>()
                .map(std::io::Error::kind),
            Some(std::io::ErrorKind::NotFound),
            "{during:?}: {error:?}"
        );

        // Inspect without loading at the heads or running a command that might import.
        let published = during != ExportWrite;
        let bookmark = if published { &rewrite } else { &old };
        let physical = if locked { &old } else { &rewrite };
        let record = if published { physical } else { &old };
        let (interrupted, pending) = inspect(&node, bookmark, record);
        assert_eq!(pending.id(), wc.id());
        assert_eq!(before != interrupted, published);
        assert!(reachable(&node).contains(&before));
        assert_eq!(&git_bookmark(&beta, "x"), physical);
        let (wc_id, change) = (wc.id().clone(), wc.change_id().clone());
        drop((node, stores, wc, pending));
        if locked {
            fs::remove_file(lock).unwrap();
        }

        let mut node = open(&beta);
        let (reopened, pending) = inspect(&node, bookmark, record);
        assert_eq!(reopened, interrupted);
        assert_eq!(pending.id(), &wc_id);
        assert_eq!(&git_bookmark(&beta, "x"), physical);
        if published {
            // The policy sees the hub head already installed, so idle maintenance
            // must finish the repair without another advance.
            assert_eq!(single_head(&mut node), incoming);
            assert!(
                node.maintain(&incoming, || SystemTime::UNIX_EPOCH, Duration::ZERO)
                    .unwrap()
            );
        } else {
            node.advance(&incoming).unwrap();
        }
        let (head, repaired) = inspect(&node, &rewrite, physical);
        assert_eq!(repaired.change_id(), &change);
        assert_eq!(repaired.parent_ids().len(), 1);
        assert_eq!(repaired.parent_ids()[0].hex(), rewrite);
        // jj must be able to resolve the working copy without exposing it to the hive.
        let repo = node.repo_at(&head).unwrap();
        assert!(repo.index().has_id(repaired.id()).block_on().unwrap());
        for tip in repo.view().heads() {
            assert!(
                !repo
                    .index()
                    .is_ancestor(repaired.id(), tip)
                    .block_on()
                    .unwrap()
            );
        }
        let kept = reachable(&node);
        assert!(kept.contains(&interrupted));
        assert!(kept.contains(&node.local_of(&incoming).unwrap()));
        if locked {
            // Retrying the export must still see the old record and move Git forward.
            beta.jj(&["--ignore-working-copy", "git", "export"]);
            assert_eq!(inspect(&node, &rewrite, &rewrite).1.id(), repaired.id());
        }
        assert_eq!(git_bookmark(&beta, "x"), rewrite);
    }
}
