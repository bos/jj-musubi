//! Cleanup can stop between installing its checkpoint and updating the last workspace.
#![allow(clippy::unwrap_used)]

use super::super::approve_publication;
use super::super::publication_approved;
use super::*;
use crate::oracle::Oracle;
use jj_lib::config::ConfigLayer;
use jj_lib::config::ConfigSource;
use musubi_testutil::TestEnv;
use musubi_testutil::TestRepo;
use serde_json::json;
use std::fs;

fn records(node: &NodeRepo, workspaces: &[&TestRepo]) -> Vec<(String, String)> {
    let current = node.repo_at(&node.local_heads().unwrap()[0]).unwrap();
    workspaces
        .iter()
        .map(|repo| {
            let workspace = node.load_workspace(repo.path()).unwrap();
            let name = workspace.workspace_name();
            let id = workspace.working_copy().operation_id();
            let recorded = node.repo_at(&LocalOp(id.clone())).unwrap();
            assert_eq!(
                recorded.view().get_wc_commit_id(name).unwrap(),
                current.view().get_wc_commit_id(name).unwrap()
            );
            (name.as_str().to_owned(), id.hex())
        })
        .collect()
}

#[test]
fn interrupted_cleanup_keeps_each_workspaces_snapshot_basis() {
    for crash in [true, false] {
        let env = TestEnv::new();
        let repo = env.init_repo("alpha");
        let open = || {
            let settings = repo.settings();
            let mut config = settings.config().clone();
            config.add_layer(
                ConfigLayer::parse(ConfigSource::CommandArg, "musubi.publication.max-bytes = 1")
                    .unwrap(),
            );
            let limited = settings.with_new_config(config).unwrap();
            NodeRepo::open(&repo.repo_path(), &limited).unwrap()
        };
        let mut node = open();
        node.create_join_operation("musubi: test joins").unwrap();
        let add = |name: &str| {
            let path = env.root().join(name);
            repo.jj(&["workspace", "add", "--name", name, path.to_str().unwrap()]);
            repo.another_copy(&path)
        };
        let second = add("beta");
        let third = add("gamma");
        let workspaces = [&repo, &second, &third];
        second.write_file("accident", "unwanted");
        second.jj(&["status"]);
        fs::remove_file(second.path().join("accident")).unwrap();
        second.write_file("remove", "file to delete");
        second.jj(&["status"]);
        fs::remove_file(second.path().join("remove")).unwrap();
        second.write_file("local", "pending edit");

        let check_files = || {
            assert_eq!(
                fs::read(second.path().join("local")).unwrap(),
                b"pending edit"
            );
            assert!(!second.path().join("remove").exists());
        };
        let mut cache = PublicationCache::default();
        let before = node.outgoing_publication(&mut cache).unwrap();
        let selected: Vec<_> = before.operations.iter().map(|op| op.id.clone()).collect();
        let plan = node
            .preview_publication_cleanup(&selected, &mut cache)
            .unwrap();
        assert!(before.held());
        assert!(approve_publication(&repo.repo_path(), &before, &before.token).unwrap());
        let old = records(&node, &workspaces);
        let bases = node
            .repo_at(&plan.source().unwrap())
            .unwrap()
            .view()
            .wc_commit_ids()
            .clone();
        let saved = if crash {
            let (effect, locked) = node
                .install_cleanup(&selected, &plan.token, &mut cache)
                .unwrap();
            let mut locked = locked.into_iter();
            let first = locked.next().unwrap();
            assert_eq!(first.name.as_str(), old[0].0);
            first.locked.finish(effect.checkpoint.0).block_on().unwrap();
            // Losing the other locks and in-memory state also bypasses approval removal.
            vec![true]
        } else {
            // Block jj's atomic replacement of the second checkout record after locking.
            let path = second.path().join(".jj/working_copy/checkout");
            let target = path.clone();
            node.race_head_move(move || {
                fs::rename(&target, target.with_extension("old")).unwrap();
                fs::create_dir(target).unwrap();
            });
            let error = node
                .apply_publication_cleanup(&selected, &plan.token, &mut cache)
                .unwrap_err();
            fs::remove_dir(&path).unwrap();
            fs::rename(path.with_extension("old"), path).unwrap();
            assert!(error.to_string().contains("back up edits"));
            let NodeError::Publication(PublicationError::WorkspacesNotUpdated(errors)) = error
            else {
                panic!("{error}");
            };
            assert_eq!(errors.len(), 1);
            let root = second.path().canonicalize().unwrap();
            assert!(errors[0].starts_with(&format!("beta at {}:", root.display())));
            old.iter().map(|(name, _)| name != "beta").collect()
        };
        drop(node);
        let mut node = open();
        let heads = node.local_heads().unwrap();
        let [head] = heads.as_slice() else {
            panic!("{heads:?}");
        };
        assert_eq!(node.repo_at(head).unwrap().view().wc_commit_ids(), &bases);
        let expected = Oracle::query(&json!({
            "op": "finishRecords", "checkpoint": head.0.hex(), "records": old, "saved": saved,
        }));
        assert_eq!(json!(records(&node, &workspaces)), expected["records"]);
        assert_eq!(publication_approved(&repo.repo_path(), &before), crash);
        let after = node
            .outgoing_publication(&mut PublicationCache::default())
            .unwrap();
        assert_eq!(after.content, plan.after.content);
        assert!(after.held());
        assert!(!publication_approved(&repo.repo_path(), &after));
        check_files();
        if crash {
            // A normal command with automatic recovery enabled can check out the older
            // side. Both the edit and the deletion must survive in the divergent commit.
            second.jj(&["status"]);
            assert!(
                second
                    .jj(&["log", "--summary", "-r", "divergent()"])
                    .contains("local")
            );
            let edited = "heads(all() & files(local))";
            second.jj(&["restore", "--from", edited, "local", "remove"]);
        } else {
            // Following jj's hint with automatic recovery disabled merges the operations
            // before taking a snapshot, so the checkout need never change.
            let status = ["--config=snapshot.auto-update-stale=false", "status"];
            let refusal = second.jj_output(&status);
            assert!(!refusal.status.success());
            let operation = &old[1].1[..12];
            let hint = format!("jj op integrate {operation}");
            assert!(
                String::from_utf8_lossy(&refusal.stderr).contains(&hint),
                "{refusal:?}"
            );
            check_files();
            second.jj(&["op", "integrate", operation]);
            check_files();
            second.jj(&status);
        }
        check_files();
        assert_eq!(second.jj(&["file", "show", "local"]), "pending edit");
        assert_eq!(second.jj(&["file", "list"]).trim(), "local");
        let recovered = open()
            .outgoing_publication(&mut PublicationCache::default())
            .unwrap();
        assert!(recovered.files.iter().any(|f| f.path == "accident"));
        assert!(recovered.held());
        assert!(!publication_approved(&repo.repo_path(), &recovered));
    }
}
