//! What syncing transfers, nothing a node already has (docs/internals/design.md, "Joining"), and
//! what it leaves behind in git's object stores.

#![allow(clippy::unwrap_used)]

use std::fs::File;
use std::path::Path;
use std::process::Command;
use std::time::Duration;
use std::time::SystemTime;

use musubi_core::node::Step;
use musubi_jj::node::NodeRepo;
use musubi_jj::objects::Backend;
use musubi_jj::op_id::CanonicalOp;
use musubi_sync::hive::Hive;
use musubi_sync::hub::HubAdapter;
use musubi_sync::node::NodeAdapter;
use musubi_testutil::TestEnv;
use musubi_testutil::TestRepo;

/// Incompressible content, so that a transfer that includes it shows.
const BIG: usize = 256 * 1024;

/// Much less than [`BIG`], but enough for operations, views and small commits.
const SMALL: u64 = 64 * 1024;

fn big_file(repo: &TestRepo, name: &str) {
    let mut bytes = vec![0; BIG];
    blake3::Hasher::new()
        .update(name.as_bytes())
        .finalize_xof()
        .fill(&mut bytes);
    std::fs::write(repo.path().join(name), bytes).unwrap();
}

fn join(hive: &mut Hive, repo: &TestRepo) -> usize {
    let mut node = NodeRepo::open(&repo.repo_path(), &repo.settings())
        .unwrap()
        .with_repo_config(Some(repo.repo_config_path()));
    node.create_join_operation(&format!("musubi: {} joins", repo.machine()))
        .unwrap();
    hive.add(node).unwrap()
}

/// Syncs `node` and returns how many bytes it downloaded.
fn downloaded_by_sync(hive: &mut Hive, node: usize) -> u64 {
    let before = hive.members[node].downloaded;
    hive.sync(node).unwrap();
    hive.members[node].downloaded - before
}

/// A bundle a process was making or holding when it was killed, which only dropping deletes,
/// goes once it is a day old, when the hub or the node next opens: a clone's can be
/// gigabytes.
#[test]
fn bundles_left_by_a_killed_process_are_removed() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let hub_dir = env.root().join("hub");
    let hub = HubAdapter::init(&hub_dir, Backend::GIT).unwrap();
    let node = NodeRepo::open(&alpha.repo_path(), &alpha.settings()).unwrap();
    let dirs = [hub_dir.join("tmp"), alpha.repo_path().join("musubi/tmp")];
    let day_old = SystemTime::now() - Duration::from_secs(25 * 3600);
    for dir in &dirs {
        std::fs::create_dir_all(dir).unwrap();
        File::create(dir.join("left"))
            .unwrap()
            .set_modified(day_old)
            .unwrap();
        // Perhaps another process's, still in use.
        File::create(dir.join("new")).unwrap();
    }
    drop(hub);
    let _hub = HubAdapter::open(&hub_dir).unwrap();
    let _node = NodeAdapter::new(node).unwrap();
    for dir in &dirs {
        assert!(!dir.join("left").exists(), "{} kept it", dir.display());
        assert!(dir.join("new").exists(), "{} lost a new one", dir.display());
    }
}

/// A machine that joins with a copy of the repository the hive started from downloads only
/// what it lacks, not the whole history again.
#[test]
fn joining_with_a_copy_downloads_only_what_is_new() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    big_file(&alpha, "big");
    alpha.jj(&["commit", "-m", "big"]);
    alpha.jj(&["bookmark", "create", "main", "-r", "@-"]);
    let beta = env.init_repo("beta");
    let alpha_git = alpha.path().join(".git");
    beta.jj(&[
        "git",
        "remote",
        "add",
        "origin",
        alpha_git.to_str().unwrap(),
    ]);
    beta.jj(&["git", "fetch", "--remote", "origin"]);

    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    hive.sync(a).unwrap();
    let downloaded = downloaded_by_sync(&mut hive, b);
    assert!(
        downloaded < SMALL,
        "beta downloaded {downloaded} bytes it mostly had"
    );
}

/// The machine that seeded the hive downloads only what joined since, not its own history.
#[test]
fn seeding_machine_does_not_download_its_own_history() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    big_file(&alpha, "big");
    alpha.jj(&["commit", "-m", "big"]);
    let beta = env.init_repo("beta");

    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    hive.sync(a).unwrap();
    hive.sync(b).unwrap();
    let downloaded = downloaded_by_sync(&mut hive, a);
    assert!(
        downloaded < SMALL,
        "alpha downloaded {downloaded} bytes it had uploaded"
    );
}

/// A machine never downloads what it uploaded itself.
#[test]
fn own_uploads_are_not_downloaded_again() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    hive.sync_all().unwrap();

    for name in ["one", "two"] {
        big_file(&alpha, name);
        alpha.jj(&["commit", "-m", name]);
        hive.sync(a).unwrap();
    }
    hive.sync(b).unwrap();
    beta.write_file("small", "small");
    beta.jj(&["commit", "-m", "small"]);
    hive.sync(b).unwrap();
    let downloaded = downloaded_by_sync(&mut hive, a);
    assert!(
        downloaded < SMALL,
        "alpha downloaded {downloaded} bytes, most of which it had uploaded"
    );
}

fn git(git_dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .args(args)
        .env("GIT_DIR", git_dir)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn packs(git_dir: &Path) -> usize {
    std::fs::read_dir(git_dir.join("objects/pack"))
        .unwrap()
        .filter(|entry| {
            entry
                .as_ref()
                .unwrap()
                .path()
                .extension()
                .is_some_and(|ext| ext == "pack")
        })
        .count()
}

/// Adds `count` packs to `git_dir`, each holding one blob that nothing refers to. Returns
/// the blobs.
fn add_unreachable_packs(git_dir: &Path, count: usize) -> Vec<String> {
    (0..count)
        .map(|i| {
            let file = git_dir.join(format!("junk-{i}"));
            std::fs::write(&file, format!("unreachable {i}")).unwrap();
            let blob = git(git_dir, &["hash-object", "-w", file.to_str().unwrap()]);
            let blob = blob.trim().to_owned();
            let pack = git_dir.join("objects/pack/pack");
            let mut child = Command::new("git")
                .args(["pack-objects", "-q", pack.to_str().unwrap()])
                .env("GIT_DIR", git_dir)
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::null())
                .spawn()
                .unwrap();
            std::io::Write::write_all(child.stdin.as_mut().unwrap(), blob.as_bytes()).unwrap();
            assert!(child.wait().unwrap().success());
            std::fs::remove_file(git_dir.join("objects").join(&blob[..2]).join(&blob[2..]))
                .unwrap();
            std::fs::remove_file(file).unwrap();
            blob
        })
        .collect()
}

/// A small transfer leaves loose objects behind, not a pack: a pack per sync would pile up.
#[test]
fn small_transfers_leave_no_pack() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    hive.sync_all().unwrap();

    let (alpha_git, hub_git) = (alpha.path().join(".git"), env.root().join("hub/git"));
    let before = (packs(&alpha_git), packs(&hub_git));
    beta.write_file("small", "small");
    beta.jj(&["commit", "-m", "small"]);
    hive.sync(b).unwrap();
    hive.sync(a).unwrap();
    assert_eq!((packs(&alpha_git), packs(&hub_git)), before);
}

/// Packs are consolidated once there are too many, on nodes and on the hub, but nothing is
/// deleted, not even objects nothing refers to.
#[test]
fn packs_are_consolidated_and_nothing_is_lost() {
    if musubi_jj::objects::on_battery() {
        eprintln!("skipped: on battery, musubi defers its gc");
        return;
    }
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    hive.sync_all().unwrap();

    let (alpha_git, hub_git) = (alpha.path().join(".git"), env.root().join("hub/git"));
    let mut blobs = vec![];
    for git_dir in [&alpha_git, &hub_git] {
        git(git_dir, &["config", "gc.autoPackLimit", "3"]);
        git(git_dir, &["config", "gc.autoDetach", "false"]);
        blobs.push((git_dir, add_unreachable_packs(git_dir, 5)));
    }
    beta.write_file("small", "small");
    beta.jj(&["commit", "-m", "small"]);
    hive.sync(b).unwrap();
    hive.sync(a).unwrap();
    for (git_dir, blobs) in blobs {
        assert!(
            packs(git_dir) <= 2,
            "{} packs in {git_dir:?}",
            packs(git_dir)
        );
        for blob in blobs {
            git(git_dir, &["cat-file", "-e", &blob]);
        }
    }
    hive.sync_all().unwrap();
}

/// jj-lib's git backend sizes its table of pack indexes when it opens the repository. A
/// node that has been running while packs were added still reads the objects it receives.
#[test]
fn node_keeps_up_as_packs_pile_up() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    hive.sync_all().unwrap();

    let alpha_git = alpha.path().join(".git");
    // Not consolidated, as with `jj git fetch` run often and gc disabled.
    git(&alpha_git, &["config", "gc.auto", "0"]);
    add_unreachable_packs(&alpha_git, 40);
    // Enough objects to arrive as a pack.
    for i in 0..120 {
        beta.write_file(&format!("file-{i}"), &format!("file {i}"));
    }
    beta.jj(&["commit", "-m", "many files"]);
    hive.sync(b).unwrap();
    hive.sync(a).unwrap();
    hive.sync_all().unwrap();
}

/// Views go as deltas against their parent's: an operation that moves one bookmark among
/// hundreds costs about that bookmark, not the whole view.
#[test]
fn views_travel_as_deltas() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let names: Vec<String> = (0..400).map(|i| format!("bookmark-{i}")).collect();
    let mut args = vec!["bookmark", "create", "-r", "root()"];
    args.extend(names.iter().map(String::as_str));
    alpha.jj(&args);
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    hive.sync_all().unwrap();
    let canonical = hive.hub.store().canonical();
    let head = canonical
        .read_operation(&CanonicalOp(hive.hub_head()))
        .unwrap();
    let view = canonical.view_bytes(&head.view_id).unwrap().len() as u64;

    alpha.write_file("small", "small");
    alpha.jj(&["bookmark", "set", "bookmark-7", "-r", "@"]);
    let uploaded = hive.members[a].uploaded;
    hive.sync(a).unwrap();
    let uploaded = hive.members[a].uploaded - uploaded;
    let downloaded = downloaded_by_sync(&mut hive, b);
    assert!(
        uploaded < view / 4 && downloaded < view / 4,
        "a {view}-byte view: {uploaded} bytes up, {downloaded} down"
    );
}

/// A hub that lost the last heads it accepted, as a power cut can make it, goes back to an
/// older one. Nodes that knew the lost heads follow it, rather than pushing against it, again
/// and again, and ignoring what it announces: even once it has accepted another head with
/// the sequence number of one they knew.
#[test]
fn nodes_follow_a_hub_that_went_back() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let hub_dir = env.root().join("hub");
    let mut hive = Hive::new(&hub_dir, Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    for i in 0..3 {
        alpha.write_file("f", &format!("{i}"));
        alpha.jj(&["commit", "-m", &format!("before {i}")]);
        hive.sync(a).unwrap();
        hive.sync(b).unwrap();
    }
    let before = hive.hub.store().head().0;
    let heads = hub_dir.join("heads");
    let text = std::fs::read_to_string(&heads).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    std::fs::write(&heads, lines[..lines.len() - 2].join("\n") + "\n").unwrap();
    hive.restart_hub().unwrap();
    assert_eq!(hive.hub.store().head().0, before - 2);
    beta.write_file("g", "beta");
    beta.jj(&["commit", "-m", "from beta"]);
    hive.sync(b).unwrap();
    assert_eq!(hive.hub.store().head().0, before - 1);
    alpha.write_file("f", "after");
    alpha.jj(&["commit", "-m", "from alpha"]);
    hive.sync(a).unwrap();
    hive.sync(b).unwrap();
    assert!(beta.jj(&["log", "-r", "all()"]).contains("from alpha"));
    assert!(alpha.jj(&["log", "-r", "all()"]).contains("from beta"));
    assert_eq!(hive.members[a].core.known(), hive.members[b].core.known());
    assert_eq!(hive.members[a].core.known().seq, hive.hub.store().head().0);
}

/// A hive whose store was corrupt, made again empty, fills from its machines' repositories
/// as they sync, without their restarting: they follow it back to its root, then one pushes
/// all it has, and one with nothing to push learns what the other pushed.
#[test]
fn a_remade_hive_fills_from_its_machines() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let hub_dir = env.root().join("hub");
    let mut hive = Hive::new(&hub_dir, Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    for i in 0..3 {
        alpha.write_file("f", &format!("{i}"));
        alpha.jj(&["commit", "-m", &format!("before {i}")]);
        hive.sync(a).unwrap();
        hive.sync(b).unwrap();
    }
    // Torn by a power cut.
    let heads = hub_dir.join("heads");
    let mut torn = std::fs::read(&heads).unwrap();
    torn.extend_from_slice(b"9 0123456789a");
    std::fs::write(&heads, torn).unwrap();
    // As the hub makes it again (`HubDir::remake`), which it does when opening the store
    // fails, so with the store closed: Windows can't rename a directory with files open in it.
    hive.hub = HubAdapter::init(&env.root().join("meanwhile"), Backend::GIT).unwrap();
    std::fs::rename(&hub_dir, env.root().join("corrupt")).unwrap();
    musubi_hub::store::HubStore::init(&hub_dir, Backend::GIT).unwrap();
    hive.restart_hub().unwrap();
    alpha.write_file("f", "after");
    alpha.jj(&["commit", "-m", "after"]);
    hive.sync(a).unwrap();
    hive.sync(b).unwrap();
    assert!(beta.jj(&["log", "-r", "all()"]).contains("after"));
    assert_eq!(
        hive.members[a].core.known(),
        hive.members[b].core.known(),
        "both know the head alpha pushed"
    );
    assert_eq!(hive.members[a].core.known().seq, hive.hub.store().head().0);
}

fn observe<T>(target: &'static str, run: impl FnOnce() -> T) -> (T, Vec<&'static str>) {
    use std::sync::{Arc, Mutex};
    use tracing_subscriber::layer::{Context, SubscriberExt as _};

    struct Work(&'static str, Arc<Mutex<Vec<&'static str>>>);
    impl<S: tracing::Subscriber> tracing_subscriber::Layer<S> for Work {
        fn on_event(&self, event: &tracing::Event<'_>, _: Context<'_, S>) {
            if event.metadata().target() == self.0 {
                self.1.lock().unwrap().push(event.metadata().name());
            }
        }
    }
    let calls = Arc::default();
    let events = tracing_subscriber::registry().with(Work(target, Arc::clone(&calls)));
    let result = tracing::subscriber::with_default(events, run);
    (result, std::mem::take(&mut *calls.lock().unwrap()))
}

/// A diamond above an accepted prefix, with one view shared across the boundary.
#[test]
fn closure_reads_each_operation_and_view_once() {
    use jj_lib::op_store::{Operation, View};
    use musubi_hub::store::HubStore;

    let dir = musubi_testutil::tempdir();
    let mut hub = HubStore::init(&dir.path().join("hub"), Backend::Simple).unwrap();
    let view = hub
        .canonical()
        .write_view(&View::make_root(Backend::Simple.root_commit()))
        .unwrap();
    let write = |hub: &HubStore, name: &str, parents: &[&CanonicalOp]| {
        let mut op = Operation::make_root(view.clone());
        op.metadata.description = name.to_owned();
        op.parents = parents.iter().map(|p| p.0.clone()).collect();
        hub.canonical().write_operation(&op).unwrap()
    };
    let mut base = hub.canonical().root_operation_id().clone();
    for _ in 0..32 {
        base = write(&hub, "prefix", &[&base]);
    }
    let checked = hub.check_closure(&base.0).unwrap();
    hub.set_head(1, checked).unwrap();
    // An incomplete push has no connectivity check, so shouldn't read the boundary.
    let absent = CanonicalOp(jj_lib::op_store::OperationId::from_bytes(&[1; 64]));
    let (incomplete, calls) = observe("musubi::log", || hub.check_closure(&absent.0).unwrap());
    assert!(!incomplete.missing().is_empty());
    assert!(calls.is_empty());

    // An operation can arrive before its commits. Read its view, but leave the
    // accepted head's distinct view alone until there is connectivity to check.
    let missing = jj_lib::backend::CommitId::from_bytes(&[7; 64]);
    let mut novel = View::make_root(missing);
    novel.head_ids.insert(Backend::Simple.root_commit());
    let mut op = Operation::make_root(hub.canonical().write_view(&novel).unwrap());
    op.parents.push(base.0.clone());
    let pending = hub.canonical().write_operation(&op).unwrap();
    let (incomplete, calls) = observe("musubi::log", || hub.check_closure(&pending.0).unwrap());
    assert!(
        incomplete
            .missing()
            .iter()
            .any(|s| s.starts_with("commit "))
    );
    assert_eq!(calls, ["operation", "operation", "view"]);

    let left = write(&hub, "left", &[&base]);
    let right = write(&hub, "right", &[&base]);
    let tip = write(&hub, "merge", &[&left, &right]);
    let (checked, mut calls) = observe("musubi::log", || hub.check_closure(&tip.0).unwrap());
    assert!(checked.missing().is_empty());
    assert!(checked.reaches_head());
    calls.sort_unstable();
    assert_eq!(
        calls,
        ["operation", "operation", "operation", "operation", "view"]
    );
}

/// Rebuilding backwards from the proposed tip would repeatedly apply the same deltas.
#[test]
fn closure_rebuilds_a_chain_of_views_in_one_pass() {
    use jj_lib::op_store::{Operation, View};
    use musubi_hub::store::HubStore;

    let dir = musubi_testutil::tempdir();
    let path = dir.path().join("hub");
    let mut hub = HubStore::init(&path, Backend::Simple).unwrap();
    let mut tip = hub.canonical().root_operation_id().clone();
    let root = Backend::Simple.root_commit();
    for i in 0..12 {
        let mut view = View::make_root(root.clone());
        view.wc_commit_ids
            .insert(format!("w{i}").into(), root.clone());
        let mut op = Operation::make_root(hub.canonical().write_view(&view).unwrap());
        op.parents.push(tip.0);
        tip = hub.canonical().write_operation(&op).unwrap();
        if i == 9 {
            let checked = hub.check_closure(&tip.0).unwrap();
            hub.set_head(1, checked).unwrap();
        }
    }
    drop(hub);
    let cold = HubStore::open(&path).unwrap();
    let (checked, calls) = observe("musubi::delta", || cold.check_closure(&tip.0).unwrap());
    assert!(checked.missing().is_empty());
    assert_eq!(calls, ["apply"; 11]);
}

/// The entire poll, preparation, policy and idle maintenance of a settled copy.
#[test]
fn idle_sync_does_no_history_walk_or_transaction() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    let b = join(&mut hive, &beta);
    hive.sync_all().unwrap();

    let poll = |hive: &mut Hive| observe("musubi::work", || hive.sync(a).unwrap());
    let head = hive.hub_head();
    let before = hive.members[a].adapter.repo().local_heads().unwrap();
    let (steps, mut calls) = poll(&mut hive);
    assert_eq!(steps, 0);
    assert_eq!(hive.hub_head(), head);
    assert_eq!(
        hive.members[a].adapter.repo().local_heads().unwrap(),
        before
    );

    // Both phases recheck the heads against concurrent jj commands but share one
    // merged repo. No history, expiry or transaction probes fire.
    let reads = calls.iter().filter(|&&name| name == "local_heads").count();
    assert!((1..=14).contains(&reads), "{calls:?}");
    calls.retain(|&name| name != "local_heads");
    assert_eq!(calls, ["merged_repo"]);

    // Exercise the probes. One new setting costs a transaction and a push.
    alpha.jj(&["config", "set", "--repo", "musubi.forget-after", "1h"]);
    let (steps, calls) = poll(&mut hive);
    assert_eq!(steps, 2);
    assert_eq!(
        calls.iter().filter(|&&name| name == "transaction").count(),
        1
    );
    assert!(calls.contains(&"ancestors_excluding"), "{calls:?}");
    assert_eq!(hive.sync(a).unwrap(), 0);

    // Forgetting alpha hides its empty working copy. Nothing needs rebasing
    // until its parents move.
    let key = hive.members[a].adapter.repo().machine().key().to_owned();
    assert!(
        hive.members[b]
            .adapter
            .repo_mut()
            .forget_copy(&key, "alpha")
            .unwrap()
    );
    hive.sync_all().unwrap();
    let (steps, calls) = poll(&mut hive);
    assert_eq!(steps, 0);
    assert!(!calls.contains(&"transaction"), "{calls:?}");
}

/// A native command can publish between maintenance's observation and the decision
/// to stop. Use the clock callback to put it there without racing the test runner.
#[test]
fn maintenance_notices_concurrent_work() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = join(&mut hive, &alpha);
    hive.sync_all().unwrap();
    // First change the head after the idle decision, before maintenance starts.
    hive.fetch(a).unwrap();
    let member = &mut hive.members[a];
    assert!(matches!(
        member.core.step(&mut member.adapter).unwrap(),
        Step::Idle
    ));
    alpha.jj(&["describe", "-m", "before maintenance"]);
    assert!(member.adapter.when_idle(&member.core).unwrap());
    hive.sync_all().unwrap();

    // Then change it after maintenance has loaded the head.
    let before = hive.hub_head();
    let node = hive.members[a].adapter.repo_mut();
    let more = node
        .maintain(
            &CanonicalOp(before.clone()),
            || {
                alpha.jj(&["describe", "-m", "concurrent work"]);
                SystemTime::now()
            },
            Duration::ZERO,
        )
        .unwrap();
    assert!(more);
    hive.sync_all().unwrap();
    assert_ne!(hive.hub_head(), before);
}
