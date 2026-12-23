//! Joining existing repositories: state is replicated, earlier operation history is not.

#![allow(clippy::unwrap_used)]

use std::collections::BTreeSet;

use jj_lib::object_id::ObjectId as _;
use musubi_jj::node::NodeRepo;
use musubi_jj::op_id::CanonicalOp;
use musubi_testutil::TestEnv;
use musubi_testutil::TestRepo;

fn open(repo: &TestRepo) -> NodeRepo {
    NodeRepo::open(&repo.repo_path(), &repo.settings()).unwrap()
}

fn canonical_ancestry(node: &NodeRepo, head: &CanonicalOp) -> Vec<CanonicalOp> {
    let store = node.canonical_store();
    let mut seen = BTreeSet::new();
    let mut stack = vec![head.clone()];
    let mut order = vec![];
    while let Some(id) = stack.pop() {
        if id == *store.root_operation_id() || !seen.insert(id.clone()) {
            continue;
        }
        stack.extend(CanonicalOp::parents_of(&store.read_operation(&id).unwrap()));
        order.push(id);
    }
    order
}

fn sync(from: &NodeRepo, to: &mut NodeRepo, head: &CanonicalOp) {
    stage(from, to, head);
    to.advance(head).unwrap();
}

fn stage(from: &NodeRepo, to: &NodeRepo, head: &CanonicalOp) {
    let ops = canonical_ancestry(from, head);
    let wants: Vec<_> = from.required_commits(&ops).unwrap().into_iter().collect();
    let to_store = to.object_store().unwrap();
    let missing = to_store.missing(&wants).unwrap();
    let haves: Vec<_> = wants
        .iter()
        .filter(|id| !missing.contains(id))
        .cloned()
        .collect();
    let bundle = tempfile::NamedTempFile::new().unwrap();
    from.object_store()
        .unwrap()
        .export(&missing, &haves, bundle.path())
        .unwrap();
    to_store.import(bundle.path(), &missing, &haves).unwrap();
    drop(to_store);
    let (src, dst) = (from.canonical_store(), to.canonical_store());
    for id in &ops {
        let op = src.read_operation(id).unwrap();
        dst.import_view(&op.view_id, &src.view_bytes(&op.view_id).unwrap())
            .unwrap();
        dst.import_operation(id, &src.operation_bytes(id).unwrap())
            .unwrap();
    }
}

fn descriptions(repo: &TestRepo) -> BTreeSet<String> {
    repo.jj(&[
        "log",
        "-r",
        "all()",
        "--no-graph",
        "-T",
        r#"description.first_line() ++ "\n""#,
    ])
    .lines()
    .filter(|line| !line.is_empty())
    .map(str::to_owned)
    .collect()
}

#[test]
fn independent_repositories_join_and_merge() {
    let env = TestEnv::new();
    let a = env.init_repo("alpha");
    let b = env.init_repo("beta");
    for (repo, name) in [(&a, "alpha"), (&b, "beta")] {
        for i in 0..3 {
            repo.write_file(&format!("{name}-{i}"), "x");
            repo.jj(&["commit", "-m", &format!("{name} {i}")]);
        }
        repo.jj(&["bookmark", "create", name, "-r", "@-"]);
    }

    let mut a_node = open(&a);
    let a_join = a_node.create_join_operation("musubi: alpha joins").unwrap();
    // Only the join operation is replicated, not the dozen operations before it.
    assert_eq!(canonical_ancestry(&a_node, &a_join), vec![a_join.clone()]);
    assert_eq!(a_node.canonical_heads().unwrap(), vec![a_join.clone()]);

    let mut b_node = open(&b);
    let b_join = b_node.create_join_operation("musubi: beta joins").unwrap();
    sync(&a_node, &mut b_node, &a_join);
    // B's join and A's join meet at the root operation; jj merges them.
    b_node.merge_heads().unwrap();
    let b_head = b_node.canonical_heads().unwrap().pop().unwrap();
    let ancestry: BTreeSet<_> = canonical_ancestry(&b_node, &b_head).into_iter().collect();
    assert!(ancestry.contains(&a_join) && ancestry.contains(&b_join));
    assert_eq!(ancestry.len(), 3, "two joins and one merge");

    sync(&b_node, &mut a_node, &b_head);
    assert_eq!(descriptions(&a), descriptions(&b));
    assert!(descriptions(&a).contains("beta 2") && descriptions(&b).contains("alpha 2"));

    // Joins survive losing the translation cache.
    std::fs::remove_file(a.repo_path().join("musubi/translation")).unwrap();
    let mut fresh = open(&a);
    assert_eq!(fresh.canonical_heads().unwrap(), vec![b_head]);
}

/// A machine whose `git` remote view is left empty, by deleting the last bookmark it
/// exported, joins: realizing the merge of its join with another machine's, whose fields
/// here are the root's, gives what jj's merge would (which debug builds check).
#[test]
fn join_after_deleting_every_exported_bookmark() {
    let env = TestEnv::new();
    let a = env.init_repo("alpha");
    let b = env.init_repo("beta");
    for (repo, name) in [(&a, "alpha"), (&b, "beta")] {
        for i in 0..3 {
            repo.write_file(&format!("{name}-{i}"), "x");
            repo.jj(&["commit", "-m", &format!("{name} {i}")]);
        }
        repo.jj(&["bookmark", "create", name, "-r", "@-"]);
    }
    a.jj(&["bookmark", "delete", "alpha"]);

    let mut a_node = open(&a);
    let a_join = a_node.create_join_operation("musubi: alpha joins").unwrap();
    let mut b_node = open(&b);
    b_node.create_join_operation("musubi: beta joins").unwrap();
    sync(&a_node, &mut b_node, &a_join);
    b_node.merge_heads().unwrap();
    let b_head = b_node.canonical_heads().unwrap().pop().unwrap();
    sync(&b_node, &mut a_node, &b_head);
}

/// A join record a killed `musubi join` tore names nothing, and the record the next join
/// writes after it stands.
#[test]
fn a_torn_join_record_names_nothing() {
    let env = TestEnv::new();
    let repo = env.init_repo("alpha");
    let mut node = open(&repo);
    let head = node.merge_heads().unwrap();
    let first = node.create_join_operation("musubi: alpha joins").unwrap();
    drop(node);
    // As if the join had been killed while it wrote its record, before it recorded anything
    // else.
    let musubi = repo.repo_path().join("musubi");
    let torn = format!("{} {}", head.0.hex(), &first.0.hex()[..40]);
    std::fs::write(musubi.join("joins"), torn).unwrap();
    std::fs::remove_file(musubi.join("translation")).unwrap();
    let mut node = open(&repo);
    assert_eq!(node.canonical_of(&head), None);
    let second = node.create_join_operation("musubi: alpha joins").unwrap();
    drop(node);
    // The record alone.
    std::fs::remove_file(musubi.join("translation")).unwrap();
    let node = open(&repo);
    assert_eq!(node.canonical_of(&head), Some(second));
}

/// A `jj` command that loaded the repository before it joined, and wrote its operation after,
/// leaves an operation whose parent is from before the join, as `--at-op` at such an
/// operation does. The hive gets its work once jj merges it with the history since, but none
/// of the history from before the join.
#[test]
fn an_operation_from_before_the_join_doesnt_bring_its_history() {
    let env = TestEnv::new();
    let a = env.init_repo("alpha");
    a.write_file("a", "x");
    a.jj(&["commit", "-m", "before"]);
    let before = a.jj(&["op", "log", "--no-graph", "-n1", "-T", "id"]);
    a.jj(&["describe", "-m", "at the join"]);
    let mut a_node = open(&a);
    let join = a_node.create_join_operation("musubi: alpha joins").unwrap();
    drop(a_node);
    a.jj(&[
        "--at-op",
        before.trim(),
        "--ignore-working-copy",
        "bookmark",
        "create",
        "concurrent",
        "-r",
        "@-",
    ]);

    let mut a_node = open(&a);
    // Until jj merges it, the operation has no canonical form, and the hive gets the join.
    assert_eq!(a_node.local_heads().unwrap().len(), 2);
    assert_eq!(a_node.canonical_heads().unwrap(), vec![join.clone()]);
    a_node.merge_heads().unwrap();
    let head = a_node.canonical_heads().unwrap().pop().unwrap();
    let ancestry = canonical_ancestry(&a_node, &head);
    assert_eq!(
        ancestry,
        vec![head.clone(), join.clone()],
        "the merge, on the join"
    );

    let b = env.init_repo("beta");
    let mut b_node = open(&b);
    b_node.create_join_operation("musubi: beta joins").unwrap();
    sync(&a_node, &mut b_node, &head);
    let bookmarks = b.jj(&["bookmark", "list", "-T", r#"name ++ "\n""#]);
    assert!(
        bookmarks.lines().any(|line| line == "concurrent"),
        "{bookmarks}"
    );
}

/// The same for a copy that discarded the history it shared before joining afresh
/// (`--fresh`), whose history from before the join holds realizations of the hive's
/// operations, one of them on an operation of its own: they are from before the join too,
/// whether it no longer has the canonical operations they name or, joining the hive it left
/// again, has them again, rather than leaving every sync to fail. The operation's work
/// reaches the hive once jj merges it, as any operation's from before the join does.
#[test]
fn an_operation_from_before_a_fresh_join_doesnt_bring_its_history() {
    for same_hive in [false, true] {
        let env = TestEnv::new();
        let a = env.init_repo("alpha");
        let b = env.init_repo("beta");
        for (repo, name) in [(&a, "alpha"), (&b, "beta")] {
            repo.write_file(name, "x");
            repo.jj(&["commit", "-m", name]);
        }
        let mut a_node = open(&a);
        a_node.create_join_operation("musubi: alpha joins").unwrap();
        let mut b_node = open(&b);
        let old_join = b_node.create_join_operation("musubi: beta joins").unwrap();
        // Alpha works on beta's join, and beta realizes that.
        sync(&b_node, &mut a_node, &old_join);
        a_node.merge_heads().unwrap();
        drop(a_node);
        a.jj(&["describe", "-m", "alpha on beta"]);
        let mut a_node = open(&a);
        let a_head = a_node.canonical_heads().unwrap().pop().unwrap();
        sync(&a_node, &mut b_node, &a_head);
        b_node.merge_heads().unwrap();
        drop(b_node);
        let before = b.jj(&["op", "log", "--no-graph", "-n1", "-T", "id"]);
        b.jj(&["describe", "-m", "at the join"]);
        NodeRepo::discard_shared_history(&b.repo_path(), |_| {}).unwrap();
        let mut b_node = open(&b);
        let join = b_node.create_join_operation("musubi: beta joins").unwrap();
        assert_eq!(canonical_ancestry(&b_node, &join), vec![join.clone()]);
        // Alpha's workspace, which beta showed, is no member's of the hive it joined.
        let workspaces = b.jj(&["workspace", "list"]);
        assert!(!workspaces.contains('/'), "{workspaces}");
        if same_hive {
            sync(&a_node, &mut b_node, &a_head);
        }
        let heads = b_node.canonical_heads().unwrap();
        drop(b_node);
        b.jj(&[
            "--at-op",
            before.trim(),
            "--ignore-working-copy",
            "bookmark",
            "create",
            "concurrent",
            "-r",
            "@-",
        ]);

        let mut b_node = open(&b);
        let late = b_node.canonical_heads().unwrap();
        if !same_hive {
            // Until jj merges it, the operation has no canonical form.
            assert_eq!(late, heads);
        }
        b_node.merge_heads().unwrap();
        let head = b_node.canonical_heads().unwrap().pop().unwrap();
        let ancestry = canonical_ancestry(&b_node, &head);
        assert!(ancestry.contains(&join), "same hive: {same_hive}");
        // The hive it left has that history anyway.
        assert_eq!(ancestry.contains(&old_join), same_hive);
        let view = b_node.canonical_store().read_operation_view(&head).unwrap();
        assert!(
            view.local_bookmarks
                .keys()
                .any(|name| name.as_str() == "concurrent"),
            "same hive: {same_hive}"
        );
    }
}

/// The same native realization can sit below a fresh join and also parent
/// a new shared operation. Rebuilding translations must preserve both uses.
#[test]
fn a_fresh_join_can_reuse_a_realization_after_cache_loss() {
    let env = TestEnv::new();
    let a = env.init_repo("alpha");
    let b = env.init_repo("beta");
    let mut source = open(&a);
    let head = source.create_join_operation("alpha joins").unwrap();
    let mut node = open(&b);
    node.create_join_operation("beta joins").unwrap();
    sync(&source, &mut node, &head);
    let original = node.local_of(&head).unwrap();
    node.merge_heads().unwrap();
    drop(node);

    NodeRepo::discard_shared_history(&b.repo_path(), |_| {}).unwrap();
    let mut node = open(&b);
    node.create_join_operation("fresh join").unwrap();
    assert!(matches!(
        node.canonicalize(&original),
        Err(musubi_jj::node::NodeError::BeforeJoin(_))
    ));
    a.jj(&["describe", "-m", "new shared work"]);
    let child = source.canonical_heads().unwrap().pop().unwrap();
    sync(&source, &mut node, &child);
    let merge = node.merge_heads().unwrap();
    assert_eq!(node.local_of(&head).unwrap(), original);
    // Once the shared parent is back, a command on it must retain its edge.
    b.jj(&[
        "--at-op",
        &original.0.hex(),
        "--ignore-working-copy",
        "bookmark",
        "create",
        "on-parent",
        "-r",
        "heads(all())",
    ]);
    let command = node
        .local_heads()
        .unwrap()
        .into_iter()
        .find(|id| id != &merge)
        .unwrap();
    let expected = node.canonical_heads().unwrap();
    assert_eq!(expected.len(), 2);
    let translated = node.canonical_of(&command).unwrap();
    assert_eq!(node.canonical_store().parents(&translated).unwrap(), [head]);
    drop(node);
    for cached in [true, false] {
        if !cached {
            std::fs::remove_file(b.repo_path().join("musubi/translation")).unwrap();
        }
        let mut reopened = open(&b);
        assert_eq!(reopened.canonical_heads().unwrap(), expected);
        assert_eq!(reopened.canonical_of(&command), Some(translated.clone()));
    }
}

/// A poll can bring back the canonical data behind an old realization. That
/// doesn't make the private work above it part of the new hive.
#[test]
fn losing_the_fresh_join_does_not_publish_an_old_branch() {
    for (rewrite, warm) in [(false, false), (true, false), (true, true)] {
        let env = TestEnv::new();
        let a = env.init_repo("alpha");
        let b = env.init_repo("beta");
        let mut source = open(&a);
        let head = source.create_join_operation("alpha joins").unwrap();
        let mut node = open(&b);
        node.create_join_operation("beta joins").unwrap();
        sync(&source, &mut node, &head);
        let original = node.local_of(&head).unwrap();
        node.merge_heads().unwrap();
        drop(node);
        b.jj(&["describe", "-m", "private"]);
        let private = open(&b).local_heads().unwrap().pop().unwrap();
        b.jj(&["describe", "-m", "fresh"]);
        NodeRepo::discard_shared_history(&b.repo_path(), |_| {}).unwrap();
        open(&b).create_join_operation("fresh join").unwrap();
        let id = private.0.hex();
        if rewrite {
            b.jj(&["op", "abandon", "..@-"]);
            if warm {
                let mut node = open(&b);
                stage(&source, &node, &head);
                assert_eq!(node.realize(&head).unwrap(), original);
            }
            b.jj(&[
                "--ignore-working-copy",
                "--at-op",
                &id,
                "bookmark",
                "create",
                "late",
                "-r",
                "@",
            ]);
        } else {
            b.jj(&["describe", "-m", "later"]);
            b.jj(&["op", "abandon", &format!("{id}..@-")]);
        }
        b.jj(&["util", "gc", "--expire=now"]);
        let mut node = open(&b);
        stage(&source, &node, &head);
        assert!(
            matches!(
                node.canonicalize(&private),
                Err(musubi_jj::node::NodeError::MissingJoin
                    | musubi_jj::node::NodeError::BeforeJoin(_))
            ),
            "rewrite={rewrite}, warm={warm}"
        );
    }
}

/// The same after `jj op abandon` rewrote the history from before the join, join point and
/// all: the rewritten history is from before the join too.
#[test]
fn an_operation_on_rewritten_history_from_before_the_join_doesnt_bring_it() {
    let env = TestEnv::new();
    let a = env.init_repo("alpha");
    for name in ["one", "two"] {
        a.write_file(name, "x");
        a.jj(&["commit", "-m", name]);
    }
    a.jj(&["describe", "-m", "at the join"]);
    let mut a_node = open(&a);
    let join = a_node.create_join_operation("musubi: alpha joins").unwrap();
    drop(a_node);
    // Abandon the first operations, rewriting every later one, the join point among them.
    let ops = a.jj(&["op", "log", "--no-graph", "-T", r#"id ++ "\n""#]);
    let ops: Vec<&str> = ops.lines().collect();
    a.jj(&["op", "abandon", &format!("..{}", ops[ops.len() - 3])]);
    let template = r#"id ++ " " ++ description.first_line() ++ "\n""#;
    let log = a.jj(&["op", "log", "--no-graph", "-T", template]);
    let before = log
        .lines()
        .filter_map(|line| line.split_once(' '))
        .find(|(_, description)| description.starts_with("commit "))
        .map(|(id, _)| id.to_owned())
        .unwrap_or_else(|| panic!("no commit in {log}"));
    a.jj(&[
        "--at-op",
        &before,
        "--ignore-working-copy",
        "bookmark",
        "create",
        "concurrent",
        "-r",
        "@-",
    ]);

    let mut a_node = open(&a);
    assert_eq!(a_node.canonical_heads().unwrap(), vec![join.clone()]);
    a_node.merge_heads().unwrap();
    let head = a_node.canonical_heads().unwrap().pop().unwrap();
    assert_eq!(canonical_ancestry(&a_node, &head), vec![head.clone(), join]);
}

/// The names of `repo`'s workspaces.
fn workspace_names(repo: &TestRepo) -> Vec<String> {
    repo.jj(&["workspace", "list", "-T", r#"name ++ "\n""#])
        .lines()
        .map(str::to_owned)
        .collect()
}

/// A copy that joined a hive afresh goes back, with `jj op restore`, to a view from the hive it
/// left, which brings back that hive's machines' workspaces under names the hive it joined
/// gives no one, as `alpha/alpha`. jj records no directory for them, so none is the copy's
/// own: it drops them as it shows the hive's workspaces again, rather than keep them,
/// unpublished, for good, and a machine of the new hive by that name, which joins and works on
/// top of the restore, shows under its plain name, not a longer one clear of them.
#[test]
fn going_back_to_a_view_from_a_hive_left_keeps_none_of_its_workspaces() {
    let env = TestEnv::new();
    let a = env.init_repo("alpha");
    let b = env.init_repo("beta");
    let mut a_node = open(&a);
    let a_join = a_node.create_join_operation("musubi: alpha joins").unwrap();
    let mut b_node = open(&b);
    b_node.create_join_operation("musubi: beta joins").unwrap();
    sync(&a_node, &mut b_node, &a_join);
    b_node.merge_heads().unwrap();
    drop(b_node);
    assert_eq!(workspace_names(&b), ["alpha/alpha", "beta"]);
    let old = b.jj(&["op", "log", "--no-graph", "-n1", "-T", "id"]);
    NodeRepo::discard_shared_history(&b.repo_path(), |_| {}).unwrap();
    let mut b_node = open(&b);
    b_node.create_join_operation("musubi: beta joins").unwrap();
    drop(b_node);
    b.jj(&["op", "restore", old.trim()]);
    assert_eq!(workspace_names(&b), ["alpha/alpha", "beta"]);

    // A second machine named alpha joins, and works on the restore.
    let c = env.init_repo_with_hostname("alpha-two", "alpha");
    let mut c_node = open(&c);
    c_node
        .create_join_operation("musubi: a second alpha joins")
        .unwrap();
    let mut b_node = open(&b);
    b_node.merge_heads().unwrap();
    let b_head = b_node.canonical_heads().unwrap().pop().unwrap();
    sync(&b_node, &mut c_node, &b_head);
    c_node.merge_heads().unwrap();
    let c_head = c_node.canonical_heads().unwrap().pop().unwrap();
    sync(&c_node, &mut b_node, &c_head);
    b_node.merge_heads().unwrap();
    b_node.show_other_workspaces().unwrap();
    drop(b_node);
    assert_eq!(workspace_names(&b), ["alpha/default", "beta"]);
}
