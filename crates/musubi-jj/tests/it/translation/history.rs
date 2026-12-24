//! Compare supplied jj histories with their canonical and realized graphs and the
//! receiver's Git export. The merge views are inputs, just as in the history oracle.

use std::path::Path;
use std::sync::Arc;

use hegel::TestCase;
use hegel::generators as gs;
use jj_lib::object_id::ObjectId as _;
use jj_lib::op_store::{RefTarget, RemoteRef, RemoteRefState, View};
use jj_lib::ref_name::{GitRefNameBuf, RefName, RemoteName};
use jj_lib::repo::{ReadonlyRepo, Repo as _};
use musubi_jj::node::CANONICAL_ATTRIBUTE;
use musubi_jj::op_id::{CanonicalOp, LocalOp};
use musubi_testutil::{TestEnv, TestRepo};
use pollster::FutureExt as _;
use serde_json::json;

use super::{open, ship_objects, ship_operations};
use crate::oracle::Oracle;
use Target::{Absent, Left, LeftRight, Right, RightThird, Third, Triple};

/// Indices into the oracle's target table. The three commits are in commit-id order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Target {
    Absent,
    Left,
    Right,
    Third,
    LeftRight,
    RightThird,
    Triple,
}

/// Parents number the common base 0, then the rows starting at 1. The sender's Git
/// record belongs to its view alone and must never furnish the receiver's answer.
#[derive(Debug)]
pub(super) struct Row {
    target: Target,
    parents: Vec<usize>,
    record: Target,
}

pub(super) fn operation(target: Target, parents: impl Into<Vec<usize>>) -> Row {
    let record = match target {
        LeftRight | RightThird | Triple => Absent,
        resolved => resolved,
    };
    Row {
        target,
        parents: parents.into(),
        record,
    }
}

impl Row {
    pub(super) fn record(mut self, value: Target) -> Self {
        self.record = value;
        self
    }
}

/// A four-parent merge and a five-parent merge both descend from a three-parent
/// merge and three independent restores. The final merge has several closest common
/// ancestors. The fourth parent of operation 12 is its first match.
#[test]
fn repeated_merges_keep_each_shared_ancestor() {
    let mut rows = vec![
        operation(Left, [0]),
        operation(Right, [0]),
        operation(Third, [0]),
        operation(LeftRight, [1]).record(Left),
        operation(LeftRight, [2]).record(Right),
        operation(RightThird, [3]).record(Third),
        operation(RightThird, [6, 4, 5]),
        operation(Triple, [2]).record(Right),
        operation(LeftRight, [3]).record(Third),
        operation(RightThird, [1]).record(Left),
        operation(LeftRight, [2]).record(Right),
        operation(LeftRight, [7, 8, 10, 9]),
        operation(LeftRight, [11, 10, 9, 8, 7]),
    ];
    rows.push(operation(LeftRight, [12, 13]));
    assert_eq!(check(&rows), Third);
    rows.pop();
    rows.push(operation(LeftRight, [13, 12]));
    assert_eq!(check(&rows), Right);
}

/// A changed conflict follows the previous conflict to its absent expectation.
/// Even with a private record on the sender, the receiver must delete its Git ref.
#[test]
fn changed_conflict_inherits_absence() {
    let rows = [
        operation(Absent, [0]),
        operation(LeftRight, [1]),
        operation(Triple, [2]),
        operation(Third, [0]),
        operation(Triple, [4, 3]).record(Left),
    ];
    assert_eq!(check(&rows), Absent);
}

#[hegel::composite]
fn history(tc: &TestCase) -> Vec<Row> {
    let width = || tc.draw(gs::integers::<usize>().min_value(2).max_value(5));
    let resolved = || tc.draw(gs::sampled_from(vec![Left, Right, Third, Absent]));
    let conflict = || tc.draw(gs::sampled_from(vec![LeftRight, RightThird, Triple]));
    let mut rows = vec![];
    let mut tips = vec![];
    for _ in 0..width() {
        let value = resolved();
        rows.push(operation(value, [0]));
        for _ in 0..tc.draw(gs::integers::<usize>().max_value(2)) {
            rows.push(operation(conflict(), [rows.len()]).record(value));
        }
        tips.push(rows.len());
    }
    // Competing merges of overlapping subsets give the next round several merge
    // bases. The first merge includes every branch so all generated rows survive.
    for _ in 0..tc.draw(gs::integers::<usize>().max_value(2)) {
        let mut merged = vec![];
        for i in 0..width() {
            let mut parents = tc.draw(gs::permutations(tips.clone()));
            if i != 0 {
                parents
                    .truncate(tc.draw(gs::integers::<usize>().min_value(2).max_value(tips.len())));
            }
            rows.push(operation(conflict(), parents).record(resolved()));
            merged.push(rows.len());
        }
        tips = merged;
    }
    rows.push(operation(conflict(), tc.draw(gs::permutations(tips))).record(resolved()));
    rows
}

#[hegel::test(profile = "translation")]
fn generated_translation_conforms(tc: TestCase) {
    check(&tc.draw(history()));
}

struct Source {
    repo: Arc<ReadonlyRepo>,
    targets: [RefTarget; 7],
}

impl Source {
    fn new(a: &TestRepo) -> Self {
        let repo = a.loader().load_at_head(None).block_on().unwrap();
        let mut tx = repo.start_transaction();
        let mut sides = ["one", "two", "three"].map(|description| {
            tx.repo_mut()
                .new_commit(
                    vec![repo.store().root_commit_id().clone()],
                    repo.store().empty_merged_tree(),
                )
                .set_description(description)
                .write()
                .block_on()
                .unwrap()
                .id()
                .clone()
        });
        sides.sort();
        let repo = tx.commit("conflict sides").block_on().unwrap();
        let [a, b, c] = sides.map(Some);
        let targets = [
            RefTarget::absent(),
            RefTarget::resolved(a.clone()),
            RefTarget::resolved(b.clone()),
            RefTarget::resolved(c.clone()),
            RefTarget::from_removes_adds([None], [a.clone(), b.clone()]),
            RefTarget::from_removes_adds([None], [b.clone(), c.clone()]),
            RefTarget::from_removes_adds([None, None], [a, b, c]),
        ];
        Self { repo, targets }
    }

    /// Compute the expected value before translation, without consulting any
    /// operation, id or view supplied by musubi. A restore can inherit absence.
    fn expected(&self, rows: &[Row]) -> Target {
        let mut nodes = vec![json!({"target": 0, "parents": [], "boundary": true,
            "known": [], "recorded": []})];
        nodes.extend(rows.iter().map(|row| {
            json!({"target": row.target as usize,
            "parents": row.parents, "boundary": false, "known": [], "recorded": []})
        }));
        let sides = [LeftRight, RightThird, Triple].map(|conflict| {
            let candidates: Vec<_> = self.targets[conflict as usize]
                .iter()
                .step_by(2)
                .flatten()
                .map(|id| {
                    let index = self
                        .targets
                        .iter()
                        .position(|t| t.as_normal() == Some(id))
                        .unwrap();
                    let time = self
                        .repo
                        .store()
                        .get_commit(id)
                        .unwrap()
                        .committer()
                        .timestamp
                        .timestamp
                        .0;
                    (time, index)
                })
                .collect();
            json!({"target": conflict as usize, "candidates": candidates})
        });
        let answer = Oracle::query(&json!({"op": "expected", "nodes": nodes,
            "head": rows.len(), "resolved": [0, 1, 2, 3], "sides": sides}));
        [Absent, Left, Right, Third][answer["value"].as_u64().unwrap() as usize]
    }

    fn bookmark(&self, row: &Row) -> RemoteRef {
        RemoteRef {
            target: self.targets[row.target as usize].clone(),
            state: RemoteRefState::Tracked,
        }
    }

    fn write(&self, rows: &[Row]) -> Vec<LocalOp> {
        let mut ids = vec![LocalOp(self.repo.operation().id().clone())];
        let store = self.repo.op_store();
        for row in rows {
            let mut view = self.repo.view().store_view().clone();
            if row.target != Absent {
                view.remote_views
                    .entry(RemoteName::new("origin").to_owned())
                    .or_default()
                    .bookmarks
                    .insert(RefName::new("x").to_owned(), self.bookmark(row));
            }
            // Save the same value as a shared tag. Translation must retain the
            // tag and drop the private record even when both name the same commit.
            if row.record != Absent {
                view.local_tags.insert(
                    RefName::new("saved").to_owned(),
                    self.targets[row.record as usize].clone(),
                );
                view.git_refs
                    .insert(REF.into(), self.targets[row.record as usize].clone());
            }
            let mut op = self.repo.operation().store_operation().clone();
            op.metadata.description = format!("history operation {}", ids.len());
            op.parents = row.parents.iter().map(|&p| ids[p].0.clone()).collect();
            op.view_id = store.write_view(&view).block_on().unwrap();
            let id = store.write_operation(&op).block_on().unwrap();
            let written = store.read_operation(&id).block_on().unwrap();
            assert_eq!(written.parents, op.parents);
            self.check_view(
                &store.read_view(&written.view_id).block_on().unwrap(),
                row,
                row.record,
            );
            ids.push(LocalOp(id));
        }
        ids
    }

    fn check_view(&self, view: &View, row: &Row, record: Target) {
        let actual = view
            .remote_views
            .get(RemoteName::new("origin"))
            .and_then(|remote| remote.bookmarks.get(RefName::new("x")));
        assert_eq!(
            actual.cloned(),
            (row.target != Absent).then(|| self.bookmark(row))
        );
        assert_eq!(
            view.local_tags.get(RefName::new("saved")),
            (row.record != Absent).then(|| &self.targets[row.record as usize])
        );
        let name: GitRefNameBuf = REF.into();
        assert_eq!(
            view.git_refs.get(&name),
            (record != Absent).then(|| &self.targets[record as usize])
        );
    }
}

const REF: &str = "refs/remotes/origin/x";

/// Match the complete source history after one recursive canonicalization. Pairs
/// of nodes with identical views must still have distinct operation identities.
fn canonical_history(a: &TestRepo, source: &Source, rows: &[Row]) -> Vec<CanonicalOp> {
    let ids = source.write(rows);
    let mut node = open(a);
    node.canonicalize(ids.last().unwrap()).unwrap();
    let shared: Vec<_> = ids
        .iter()
        .map(|id| node.canonical_of(id).unwrap())
        .collect();
    let store = node.canonical_store();
    for (i, row) in rows.iter().enumerate() {
        let op = store.read_operation(&shared[i + 1]).unwrap();
        assert_eq!(
            op.metadata.description,
            format!("history operation {}", i + 1)
        );
        assert_eq!(
            op.parents,
            row.parents
                .iter()
                .map(|&p| shared[p].0.clone())
                .collect::<Vec<_>>()
        );
        source.check_view(&store.read_view(&op.view_id).unwrap(), row, Absent);
    }
    drop(node);
    std::fs::remove_file(a.repo_path().join("musubi/translation")).unwrap();
    let mut rebuilt = open(a);
    rebuilt.canonicalize(ids.last().unwrap()).unwrap();
    for (id, expected) in ids.iter().zip(&shared) {
        assert_eq!(rebuilt.canonical_of(id).as_ref(), Some(expected));
        assert_eq!(rebuilt.local_of(expected).as_ref(), Some(id));
    }
    shared
}

pub(super) fn check(rows: &[Row]) -> Target {
    let fixture = musubi_testutil::recorded(
        Path::new(env!("CARGO_TARGET_TMPDIR")),
        "translation-history",
        |dir| {
            let env = TestEnv::new();
            env.init_repo("alpha");
            env.init_repo("beta");
            env.save(dir);
        },
    );
    let env = TestEnv::restore(&fixture);
    let a = env.repo_handle("alpha");
    let b = env.repo_handle("beta");
    let source = Source::new(&a);
    let winner = source.expected(rows);
    let canonical = canonical_history(&a, &source, rows);
    let sender = open(&a);
    let mut receiver = open(&b);
    let last = rows.len();
    ship_objects(&sender, &receiver, &canonical[last]);
    ship_operations(&sender, &receiver, &canonical[last]);
    // An absent expectation must delete a known conflict term. Starting
    // without the ref would also pass if the export simply did nothing.
    if winner == Absent {
        let term = source.targets[Right as usize].as_normal().unwrap();
        assert!(
            source.targets[rows[last - 1].target as usize]
                .adds()
                .flatten()
                .any(|id| id == term)
        );
        b.git(&["update-ref", REF, &term.hex()]);
    }
    let tip = receiver.advance(&canonical[last]).unwrap();
    drop(receiver);
    std::fs::remove_file(b.repo_path().join("musubi/translation")).unwrap();
    let mut fresh = open(&b);
    let store = fresh.loader().op_store();

    // A colocated copy can publish a merge above the returned realization.
    // Inspect the actual head before asking musubi to canonicalize anything.
    let published = fresh.local_heads().unwrap();
    let [head] = published.as_slice() else {
        panic!("expected one published head, found {published:?}");
    };
    let op = store.read_operation(&head.0).block_on().unwrap();
    let view = store.read_view(&op.view_id).block_on().unwrap();
    source.check_view(&view, &rows[last - 1], winner);
    let mut ancestors = vec![head.0.clone()];
    loop {
        let id = ancestors
            .pop()
            .expect("published head lost the realization");
        if id == tip.0 {
            break;
        }
        ancestors.extend(store.read_operation(&id).block_on().unwrap().parents);
    }

    // Follow native edges in order. Each shared ancestor must have exactly one
    // reachable realization, including where branches meet more than once.
    let mut native = vec![None; canonical.len()];
    let mut pending = vec![(last, tip.0.clone())];
    while let Some((i, id)) = pending.pop() {
        if let Some(previous) = &native[i] {
            assert_eq!(previous, &LocalOp(id), "duplicate realization at {i}");
            continue;
        }
        let op = store.read_operation(&id).block_on().unwrap();
        native[i] = Some(LocalOp(id));
        assert_eq!(
            op.metadata.attributes[CANONICAL_ATTRIBUTE],
            canonical[i].0.hex()
        );
        if i == 0 {
            continue;
        }
        let row = &rows[i - 1];
        assert_eq!(op.metadata.description, format!("history operation {i}"));
        assert_eq!(op.parents.len(), row.parents.len());
        pending.extend(row.parents.iter().copied().zip(op.parents));
        let view = store.read_view(&op.view_id).block_on().unwrap();
        source.check_view(&view, row, if i == last { winner } else { Absent });
    }
    let git = gix::open(b.path()).unwrap();
    let actual = git
        .try_find_reference(REF)
        .unwrap()
        .map(|reference| reference.target().try_id().unwrap().to_string());
    assert_eq!(
        actual,
        source.targets[winner as usize]
            .as_normal()
            .map(|id| id.hex())
    );

    assert_eq!(fresh.canonicalize(&tip).unwrap(), canonical[last]);
    for (id, expected) in native.into_iter().zip(&canonical) {
        let id = id.expect("missing ancestor");
        assert_eq!(fresh.canonical_of(&id).as_ref(), Some(expected));
        assert_eq!(fresh.local_of(expected), Some(id));
    }
    winner
}
