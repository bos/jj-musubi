//! The check and the store calls of a move (docs/internals/conformance.md, "Moving op heads").
#![allow(clippy::unwrap_used)]

use std::sync::Arc;
use std::sync::Mutex;

use async_trait::async_trait;
use hegel::TestCase;
use hegel::generators as gs;
use jj_lib::op_heads_store::OpHeadsStore;
use jj_lib::op_heads_store::OpHeadsStoreError;
use jj_lib::op_heads_store::OpHeadsStoreLock;
use jj_lib::op_store::OperationId;
use jj_lib::repo::RepoLoader;
use musubi_testutil::TestEnv;
use pollster::FutureExt as _;
use serde_json::Value;
use serde_json::json;

use super::NodeRepo;
use super::heads::plan::same;
use crate::op_id::LocalOp;
use crate::oracle::Oracle;

/// Whether the op heads are those musubi read.
#[hegel::test(profile = "op-heads")]
fn same_conformance(tc: TestCase) {
    let ids = || gs::vecs(gs::integers::<u32>().max_value(3)).max_size(4);
    let a = tc.draw(ids());
    let b = tc.draw(ids());
    let modelled = Oracle::query(&json!({"op": "opHeads", "call": "same", "a": a, "b": b}));
    assert_eq!(
        json!({"ok": true, "same": same(&a, &b)}),
        modelled,
        "{a:?} and {b:?}"
    );
}

#[derive(Debug)]
struct Recording {
    inner: Arc<dyn OpHeadsStore>,
    labels: Vec<OperationId>,
    events: Mutex<Vec<Value>>,
    landing: Mutex<Option<(usize, usize)>>,
}

impl Recording {
    fn label(&self, id: &OperationId) -> usize {
        self.labels.iter().position(|known| known == id).unwrap()
    }

    fn heads(&self) -> Vec<usize> {
        self.inner
            .get_op_heads()
            .block_on()
            .unwrap()
            .iter()
            .map(|id| self.label(id))
            .collect()
    }
}

struct Held<'a> {
    _guard: Box<dyn OpHeadsStoreLock + 'a>,
    store: &'a Recording,
}

impl OpHeadsStoreLock for Held<'_> {}

impl Drop for Held<'_> {
    fn drop(&mut self) {
        self.store.events.lock().unwrap().push(json!("release"));
    }
}

#[async_trait]
impl OpHeadsStore for Recording {
    fn name(&self) -> &str {
        self.inner.name()
    }

    async fn lock(&self) -> Result<Box<dyn OpHeadsStoreLock + '_>, OpHeadsStoreError> {
        let guard = self.inner.lock().await?;
        self.events.lock().unwrap().push(json!("lock"));
        Ok(Box::new(Held {
            _guard: guard,
            store: self,
        }))
    }

    async fn get_op_heads(&self) -> Result<Vec<OperationId>, OpHeadsStoreError> {
        let heads = self.inner.get_op_heads().await?;
        let read: Vec<_> = heads.iter().map(|id| self.label(id)).collect();
        self.events.lock().unwrap().push(json!({"read": read}));
        Ok(heads)
    }

    async fn update_op_heads(
        &self,
        old: &[OperationId],
        new: &OperationId,
    ) -> Result<(), OpHeadsStoreError> {
        self.inner.update_op_heads(old, new).await?;
        let landing = self.landing.lock().unwrap().take();
        if let Some((old, new)) = landing {
            self.inner
                .update_op_heads(std::slice::from_ref(&self.labels[old]), &self.labels[new])
                .await?;
        }
        // A completed update adds first, then removes. heads_laws checks jj's order.
        let mut events = self.events.lock().unwrap();
        events.push(json!({"add": self.label(new)}));
        for id in old {
            events.push(json!({"del": self.label(id)}));
        }
        Ok(())
    }
}

/// A stale plan with a competing write, a move adding two heads, and a move under
/// the caller's lock. Inspect the raw op heads before jj has a chance to merge them.
#[test]
fn replace_heads_follows_the_race_model() {
    let env = TestEnv::new();
    let repo = env.init_repo("alpha");
    let mut node = NodeRepo::open(&repo.repo_path(), &repo.settings()).unwrap();
    let loader = &node.loader;
    let ops = loader.op_store();
    let inner = loader.op_heads_store().clone();
    let [base] = inner.get_op_heads().block_on().unwrap().try_into().unwrap();
    let template = ops.read_operation(&base).block_on().unwrap();
    let mut labels = vec![base];
    for parents in [
        &[0usize][..],
        &[0],
        &[1],
        &[1],
        &[2, 3, 4],
        &[5],
        &[5],
        &[6],
        &[6],
    ] {
        let mut op = template.clone();
        op.parents = parents.iter().map(|&p| labels[p].clone()).collect();
        op.metadata.description = format!("operation {}", labels.len());
        labels.push(ops.write_operation(&op).block_on().unwrap());
    }
    let store = Arc::new(Recording {
        inner,
        labels,
        events: Mutex::default(),
        landing: Mutex::default(),
    });
    node.loader = RepoLoader::new(
        loader.settings().clone(),
        loader.store().clone(),
        loader.workspace_store().clone(),
        ops.clone(),
        store.clone(),
        loader.index_store().clone(),
        loader.submodule_store().clone(),
    );

    let check = |read: &[usize], new: &[usize], remove: bool, nested: bool| {
        let model = Oracle::query(&json!({
            "op": "opHeads", "call": "move", "read": read, "new": new, "remove": remove,
            "heads": store.heads(),
        }));
        let local = |ns: &[usize]| {
            ns.iter()
                .map(|&n| LocalOp(store.labels[n].clone()))
                .collect::<Vec<_>>()
        };
        let lock = nested.then(|| node.lock_heads(&*store).unwrap());
        let moved = node
            .replace_heads(&local(read), &local(new), remove)
            .unwrap();
        drop(lock);
        let observed = std::mem::take(&mut *store.events.lock().unwrap());
        assert_eq!(json!(observed), model["events"]);
        assert_eq!(json!(moved), model["moved"]);
        let mut actual = store.heads();
        let mut predicted: Vec<usize> = serde_json::from_value(model["heads"].clone()).unwrap();
        actual.sort_unstable();
        predicted.sort_unstable();
        assert_eq!(actual, predicted);
    };
    let ids = &store.labels;
    store
        .inner
        .update_op_heads(&ids[..1], &ids[1])
        .block_on()
        .unwrap();
    store
        .inner
        .update_op_heads(&[], &ids[2])
        .block_on()
        .unwrap();
    check(&[1], &[3], true, false);
    check(&[0, 1], &[3], true, false);
    check(&[1, 2], &[2, 3, 4], true, false);
    check(&[2, 3, 4], &[5], true, true);
    check(&[5], &[6], false, false);

    // After the check, between adding 8 and replacing the old heads with 9,
    // another writer replaces 5 with 7 without taking the lock. landing_retained
    // predicts that 7 stays alongside both new heads.
    *store.landing.lock().unwrap() = Some((5, 7));
    let local = |n: usize| LocalOp(ids[n].clone());
    assert!(
        node.replace_heads(&[local(5), local(6)], &[local(8), local(9)], true)
            .unwrap()
    );
    let mut heads = store.heads();
    heads.sort_unstable();
    assert_eq!(heads, [7, 8, 9]);
}
