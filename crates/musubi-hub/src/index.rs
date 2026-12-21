//! What a hub remembers about each hive for matching repositories to it: every remote URL
//! a join recorded and every root commit in accepted history. Both only grow.
//! With them, the machines at the accepted head, with their names there, for `musubi list`.
//! The index is a cache, updated as heads are accepted and rebuilt from the store's
//! operations and objects when it is missing or can't be read, as one an earlier release
//! wrote.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use jj_lib::backend::CommitId;
use jj_lib::object_id::ObjectId as _;
use jj_lib::op_store::OperationId;
use musubi_jj::files;
use musubi_jj::op_id::CanonicalOp;
use musubi_jj::remote_url::{JOIN_HIVE, JOIN_URL_PREFIX, JoinRemotes, RemoteBinding};
use musubi_jj::workspaces;
use serde::Deserialize;
use serde::Serialize;

use crate::store::HubStore;
use crate::store::StoreError;

const FILE: &str = "index.json";

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct HiveIndex {
    /// Remote URL hints recorded by copies when they explicitly join.
    pub urls: BTreeSet<String>,
    /// Every scoped name binding recorded by accepted joins. Multiple values are a conflict.
    pub remote_bindings: BTreeMap<String, BTreeSet<RemoteBinding>>,
    /// Hex ids of accepted commits whose only parent is the root commit.
    pub roots: BTreeSet<String>,
    /// The machines named at the accepted head, by key, each with its name there, as every
    /// copy names them (`Presence::named_with`).
    pub machines: BTreeMap<String, String>,
    /// The accepted head through which the index is complete. An older file without this
    /// field needs rebuilding anyway: it could include operations from rejected pushes.
    pub(crate) through: String,
}

impl HiveIndex {
    pub fn load(hive_dir: &Path) -> Option<Self> {
        serde_json::from_slice(&fs::read(hive_dir.join(FILE)).ok()?).ok()
    }

    pub fn save(&self, hive_dir: &Path) -> std::io::Result<()> {
        let json = serde_json::to_vec_pretty(self).map_err(std::io::Error::other)?;
        files::replace(&hive_dir.join(FILE), &json)
    }

    /// The index of accepted history. Even a rejected push can have stored its operations.
    pub fn rebuild(store: &HubStore) -> Result<Self, StoreError> {
        Self::since(store, &store.canonical().root_operation_id().0)
    }

    /// Brings a saved index up to date, starting afresh if the store went back past it.
    pub(crate) fn catch_up(&mut self, store: &HubStore) -> Result<(), StoreError> {
        if let Some(head) = OperationId::try_from_hex(&self.through)
            && store.is_accepted(&head)
        {
            if store.head().1 != &head {
                self.update(store, &head)?;
            }
        } else {
            *self = Self::rebuild(store)?;
        }
        Ok(())
    }

    /// What the operations accepted since `since` brought, with all machines at the head.
    pub fn since(store: &HubStore, since: &OperationId) -> Result<Self, StoreError> {
        let mut index = Self::default();
        index.update(store, since)?;
        Ok(index)
    }

    fn update(&mut self, store: &HubStore, since: &OperationId) -> Result<(), StoreError> {
        let ops = store.ops_since(store.head().1, since)?;
        let haves: Vec<CommitId> = store
            .required_commits(std::slice::from_ref(since))?
            .into_iter()
            .collect();
        self.add(store, &ops, &haves)?;
        self.machines = head_machines(store)?;
        self.through = store.head().1.hex();
        Ok(())
    }

    fn add(
        &mut self,
        store: &HubStore,
        ops: &[OperationId],
        haves: &[CommitId],
    ) -> Result<(), StoreError> {
        let hive = store.directory().file_name().and_then(|name| name.to_str());
        for id in ops {
            let operation = store.canonical().read_operation(&CanonicalOp(id.clone()))?;
            self.observe(hive, &operation.metadata.attributes);
        }
        let wants: Vec<CommitId> = store.required_commits(ops)?.into_iter().collect();
        let objects = store.object_store();
        let absent = objects.missing(&wants)?;
        let present: Vec<CommitId> = wants.into_iter().filter(|c| !absent.contains(c)).collect();
        for root in objects.roots(&present, haves)? {
            self.roots.insert(root.hex());
        }
        Ok(())
    }
}

impl HiveIndex {
    /// Adds what an operation's `attributes` record of a join to hive `hive`, by id: nothing,
    /// unless the join was to this hive. A copy carries the joins of the hives it was part of
    /// before into the next it joins (docs/internals/design.md, "Join and clone preflight"),
    /// and their URLs would match the other hives' copies to this one too.
    fn observe(&mut self, hive: Option<&str>, attributes: &BTreeMap<String, String>) {
        if attributes.get(JOIN_HIVE).map(String::as_str) != hive {
            return;
        }
        for (name, binding) in JoinRemotes::recorded_bindings(attributes) {
            self.remote_bindings
                .entry(name)
                .or_default()
                .insert(binding);
        }
        self.urls.extend(
            attributes
                .iter()
                .filter(|(key, _)| key.starts_with(JOIN_URL_PREFIX))
                .map(|(_, url)| url.clone()),
        );
    }
}

/// The machines named at the accepted head: those present, and any with workspaces in its
/// view, by their names there.
fn head_machines(store: &HubStore) -> Result<BTreeMap<String, String>, StoreError> {
    let head = CanonicalOp(store.head().1.clone());
    if head == *store.canonical().root_operation_id() {
        return Ok(BTreeMap::new());
    }
    let operation = store.canonical().read_operation(&head)?;
    let view = store.canonical().read_view(&operation.view_id)?;
    Ok(store.presence()?.named_with(
        view.wc_commit_ids
            .keys()
            .filter_map(|key| workspaces::split_key(key.as_str()))
            .map(|(machine, _)| machine),
    ))
}

#[cfg(test)]
mod tests {
    use musubi_jj::remote_url::JOIN_FETCH_PREFIX;

    use super::*;

    /// A join's URLs are this hive's only if the join was to this hive: a copy that was part
    /// of another hive brings that hive's joins along, whose URLs would otherwise match that
    /// hive's copies here too, making their joins ambiguous.
    #[test]
    fn only_joins_to_this_hive_count() {
        let join = |hive: &str, url: &str| -> BTreeMap<String, String> {
            BTreeMap::from([
                (JOIN_HIVE.to_owned(), hive.to_owned()),
                (format!("{JOIN_URL_PREFIX}0"), url.to_owned()),
                (format!("{JOIN_FETCH_PREFIX}origin"), url.to_owned()),
            ])
        };
        let mut index = HiveIndex::default();
        index.observe(Some("y"), &join("x", "https://github.com/bos/x"));
        index.observe(Some("y"), &join("y", "https://github.com/bos/y"));
        assert_eq!(
            index.urls,
            BTreeSet::from(["https://github.com/bos/y".to_owned()])
        );
        assert_eq!(
            index.remote_bindings.keys().collect::<Vec<_>>(),
            ["origin"],
            "{index:?}"
        );
        assert_eq!(index.remote_bindings["origin"].len(), 1, "{index:?}");
    }
}
