//! Compare publication reports and applied cleanup with Lean on native jj histories.

use super::super::intent::automatic_git_bookkeeping;
use super::*;
use crate::oracle::Oracle;
use jj_lib::commit::Commit;
use jj_lib::op_store::OperationId;
use jj_lib::operation::Operation as JjOp;
use jj_lib::view::View as JjView;
use serde_json::Value;
use std::collections::HashMap;
use std::collections::HashSet;

type Ids = BTreeSet<CommitId>;

/// Stable labels link the model's predicted cleanup to its native images.
#[derive(Default)]
struct Labels {
    commits: HashMap<CommitId, usize>,
    local: HashMap<LocalOp, usize>,
    canonical: HashMap<OperationId, usize>,
}

impl Labels {
    fn ids<'a>(&self, ids: impl IntoIterator<Item = &'a CommitId>) -> Vec<usize> {
        ids.into_iter().map(|id| self.commits[id]).collect()
    }
}

fn context(node: &NodeRepo, head: &CanonicalOp) -> Vec<u8> {
    let local = node.local_of(head).unwrap();
    let repo = node.repo_at(&local).unwrap();
    serde_json::to_vec(&(
        node.canonical.read_operation(head).unwrap().view_id.hex(),
        node.publication_state_attributes(&repo, head).unwrap(),
        node.publication_foreign_presence(head).unwrap(),
    ))
    .unwrap()
}

pub(super) struct ModelCleanup {
    content: BTreeSet<FileVersion>,
    intentional: Ids,
    request: Value,
    selected: Vec<usize>,
    parents: Vec<(usize, Vec<usize>)>,
    labels: Labels,
}

impl ModelCleanup {
    pub(super) fn assert_applied(
        self,
        node: &mut NodeRepo,
        images: &HashMap<LocalOp, Vec<LocalOp>>,
        checkpoint: &LocalOp,
    ) {
        let actual = report(node);
        assert_eq!(
            actual.content, self.content,
            "applied native content must match Lean"
        );
        let (_, ops) = node.publication_pending().unwrap();
        assert_eq!(
            node.publication_kept_versions(&ops).unwrap(),
            self.intentional,
            "applied native intent must match Lean"
        );
        let heads = node.canonical_heads().unwrap();
        let current = node.canonical.read_operation_view(&heads[0]).unwrap();
        // Decode physical native images back to distinct source labels; shared boundary
        // parents retain their own labels, rather than all collapsing to root 0.
        let mut labels = self.labels.canonical.clone();
        for (source, targets) in images {
            let label = self.labels.local[source];
            if !self.selected.contains(&label) {
                let [target] = targets.as_slice() else {
                    panic!("survivor has no unique image")
                };
                let id = node.canonical_of(target).unwrap();
                labels.insert(id.0.clone(), label);
            }
        }
        let ((fresh, frontier), expected) = self.parents.split_last().unwrap();
        let fresh = *fresh;
        let installed = node.canonical_of(checkpoint).unwrap();
        assert_eq!(heads, std::slice::from_ref(&installed));
        labels.insert(installed.0.clone(), fresh);
        let parents = |id: &CanonicalOp| {
            node.canonical
                .read_operation(id)
                .unwrap()
                .parents
                .iter()
                .map(|parent| labels[parent])
                .collect::<Vec<_>>()
        };
        let mut operations = vec![];
        for id in &ops {
            let (source, view, required) = record(node, id);
            let (op, view) = (source.store_operation(), view.store_view());
            let frozen = Intent::new(node).intentional(id, op, view).unwrap();
            let required = node.publication_commit_closure(required).unwrap();
            operations.push(json!({
                "id": labels[&id.0], "parents": parents(id), "snapshot": op.metadata.is_snapshot,
                "frozen": self.labels.ids(&frozen), "selections": [],
                "writes": writes_json(op, view, false, &self.labels),
                "required": self.labels.ids(&required),
            }));
        }
        let mut request = self.request;
        request["actual"] = json!({
            "heads": [labels[&heads[0].0]], "view": self.labels.ids(&view_roots(&current)),
            "context": context(node, &heads[0]), "operations": operations,
        });
        assert_eq!(
            request["context"], request["actual"]["context"],
            "native context differs after application"
        );
        assert_eq!(
            Oracle::query(&request)["applies"],
            true,
            "native prepared effects must pass the model gate"
        );
        let mut changed_context = request.clone();
        changed_context["actual"]["context"] = json!([999]);
        assert_eq!(Oracle::query(&changed_context)["applies"], false);
        // Leave every body, charge and intentional version alone but detach the
        // survivors from the checkpoint. Only the installed graph reveals the loss.
        if !expected.is_empty() {
            let mut disconnected = request.clone();
            let rows = disconnected["actual"]["operations"].as_array_mut().unwrap();
            let row = rows.iter_mut().find(|row| row["id"] == fresh).unwrap();
            row["parents"] = json!([]);
            assert_eq!(Oracle::query(&disconnected)["applies"], false);
        }
        // Change only the charge by requiring a new commit with a unique file version.
        // An empty graph would already fail the survivor and checkpoint checks.
        let mut changed_content = request;
        let object = changed_content["sizes"].as_array().unwrap().len();
        changed_content["sizes"]
            .as_array_mut()
            .unwrap()
            .push(json!(1));
        let commits = changed_content["commits"].as_array_mut().unwrap();
        let extra = commits.len();
        commits.push(json!({
            "tree": [{"path": 0, "object": object}], "base": [], "parents": [],
            "ancestors": [extra], "known": [],
        }));
        let rows = changed_content["actual"]["operations"]
            .as_array_mut()
            .unwrap();
        let row = rows.iter_mut().find(|row| row["id"] == fresh).unwrap();
        row["required"].as_array_mut().unwrap().push(json!(extra));
        assert_eq!(Oracle::query(&changed_content)["applies"], false);

        assert_eq!(
            &parents(&installed),
            frontier,
            "checkpoint frontier must match Contract.exp"
        );
    }
}

/// An operation's writes as the model takes them: the commit, whether it is a working-copy tip,
/// and the versions jj recorded it was written from.
fn writes_json(op: &Operation, view: &View, checkpoint: bool, labels: &Labels) -> Vec<Value> {
    op.commit_predecessors
        .iter()
        .flatten()
        .map(|(id, previous)| {
            json!({
                "commit": labels.commits[id],
                "workspaceTip": !checkpoint && view.wc_commit_ids.values().any(|wc| wc == id),
                "previous": labels.ids(previous),
            })
        })
        .collect()
}

/// Read both halves through jj. Production scans the protobuf bytes directly.
fn record(node: &NodeRepo, id: &CanonicalOp) -> (JjOp, JjView, Ids) {
    let op = node.canonical.load_operation(id).unwrap();
    let view = op.view().block_on().unwrap();
    let mut required: BTreeSet<_> = op
        .all_referenced_commit_ids()
        .chain(view.all_referenced_commit_ids())
        .cloned()
        .collect();
    required.remove(node.loader.store().root_commit_id());
    assert_eq!(
        node.required_commits(std::slice::from_ref(id)).unwrap(),
        required
    );
    (op, view, required)
}

struct ObservedOp {
    source: JjOp,
    view: JjView,
    automatic: bool,
    checkpoint: bool,
    frozen: Option<Ids>,
    selections: Ids,
    required: Ids,
}

impl ObservedOp {
    fn read(node: &NodeRepo, id: &CanonicalOp) -> Self {
        let (source, view, required) = record(node, id);
        let op = source.store_operation();
        let checkpoint = op.metadata.attributes.contains_key(CHECKPOINT_ATTRIBUTE);
        let initial = node.joins.is_join(id);
        let automatic = !initial
            && (op.metadata.is_snapshot
                || op.metadata.description == "reconcile divergent operations"
                || automatic_git_bookkeeping(op)
                || (op.metadata.description.starts_with("musubi:") && !checkpoint));
        let frozen = retained_publication_intent(op).unwrap();
        let selections = if initial {
            Intent::new(node).initial_intentional(id).unwrap()
        } else if checkpoint {
            BTreeSet::new()
        } else {
            let view = view.store_view();
            let mut selected = Intent::selections(op, view).unwrap_or_default();
            for (commit, previous) in op.commit_predecessors.iter().flatten() {
                if previous.is_empty() && view.wc_commit_ids.values().any(|wc| wc == commit) {
                    let tip = node.loader.store().get_commit(commit).unwrap();
                    selected.extend(tip.parent_ids().iter().cloned());
                }
            }
            selected
        };
        Self {
            source,
            view,
            automatic,
            checkpoint,
            frozen,
            selections,
            required,
        }
    }
}

struct ObservedCommit {
    commit: Commit,
    tree: BTreeSet<FileVersion>,
    base: BTreeSet<FileVersion>,
    ancestors: BTreeSet<usize>,
    known: Ids,
}

/// The oracle numbers commits after both parents and recorded predecessors. Only
/// parents contribute to ancestry, including visibility at the accepted basis.
fn observe_commits(
    node: &NodeRepo,
    base: &CanonicalOp,
    mut roots: Ids,
    ops: &[ObservedOp],
    labels: &mut Labels,
) -> Vec<ObservedCommit> {
    let mut predecessors: HashMap<_, Vec<CommitId>> = HashMap::new();
    for op in ops {
        roots.extend(
            op.required
                .iter()
                .chain(&op.selections)
                .chain(op.frozen.iter().flatten())
                .cloned(),
        );
        let writes = &op.source.store_operation().commit_predecessors;
        for (commit, previous) in writes.iter().flatten() {
            predecessors
                .entry(commit.clone())
                .or_default()
                .extend(previous.iter().cloned());
        }
    }
    let store = node.loader.store();
    let mut loaded = HashMap::new();
    let ids = jj_lib::dag_walk::topo_order_forward(
        roots,
        Clone::clone,
        |id| {
            let commit = store.get_commit(id).unwrap();
            let mut edges = commit.parent_ids().to_vec();
            edges.extend(predecessors.remove(id).unwrap_or_default());
            loaded.insert(id.clone(), commit);
            edges
        },
        |id| format!("cycle of parents and predecessors at {id}"),
    )
    .unwrap();
    let repo = node.repo_at(&node.local_heads().unwrap()[0]).unwrap();
    let mut commits: Vec<ObservedCommit> = Vec::new();
    for (i, id) in ids.iter().enumerate() {
        let commit = loaded.remove(id).unwrap();
        labels.commits.insert(id.clone(), i);
        let mut ancestors = BTreeSet::from([i]);
        for parent in commit.parent_ids() {
            ancestors.extend(&commits[labels.commits[parent]].ancestors);
        }
        commits.push(ObservedCommit {
            tree: versions(&commit.tree()),
            base: versions(&commit.parent_tree(repo.index()).block_on().unwrap()),
            commit,
            ancestors,
            known: BTreeSet::new(),
        });
    }
    // Reconstruct visible versions from the basis's heads and commit change ids.
    // This checks jj's indexed lookup even when an older version is hidden.
    // These fixtures have a local image. Without one, the index deliberately
    // answers conservatively from the nearest ancestors with local images.
    assert!(node.local_of(base).is_some());
    let basis = node.canonical.read_operation_view(base).unwrap();
    let mut visible = HashMap::<_, BTreeSet<_>>::new();
    for head in &basis.head_ids {
        for &i in &commits[labels.commits[head]].ancestors {
            let commit = &commits[i].commit;
            visible
                .entry(commit.change_id().clone())
                .or_default()
                .insert(commit.id().clone());
        }
    }
    let indexed = accounting::Known::at(node, base).unwrap();
    for row in &mut commits {
        if let Some(versions) = visible.get(row.commit.change_id()) {
            row.known = versions.clone();
            row.known.remove(row.commit.id());
        }
        assert_eq!(indexed.versions(&row.commit).unwrap(), row.known);
    }
    commits
}

/// Count bytes actually read, independently of the Git header fast path.
fn size(node: &NodeRepo, file: &FileVersion) -> u64 {
    let store = node.loader.store();
    match &file.id {
        ContentId::File(id) => {
            let mut reader = store.read_file(&file.path, id).block_on().unwrap();
            futures::io::copy(&mut reader, &mut futures::io::sink())
                .block_on()
                .unwrap()
        }
        ContentId::Symlink(id) => {
            store.read_symlink(&file.path, id).block_on().unwrap().len() as u64
        }
        ContentId::Submodule(_) => 0,
    }
}

struct History {
    base: CanonicalOp,
    ops: Vec<CanonicalOp>,
    operations: Vec<ObservedOp>,
    known: Ids,
    view: Ids,
    commits: Vec<ObservedCommit>,
    objects: Vec<ContentId>,
    sizes: Vec<u64>,
    paths: Vec<RepoPathBuf>,
    context: Vec<u8>,
    heads: Vec<usize>,
    selected: Vec<usize>,
    labels: Labels,
    intent_known: bool,
    accounting: Ids,
}

impl History {
    fn observe(node: &mut NodeRepo, selected: &[String]) -> Self {
        let heads = node.canonical_heads().unwrap();
        let base = node
            .stored_base()
            .unwrap_or_else(|| node.canonical.root_operation_id().clone());
        let known_ops = node
            .canonical
            .ancestors_until(std::slice::from_ref(&base), |_| false)
            .unwrap();
        let known_set: HashSet<_> = known_ops.iter().collect();
        let all_ops = node.canonical.ancestors_until(&heads, |_| false).unwrap();
        let mut labels = Labels::default();
        let mut selected_ids = vec![];
        let mut ops = vec![];
        let root = node.canonical.root_operation_id();
        for (index, id) in std::iter::once(root).chain(&all_ops).enumerate() {
            labels.canonical.insert(id.0.clone(), index);
            let pending = id != root && !known_set.contains(id);
            if let Some(local) = node.local_of(id) {
                let hex = local.0.hex();
                if pending && selected.iter().any(|prefix| hex.starts_with(prefix)) {
                    selected_ids.push(index);
                }
                labels.local.insert(local, index);
            }
            if pending {
                ops.push(id.clone());
            }
        }
        let known = known_ops
            .iter()
            .flat_map(|id| record(node, id).2)
            .collect::<Ids>();
        let current = JjView::new(node.canonical.read_operation_view(&heads[0]).unwrap(), true);
        let view: BTreeSet<_> = current.all_referenced_commit_ids().cloned().collect();
        assert_eq!(view_roots(current.store_view()), view);
        let mut accounting = BTreeSet::new();
        let mut intent_known = true;
        let mut operations = vec![];
        let intent = Intent::new(node);
        for id in &ops {
            let op = ObservedOp::read(node, id);
            let (roots, uncertain) = intent
                .facts(id, op.source.store_operation(), op.view.store_view())
                .unwrap();
            accounting.extend(roots);
            intent_known &= uncertain.is_empty();
            operations.push(op);
        }
        let commits = observe_commits(node, &base, &known | &view, &operations, &mut labels);
        let mut objects = BTreeMap::new();
        let mut paths = BTreeSet::new();
        for file in commits
            .iter()
            .flat_map(|row| row.tree.iter().chain(&row.base))
        {
            paths.insert(file.path.clone());
            objects
                .entry(file.id.clone())
                .or_insert_with(|| size(node, file));
        }
        let (objects, sizes) = objects.into_iter().unzip();
        Self {
            context: context(node, &heads[0]),
            heads: heads.iter().map(|id| labels.canonical[&id.0]).collect(),
            objects,
            sizes,
            paths: paths.into_iter().collect(),
            base,
            ops,
            operations,
            known,
            view,
            commits,
            selected: selected_ids,
            labels,
            intent_known,
            accounting,
        }
    }

    fn request(&self, actual: &PublicationReport) -> Value {
        let labels = &self.labels;
        let file_json = |file: &FileVersion| {
            json!({
                "path": self.paths.binary_search(&file.path).unwrap(),
                "object": self.objects.binary_search(&file.id).unwrap(),
            })
        };
        let commits: Vec<_> = self
            .commits
            .iter()
            .map(|row| {
                json!({
                    "tree": row.tree.iter().map(file_json).collect::<Vec<_>>(),
                    "base": row.base.iter().map(file_json).collect::<Vec<_>>(),
                    "parents": labels.ids(row.commit.parent_ids()),
                    "ancestors": row.ancestors,
                    "known": labels.ids(&row.known),
                })
            })
            .collect();
        let op_index = |id: &OperationId| labels.canonical[id];
        let operations: Vec<_> = self
            .operations
            .iter()
            .map(|row| {
                let op = row.source.store_operation();
                json!({
                    "id": op_index(row.source.id()),
                    "parents": op.parents.iter().map(op_index).collect::<Vec<_>>(),
                    "frozen": row.frozen.as_ref().map(|roots| labels.ids(roots)),
                    "snapshot": row.automatic,
                    "writes": writes_json(op, row.view.store_view(), row.checkpoint, labels),
                    "selections": labels.ids(&row.selections),
                    "required": labels.ids(&row.required),
                })
            })
            .collect();
        json!({
            "op": "publication", "commits": commits, "operations": operations,
            "sizes": self.sizes, "known": labels.ids(&self.known),
            "view": labels.ids(&self.view), "selected": self.selected,
            "maxFiles": actual.limits.files, "maxBytes": actual.limits.bytes,
            "heads": self.heads, "expectedHeads": self.heads, "context": self.context,
            "planIdentity": actual.token.as_bytes(), "approval": null, "actual": null,
            "intentKnown": self.intent_known,
        })
    }

    fn decode_files(&self, value: &Value) -> BTreeSet<FileVersion> {
        value
            .as_array()
            .unwrap()
            .iter()
            .map(|f| FileVersion {
                path: self.paths[f["path"].as_u64().unwrap() as usize].clone(),
                id: self.objects[f["object"].as_u64().unwrap() as usize].clone(),
            })
            .collect()
    }

    fn decode_commits(&self, value: &Value) -> Ids {
        value
            .as_array()
            .unwrap()
            .iter()
            .map(|id| {
                self.commits[id.as_u64().unwrap() as usize]
                    .commit
                    .id()
                    .clone()
            })
            .collect()
    }
}

pub(super) fn compare_model(node: &mut NodeRepo, selected: &[String]) -> ModelCleanup {
    let history = History::observe(node, selected);
    let actual = report(node);
    let request = history.request(&actual);
    let mut reply = Oracle::query(&request);
    assert_eq!(reply["fileCount"], actual.files.len());
    assert_eq!(reply["bytes"], actual.bytes);
    assert_eq!(reply["fits"], !actual.held());
    assert_eq!(reply["maySend"], !actual.held());
    assert_eq!(reply["applies"], history.intent_known);
    assert_eq!(history.decode_files(&reply["files"]), actual.content);
    assert_eq!(
        history.decode_commits(&reply["pending"]),
        accounting::pending(node, &history.ops, &history.base).unwrap(),
        "jj's index must find the pending commits the model does"
    );
    let intentional = history.decode_commits(&reply["intentional"]);
    assert_eq!(intentional, history.accounting);
    if !history.intent_known {
        assert!(node.publication_kept_versions(&history.ops).is_err());
    }
    let mut approved = request.clone();
    approved["approval"] =
        json!({"identity":actual.token.as_bytes(), "extra":reply["files"], "bytes":reply["bytes"]});
    assert_eq!(Oracle::query(&approved)["maySend"], true);
    approved["approval"]["identity"] = json!([999]);
    assert_eq!(Oracle::query(&approved)["maySend"], !actual.held());
    let mut stale = request.clone();
    stale["expectedHeads"] = json!([history.labels.canonical.len()]);
    assert_eq!(Oracle::query(&stale)["applies"], false);
    let content = history.decode_files(&reply["afterFiles"]);
    if !selected.is_empty() {
        let after = node
            .preview_publication_cleanup(selected, &mut PublicationCache::default())
            .unwrap()
            .after;
        assert_eq!(reply["afterFileCount"], after.files.len());
        assert_eq!(reply["afterBytes"], after.bytes);
        assert_eq!(reply["afterFits"], !after.held());
        assert_eq!(content, after.content);
    }
    ModelCleanup {
        content,
        intentional,
        request,
        selected: history.selected,
        parents: serde_json::from_value(reply["parents"].take()).unwrap(),
        labels: history.labels,
    }
}
