//! A convergence checkpoint: settle the actors, check the shared history against independent
//! evidence, then exercise workspace visibility. The last phase deliberately makes more work;
//! the ledger is reset only after it has been checked too.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt::Write as _;

use futures::executor::block_on;
use musubi_jj::node::NodeRepo;
use musubi_jj::op_id::CanonicalOp;
use musubi_jj::op_id::LocalOp;
use musubi_sync::OpId;

use crate::identity::HistoryKey;
use crate::reference::RebaseTwice;
use crate::reference::Reference;
use crate::view::View;
use crate::world::World;
use crate::world::join_fingerprint;

/// What the next walk needs from a successful, read-only history check.
struct Checkpoint {
    extras: Vec<BTreeSet<String>>,
    notes: Vec<String>,
}

impl World {
    /// Finishes a generated prefix and checks it before starting the ledger afresh.
    ///
    /// Preparation may run native commands and syncs. The history checks use the evidence
    /// captured by those actors; the final workspace exercise then checks new writes from
    /// every workspace. Keep this order: resetting the ledger earlier would lose evidence.
    pub fn check_and_exercise_workspaces(&mut self) {
        self.record("converge".to_owned());
        self.settle();
        let checkpoint = self.check_converged_history();
        self.logical_extras = checkpoint.extras;
        self.trace.extend(checkpoint.notes);
        self.exercise_workspace_visibility();
        let view = self.view_at_head(0);
        self.ledger.reset(&view);
    }

    /// Whether `made_in`, the workspace of an operation as `jj op log` shows it (`default@`,
    /// `beta/default@` for another machine's, or nothing for one musubi made), is machine `m`'s
    /// own first workspace. Another machine's operations are another workspace's even when the
    /// names match.
    fn made_in_own_workspace(&self, m: usize, made_in: &str) -> bool {
        let made_in = made_in.trim_end_matches('@').trim_matches('"');
        made_in.is_empty() || made_in == self.workspaces[m][0].name
    }

    /// After a `jj undo` that went through, the operation it undid was this workspace's own.
    /// jj undoes the latest operation when it runs, which can be one it wrote itself first
    /// (importing git HEAD, say), so this looks at the operation it actually undid.
    pub(crate) fn check_undid_own_operation(&self, m: usize) {
        if let Some(undone) = self.undone_workspace(m)
            && !self.made_in_own_workspace(m, &undone)
        {
            self.fail(&format!("`jj undo` undid an operation made in {undone}"));
        }
    }

    /// After `jj undo` refused the latest operation, made in `latest`: jj refuses only another
    /// workspace's.
    pub(crate) fn check_refused_foreign_operation(&self, m: usize, latest: &str) {
        if self.made_in_own_workspace(m, latest) {
            self.fail("`jj undo` refused this workspace's own operation");
        }
    }

    /// Brings edits, stale workspaces and syncs to rest, recording the operations they make.
    /// This is actor work, so it must finish before the checkpoint's history is inspected.
    fn settle(&mut self) {
        self.sync_everything();
        // A machine with edits it hasn't snapshotted snapshots them with its next `jj`
        // command, rewriting its working copy, possibly at an older operation and so
        // concurrently with another machine's rewrite of it. Have it look, as rules do, so
        // the ledger records who rewrote it, then sync that.
        if self.snapshot_pending() {
            self.sync_everything();
        }
        // Native stale-workspace returns can happen on any copy, regardless of which
        // copy declared an abandon. Observe them before the fixture's quiet-status check.
        if !self.abandoned.is_empty() {
            for m in 0..self.nodes() {
                for ws in 0..self.workspaces[m].len() {
                    self.jj_in(m, ws, &["status"]);
                }
            }
            self.sync_everything();
        }
        // Visible commits with change ids and descriptions, local bookmarks (conflicted
        // ones identically), git branches, and a quiet `jj status`.
        let converged = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            self.fx.assert_converged();
        }));
        if let Err(panic) = converged {
            eprintln!("not converged; trace:\n{}", self.trace.join("\n"));
            std::panic::resume_unwind(panic);
        }
        // `assert_converged` synced too; any commit new to the ledger came from a merge.
        for m in 0..self.nodes() {
            self.record_merges(m);
        }
        for m in 0..self.nodes() {
            self.check_imports(m);
        }
    }

    /// Checks agreement, retention and translation, then judges the same history against jj.
    fn check_converged_history(&self) -> Checkpoint {
        let views: Vec<View> = (0..self.nodes()).map(|m| self.view_at_head(m)).collect();
        self.check_heads();
        self.check_translation();
        self.check_operations();
        self.check_tags();
        let mut reference = Reference::build(self);
        let extras = self.check_workspaces(&views);
        self.check_history(&mut reference);
        let beyond = reference.beyond_jj();
        let notes = self.check_divergence(&views[0], &mut reference, &beyond);
        self.check_conflicts(&reference, &beyond, &notes);
        Checkpoint { extras, notes }
    }

    /// Require the full history checks before any unbroken sync can repair the result.
    pub(crate) fn check_before_clean_sync(&mut self) {
        self.check_converged_history();
        self.fx.assert_converged();
    }

    /// Syncs every node, repeatedly, until a whole round changes nothing, as
    /// `Hive::sync_all` does, recording each node's merges.
    fn sync_everything(&mut self) {
        for _ in 0..20 {
            let mut steps = 0;
            for m in 0..self.nodes() {
                steps += self.sync_counted(m);
            }
            if steps == 0 {
                return;
            }
        }
        self.fail("the hive did not converge");
    }

    /// Every workspace of every machine, each after those whose working copies it is built
    /// on.
    fn workspaces_ancestors_first(&self) -> Vec<(usize, usize)> {
        let view = self.view_at_head(0);
        let mut pending: Vec<((usize, usize), String)> = vec![];
        for m in 0..self.nodes() {
            let wcs = self.working_copies(m);
            for (ws, workspace) in self.workspaces[m].iter().enumerate() {
                pending.push(((m, ws), wcs[&workspace.name].clone()));
            }
        }
        let mut order = vec![];
        while !pending.is_empty() {
            let ready = (0..pending.len())
                .find(|&i| {
                    let mut ancestors = view.ancestors(&pending[i].1);
                    ancestors.remove(&pending[i].1);
                    !pending.iter().any(|(_, wc)| ancestors.contains(wc))
                })
                .unwrap_or(0);
            order.push(pending.remove(ready).0);
        }
        order
    }

    /// Every node's canonical head is the hub's.
    fn check_heads(&self) {
        let hub = CanonicalOp(self.fx.hive.hub_head());
        for m in 0..self.nodes() {
            // The sync must already have translated the head. Calling canonical_heads
            // here could repair the translation or even reparent a late operation.
            let repo = self.fx.hive.members[m].adapter.repo();
            let heads = repo
                .local_heads()
                .unwrap_or_else(|err| self.fail(&format!("{}'s heads: {err}", self.machine(m))));
            if !matches!(heads.as_slice(), [head] if repo.canonical_of(head).as_ref() == Some(&hub))
            {
                self.fail(&format!(
                    "{}'s canonical heads are not the hub's head",
                    self.machine(m)
                ));
            }
        }
    }

    /// What the protocol's model assumes of translation (protocol.md, "Translation layer"), on
    /// every machine: distinct local operations reachable from its op heads have distinct
    /// canonical forms, and each one's parents canonicalize to its canonical form's parents,
    /// leaving out those from before the join, which have none, as a join point's do; and every
    /// operation of the hive's history has a realization here that canonicalizes back to it, so
    /// realizing made no canonical operation of its own. Runs after `check_heads`, so every op
    /// head here is canonicalized already.
    ///
    /// A translation remembered wrongly would pass all that, so the check translates again from
    /// nothing, as a machine that lost its translation cache does, in a copy of the repository,
    /// and requires the same answers.
    pub(crate) fn check_translation(&self) {
        let hub = self.fx.hive.hub_head();
        for m in 0..self.nodes() {
            let node = self.fx.hive.members[m].adapter.repo();
            let repo = self.fx.repo(m);
            let dir = musubi_testutil::tempdir();
            let copy = dir.path().join("copy");
            musubi_testutil::copy_tree(repo.path(), &copy);
            self.remove_if_present(copy.join(".jj/repo/musubi/translation"));
            let failure = NodeRepo::open(&copy.join(".jj/repo"), &self.observer_settings(m))
                .map_err(|err| format!("reopening a copy: {err}"))
                .and_then(|mut fresh| {
                    translation_failure(node, &mut fresh, &hub, &self.evidence.join_points[m])
                })
                .err();
            if let Some(failure) = failure {
                self.fail(&format!("{}'s translation: {failure}", self.machine(m)));
            }
        }
    }

    /// Every replicated operation made since setup is in every machine's op log, but for
    /// those native `jj op abandon` removed completely, which are in none above the joins.
    pub(crate) fn check_operations(&self) {
        if !self.abandoned.is_empty() {
            for m in 0..self.nodes() {
                let history = self.operation_history(m, true);
                if let Some(dropped) = self.abandoned.iter().find(|op| history.may_contain(op)) {
                    self.fail(&format!(
                        "{} has the operation {:?}, which {} abandoned: {}",
                        self.machine(m),
                        dropped.key,
                        self.machine(dropped.by),
                        history.explain(dropped)
                    ));
                }
            }
        }
        // A copy's join is, on the copy itself, the last operation it made before it joined,
        // under its own key there (the join point, `translation_failure`): it shows as itself
        // only on the others.
        let joins = |key: &HistoryKey| key.is_join();
        let new_ops = |m: usize| -> BTreeSet<HistoryKey> {
            self.op_keys(m)
                .difference(&self.evidence.baseline_keys[m])
                .filter(|key| !joins(key))
                .cloned()
                .collect()
        };
        let first = new_ops(0);
        for m in 1..self.nodes() {
            let mine = new_ops(m);
            if mine != first {
                self.fail(&format!(
                    "operations differ: only on {}: {:?}; only on {}: {:?}",
                    self.machine(0),
                    first.difference(&mine).collect::<Vec<_>>(),
                    self.machine(m),
                    mine.difference(&first).collect::<Vec<_>>(),
                ));
            }
        }
    }

    /// Tags agree everywhere, conflicted ones identically. (Each machine's `@git` tags are
    /// its own, like its git branches.)
    fn check_tags(&self) {
        let template = r#"if(!remote, name ++ ":" ++ if(conflict, "conflict:", "") ++ added_targets.map(|c| c.commit_id()).join(",") ++ "\n")"#;
        let tags = |m: usize| self.inspect_jj(m, &["tag", "list", "-T", template]);
        let first = tags(0);
        for m in 1..self.nodes() {
            let mine = tags(m);
            if mine != first {
                self.fail(&format!(
                    "tags differ between {} and {}:\n{first}\n---\n{mine}",
                    self.machine(0),
                    self.machine(m)
                ));
            }
        }
    }

    /// Each machine has its own workspaces, and none of another machine's, and their working
    /// copies are visible, but for a machine the hive has forgotten, whose working copy can
    /// stay on the hidden commit its forget abandoned until its next work. (It shows the other
    /// machines' too, as `machine/workspace`: `exercise_workspace_visibility`.)
    fn check_workspaces(&self, views: &[View]) -> Vec<BTreeSet<String>> {
        let mut observed = Vec::new();
        // No rule names a workspace with a `/` (`WORKSPACES`, and the machines' own names), so
        // a copy given one took another machine's workspace, as it shows it (`beta/default`),
        // for its own.
        if let Some(key) = self.fx.hub_workspaces().into_iter().find(|key| {
            key.split_once('/')
                .is_some_and(|(_, name)| name.contains('/'))
        }) {
            self.fail(&format!(
                "the hive gives a copy another machine's workspace as its own: {key}"
            ));
        }
        let shown = self.fx.shown_machines();
        for (m, view) in views.iter().enumerate() {
            let listed: BTreeSet<String> = self
                .inspect_jj(m, &["workspace", "list", "-T", "name ++ \"\\n\""])
                .lines()
                .filter(|name| !name.contains('/'))
                .map(str::to_owned)
                .collect();
            let physical: BTreeSet<String> = self.workspaces[m]
                .iter()
                .map(|ws| ws.name.clone())
                .collect();
            // A machine may list a workspace it has no directory for, but only under a name
            // it created.
            let owner = self.fx.machine_key(m);
            let extras: BTreeSet<String> = listed.difference(&physical).cloned().collect();
            let unborn: Vec<&String> = extras
                .iter()
                .filter(|name| {
                    !self
                        .evidence
                        .workspace_births
                        .contains(&format!("{owner}/{name}"))
                })
                .collect();
            let missing: Vec<&String> = physical.difference(&listed).collect();
            if !missing.is_empty() || !unborn.is_empty() {
                self.fail(&format!(
                    "{} lists workspaces {listed:?}: without {missing:?}, which it has \
                     directories for, and with {unborn:?}, which it never created",
                    self.machine(m)
                ));
            }
            observed.push(extras);
            if !shown.contains(&self.fx.machine_key(m)) {
                continue;
            }
            let visible: BTreeSet<String> = view.commits.iter().map(|c| c.id.clone()).collect();
            for name in listed {
                let wc = self.working_copy(m, &name);
                if !visible.contains(&wc) {
                    self.fail(&format!(
                        "{}'s workspace {name} is at {wc}, which is not visible",
                        self.machine(m)
                    ));
                }
            }
        }
        observed
    }

    /// A change diverges only as jj diverges it given the same operations in one repository
    /// (`Reference::beyond_jj`), and never by the same rebase done twice, which the
    /// hub's sequencing exists to prevent: the ledger finds two alike commits of a change
    /// that no two commands explain, and the reference confirms that two merges rewrote one
    /// commit alike, not each for users' commands of its own, where jj's own merge of
    /// neither's parents does (`Reference::same_rebase_twice`). jj's own repeat, after
    /// `jj op abandon`, goes in the trace instead.
    fn check_divergence(
        &self,
        view: &View,
        reference: &mut Reference,
        beyond: &[String],
    ) -> Vec<String> {
        let mut notes = Vec::new();
        let alike = self.ledger.alike_commits(view, |a, b| {
            let diff = self.inspect_jj(0, &["diff", "--summary", "--from", a, "--to", b]);
            // A commit and its own rewrite can match too, when the rewrite changed nothing
            // (squashing an empty commit into it): the original stays visible under a
            // descendant jj leaves in place, as it leaves the children of a divergently
            // rewritten commit. That is no copy.
            let rewritten_from = |new: &str, old: &str| {
                self.inspect_jj(
                    0,
                    &[
                        "evolog",
                        "--no-graph",
                        "-r",
                        new,
                        "-T",
                        "commit.commit_id() ++ \"\\n\"",
                    ],
                )
                .lines()
                .any(|id| id == old)
            };
            diff.is_empty() && !rewritten_from(a, b) && !rewritten_from(b, a)
        });
        let mut spurious: Vec<String> = beyond
            .iter()
            .filter_map(|made| made.strip_suffix(" diverges"))
            .map(|change| format!("{change} (more than jj makes)"))
            .collect();
        for change in &alike {
            match reference.same_rebase_twice(change) {
                RebaseTwice::No => {}
                RebaseTwice::ByJj => notes.push(format!(
                    "{change}: two alike commits, the same rebase done twice by jj's own merge \
                     too, as after `jj op abandon` (docs/internals/races.md, \"Known jj \
                     limitations\"): not musubi's"
                )),
                RebaseTwice::ByMerges => {
                    spurious.push(format!("{change} (the same rebase twice)"));
                }
            }
        }
        if !spurious.is_empty() {
            let details: Vec<String> = spurious
                .iter()
                .map(|c| {
                    let change = c.split(' ').next().unwrap_or(c);
                    format!(
                        "{c} (rewritten by {:?}: {:?})",
                        self.ledger.rewriters(change),
                        self.ledger.history(change)
                    )
                })
                .collect();
            let changes = view.changes();
            let mut history = String::new();
            for change in &spurious {
                let change = change.split(' ').next().unwrap_or(change);
                for commit in &changes[change] {
                    history.push_str(&self.inspect_jj(0, &["evolog", "-r", commit]));
                    for m in 0..self.nodes() {
                        history.push_str(&self.visibility_history(m, commit));
                    }
                    history.push('\n');
                }
            }
            self.fail(&format!(
                "{}\nspurious divergence: {}\n{history}\n{}\n{}",
                notes.join("\n"),
                details.join(", "),
                reference.deviation_report(),
                self.inspect_jj(0, &["op", "log", "-n", "40", "--no-graph"])
            ));
        }
        notes
    }

    /// The operations of machine `m`, oldest first, at which `commit` became visible or
    /// hidden: for explaining a failure.
    fn visibility_history(&self, m: usize, commit: &str) -> String {
        let ops = self.inspect_jj(
            m,
            &[
                "op",
                "log",
                "--no-graph",
                "-n",
                "120",
                "-T",
                r#"id ++ " " ++ user ++ " " ++ description.first_line() ++ "\n""#,
            ],
        );
        let revset = format!("{commit} & ::visible_heads()");
        let mut out = format!("visibility of {commit} on {}:\n", self.machine(m));
        let mut visible = None;
        for line in ops.lines().rev() {
            let id = line.split(' ').next().unwrap_or_default();
            let repo = self.fx.repo(m);
            let output = repo.checker_jj(
                repo.path(),
                &[
                    "--at-op",
                    id,
                    "log",
                    "--no-graph",
                    "-r",
                    &revset,
                    "-T",
                    "commit_id",
                ],
            );
            let now = output.status.success() && !output.stdout.is_empty();
            if visible != Some(now) {
                writeln!(
                    out,
                    "  {} at {}",
                    if now { "visible" } else { "hidden" },
                    &line[..line.len().min(160)]
                )
                .unwrap();
                visible = Some(now);
            }
        }
        out
    }

    /// A bookmark or tag is conflicted only as jj conflicts it given the same operations in
    /// one repository (`Reference::beyond_jj`).
    fn check_conflicts(&self, reference: &Reference, beyond: &[String], notes: &[String]) {
        let spurious: Vec<&str> = beyond
            .iter()
            .filter_map(|made| made.strip_suffix(" conflicts"))
            .collect();
        if !spurious.is_empty() {
            self.fail(&format!(
                "{}\nspurious conflicts: {}\n{}",
                notes.join("\n"),
                spurious.join(", "),
                reference.deviation_report()
            ));
        }
    }

    /// The hive's history is one repository's: every machine realized each operation as
    /// the hive has it; its own operations are as the hive has them but for what musubi
    /// keeps visible for other machines, which makes nothing diverge or conflict; no
    /// operation but a merge made anything diverge or conflict that what it did doesn't
    /// explain; and no merge made more of either than jj's merge of the same parents. With
    /// these, divergence and conflicts at the head can be judged against the reference.
    fn check_history(&self, reference: &mut Reference) {
        let realizations = reference.check_realizations(self);
        if !realizations.is_empty() {
            self.fail(&format!(
                "realizations differ from the hive's operations: {}",
                realizations.join(", ")
            ));
        }
        if !reference.unexplained.is_empty() {
            self.fail(&format!(
                "operations made changes diverge or names conflict, unlike jj: {}\n{}",
                reference.unexplained.join("\n"),
                reference.deviation_report()
            ));
        }
    }

    /// After every workspace of every machine makes an operation and the hive syncs, every
    /// machine shows each other machine's workspaces, as `machine/workspace`, at their
    /// working-copy commits, and its `.git` has no refs for them.
    ///
    /// The workspaces take turns, each syncing the whole hive, ancestors first:
    /// snapshotting a working copy rebases every working copy built on it, so taking turns
    /// this way, each workspace's last operation comes after every rewrite of its working
    /// copy.
    fn exercise_workspace_visibility(&mut self) {
        for (m, ws) in self.workspaces_ancestors_first() {
            // Update a stale working copy first, so the edit is not snapshotted at an older
            // operation.
            self.jj_in(m, ws, &["status"]);
            let n = self.next();
            self.write(m, ws, &format!("wc-{}", self.machine(m)), &format!("{n}\n"));
            self.jj_in(m, ws, &["status"]);
            self.sync_everything();
        }
        let expected: Vec<BTreeMap<String, String>> =
            (0..self.nodes()).map(|m| self.working_copies(m)).collect();
        for o in 0..self.nodes() {
            // Every other machine's workspace, including any on a hidden commit.
            let template = r#"name ++ "\t" ++ target.commit_id() ++ "\n""#;
            let listed = self.raw_jj(o, &["workspace", "list", "-T", template]);
            let mut shown: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
            for line in listed.lines() {
                if let Some((name, commit)) = line.split_once('\t')
                    && let Some((machine, ws)) = name.split_once('/')
                {
                    shown
                        .entry(machine.to_owned())
                        .or_default()
                        .insert(ws.to_owned(), commit.to_owned());
                }
            }
            let mut got: Vec<&BTreeMap<String, String>> = shown.values().collect();
            let mut want: Vec<&BTreeMap<String, String>> = (0..self.nodes())
                .filter(|&m| m != o)
                .map(|m| &expected[m])
                .collect();
            got.sort();
            want.sort();
            if got != want {
                self.fail(&format!(
                    "{} shows the other machines' workspaces as {shown:?}, not at their working copies {want:?}\n{}",
                    self.machine(o),
                    self.raw_jj(o, &["op", "log", "-n", "12"]),
                ));
            }
            let refs =
                self.fx
                    .repo(o)
                    .git(&["for-each-ref", "--format=%(refname)", "refs/remotes"]);
            if let Some(stray) = refs
                .lines()
                .find(|r| !r.starts_with("refs/remotes/origin/"))
            {
                self.fail(&format!("{}'s git has {stray}", self.machine(o)));
            }
        }
    }
}

/// What [`World::check_translation`] finds wrong with `node`'s translation, where `fresh`
/// is the same repository with no translation cache and `hub` the hive's head.
fn translation_failure(
    node: &NodeRepo,
    fresh: &mut NodeRepo,
    hub: &OpId,
    join: &OpId,
) -> Result<(), String> {
    let err = |err: &dyn std::fmt::Display| err.to_string();
    let hub = CanonicalOp(hub.clone());
    let before: BTreeSet<CanonicalOp> = fresh
        .canonical_store()
        .operation_ids()
        .map_err(|e| err(&e))?
        .into_iter()
        .collect();
    let heads = fresh
        .canonical_heads()
        .map_err(|e| format!("translating afresh: {e} ({e:?})"))?;
    if heads != [hub.clone()] {
        return Err(format!("translated afresh, its op heads are {heads:?}"));
    }
    // The local operations reachable from the op heads, down to the join points.
    let op_store = fresh.loader().op_store().clone();
    let settled = fresh.local_heads().map_err(|e| err(&e))?;
    let mut stack = settled.clone();
    let mut seen: BTreeSet<LocalOp> = BTreeSet::new();
    let mut canonical_forms: BTreeMap<CanonicalOp, LocalOp> = BTreeMap::new();
    while let Some(local) = stack.pop() {
        if !seen.insert(local.clone()) || local.0 == *op_store.root_operation_id() {
            continue;
        }
        let Some(canonical) = fresh.canonical_of(&local) else {
            return Err(format!(
                "{} is reachable but has no canonical form",
                local.0
            ));
        };
        if let Some(known) = node.canonical_of(&local)
            && known != canonical
        {
            return Err(format!(
                "{} is remembered as {}, but translates to {}",
                local.0, known.0, canonical.0
            ));
        }
        if let Some(other) = canonical_forms.insert(canonical.clone(), local.clone()) {
            return Err(format!(
                "{} and {} both have the canonical form {}",
                other.0, local.0, canonical.0
            ));
        }
        let op = block_on(op_store.read_operation(&local.0)).map_err(|e| err(&e))?;
        let expected = fresh
            .canonical_store()
            .parents(&canonical)
            .map_err(|e| err(&e))?;
        // Only the independently observed join point can hide its parents. Its fingerprint
        // survives a native abandon. Trusting the translated root edge alone would also
        // excuse a translator that dropped a shared parent.
        if expected == [fresh.canonical_store().root_operation_id().clone()]
            && join_fingerprint(&op) == *join
        {
            continue;
        }
        // Source aliases establish identity without filling the disposable cache below
        // them. Reconstruct those mappings too, without permitting a head move here.
        let mut hive_parents = vec![];
        for parent in LocalOp::parents_of(&op) {
            match fresh.canonicalize(&parent) {
                Ok(id) => {
                    hive_parents.push(id);
                    stack.push(parent);
                }
                Err(musubi_jj::node::NodeError::BeforeJoin(_)) => {}
                Err(e) => return Err(err(&e)),
            }
            if fresh.local_heads().map_err(|e| err(&e))? != settled {
                return Err("translating a parent changed the op heads".to_owned());
            }
        }
        if hive_parents != expected {
            return Err(format!(
                "{}'s parents translate to {hive_parents:?}, but {}'s are {expected:?}",
                local.0, canonical.0
            ));
        }
    }
    let history = fresh
        .canonical_store()
        .ancestors_until(std::slice::from_ref(&hub), |_| false)
        .map_err(|e| err(&e))?;
    for canonical in &history {
        if !canonical_forms.contains_key(canonical) {
            return Err(format!(
                "{} of the hive's history has no realization here",
                canonical.0
            ));
        }
    }
    let after: BTreeSet<CanonicalOp> = fresh
        .canonical_store()
        .operation_ids()
        .map_err(|e| err(&e))?
        .into_iter()
        .collect();
    if let Some(new) = after.difference(&before).next() {
        return Err(format!(
            "translating afresh made the canonical operation {}",
            new.0
        ));
    }
    Ok(())
}

#[test]
fn history_checks_preserve_actor_bytes_clock_and_randomness() {
    use crate::world::{Naming, Setup};

    let run = |observe| {
        let mut world = World::new(Setup {
            nodes: 2,
            naming: Naming::Own,
            prejoin: true,
            secondary: false,
        });
        world.jj(0, &["describe", "-m", "translation replay source"]);
        world.sync_everything();
        world.check_heads();
        for m in 0..world.nodes() {
            let node = world.fx.node(m);
            let actor = node.loader().settings();
            let mut config = actor.config().clone();
            config.add_layer(jj_lib::config::ConfigLayer::parse(
                jj_lib::config::ConfigSource::CommandArg,
                "search-replay.value = 'retain the complete actor config'\nsearch-replay.path = '~/replay-home'\n",
            ).unwrap());
            node.set_settings(actor.with_new_config(config).unwrap());
        }
        let before = world.observer_state();
        if observe {
            for m in 0..world.nodes() {
                let actor = world.fx.hive.members[m].adapter.repo().loader().settings();
                let replay = world.observer_settings(m);
                assert_eq!(
                    replay.get_string("search-replay.value").unwrap(),
                    "retain the complete actor config"
                );
                assert_eq!(
                    replay.get_path("search-replay.path").unwrap(),
                    world.fx.env.root().join("home/replay-home")
                );
                assert_eq!(replay.operation_timestamp(), actor.operation_timestamp());
                assert_eq!(replay.commit_timestamp(), actor.commit_timestamp());
                assert_eq!(replay.operation_hostname(), actor.operation_hostname());
                assert!(!std::sync::Arc::ptr_eq(&replay.get_rng(), &actor.get_rng()));
            }
            world.check_converged_history();
            world.visibility_history(0, crate::view::ROOT);
        }
        world.assert_observer_state(&before);
        (world.fingerprint(), world.next_actor_randomness())
    };
    assert_eq!(run(false), run(true));
}

/// A machine may list a workspace it has no directory for only under a name it created.
#[test]
fn a_listed_workspace_without_a_directory_needs_a_name_its_copy_created() {
    use crate::world::{Naming, Setup};

    let mut world = World::new(Setup {
        nodes: 2,
        naming: Naming::Own,
        prejoin: false,
        secondary: false,
    });
    // Made outside the world's own actions, so neither a directory it knows of nor a birth.
    let path = world.fx.env.root().join("stray");
    world.raw_jj(
        0,
        &[
            "workspace",
            "add",
            "--name",
            "stray",
            path.to_str().unwrap(),
        ],
    );
    let views: Vec<View> = (0..world.nodes()).map(|m| world.view_at_head(m)).collect();
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        world.check_workspaces(&views);
    }))
    .expect_err("a name the copy never created fails");
    let message = failed.downcast_ref::<String>().unwrap();
    assert!(
        message.contains("[\"stray\"], which it never created"),
        "{message}"
    );
    let birth = format!("{}/stray", world.fx.machine_key(0));
    world.evidence.workspace_births.insert(birth);
    assert!(world.check_workspaces(&views)[0].contains("stray"));
}
