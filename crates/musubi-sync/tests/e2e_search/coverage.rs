//! Count walks reaching each rule or event, and how many passed all the checks afterwards.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::collections::BTreeSet;

/// Every rule of the state machine, and the setup choices, for listing those that never
/// fired.
pub const RULES: &[&str] = &[
    "commit",
    "edit_unsnapshotted",
    "describe",
    "new_commit",
    "new_merge",
    "rebase_revision",
    "rebase_source",
    "squash",
    "squash_into",
    "abandon",
    "resolve",
    "abandon_other_wc",
    "rewrite_under_other_wc",
    "bookmark_create",
    "bookmark_move",
    "bookmark_delete",
    "bookmark_set",
    "tag_set",
    "tag_delete",
    "undo",
    "at_op",
    "op_abandon",
    "abandon_while_forgotten",
    "status",
    "workspace_add",
    "workspace_commit",
    "workspace_rename",
    "workspace_forget",
    "forget_other_workspace",
    "forget_copy",
    "set_forget_after",
    "rename",
    "expire_idle",
    "origin_advance",
    "fetch",
    "push",
    "git_set_branch",
    "git_delete_branch",
    "sync",
    "sync_partial",
    "converge",
    "restart",
    "crash",
    "crash_while_syncing",
    "lose_cache",
    "restart_hub",
    "hub_goes_back",
    "remake_hub",
    "lose_reply",
    "join",
];

/// Events that are not rules: how the hive was set up, and outcomes worth reaching.
pub const EVENTS: &[&str] = &[
    "setup:three_machines",
    "setup:shared_workspace_name",
    "setup:shared_hostname",
    "setup:prejoin",
    "setup:empty",
    "push:accepted",
    "crash:writes_in_flight",
    "crash:cache_removed",
    "lost:reply",
    "lost:new_acceptance",
    "lost:notifications",
    "lost:poll",
    // Imports of git refs, by what explains each ref they changed (`imports`).
    "import:git_move",
    "import:concurrent_records",
    "import:plain_jj",
    // Imports of git's HEAD, by what explains each.
    "import:head_git_move",
    "import:concurrent_heads",
    "join:with_history",
    "join:fetch_conflict",
];

#[derive(Default, serde::Serialize)]
struct Count {
    reached: usize,
    checked: usize,
}

#[derive(Default)]
struct Coverage {
    walks: Count,
    current: BTreeSet<&'static str>,
    counts: BTreeMap<&'static str, Count>,
}

thread_local! {
    static COVERAGE: RefCell<Coverage> = RefCell::new(Coverage::default());
}

pub fn begin() {
    COVERAGE.with_borrow_mut(|c| {
        // A rejected or failed walk may never have reached its final checkpoint.
        c.current.clear();
        c.walks.reached += 1;
    });
}

/// A repeated event in the same walk counts once.
pub fn fired(event: &'static str) {
    debug_assert!(
        RULES.contains(&event) || EVENTS.contains(&event),
        "unlisted event {event}"
    );
    COVERAGE.with_borrow_mut(|c| {
        if c.current.insert(event) {
            c.counts.entry(event).or_default().reached += 1;
        }
    });
}

pub fn reached(event: &str) -> bool {
    COVERAGE.with_borrow(|c| c.current.contains(event))
}

pub fn checked() {
    COVERAGE.with_borrow_mut(|c| {
        c.walks.checked += 1;
        for event in &c.current {
            c.counts.get_mut(event).unwrap().checked += 1;
        }
    });
}

pub fn report(name: &str, test: impl FnOnce()) {
    COVERAGE.take();
    test();
    let mut c = COVERAGE.take();
    assert!(c.walks.checked > 0, "{name} checked no walks");
    for event in RULES.iter().chain(EVENTS) {
        c.counts.entry(event).or_default();
    }
    let mut never = vec![];
    let mut unchecked = vec![];
    for (&event, count) in &c.counts {
        if count.reached == 0 {
            never.push(event);
        } else if count.checked == 0 {
            unchecked.push(event);
        }
    }
    eprintln!(
        "{name} checked {}/{} walks. Never fired: {never:?}. Fired only in unfinished walks: {unchecked:?}",
        c.walks.checked, c.walks.reached
    );
    if let Some(dir) = std::env::var_os("MUSUBI_SEARCH_COVERAGE") {
        std::fs::create_dir_all(&dir).unwrap();
        let path = std::path::Path::new(&dir).join(format!("{name}.json"));
        let report = serde_json::json!({"walks": c.walks, "events": c.counts});
        std::fs::write(path, serde_json::to_vec_pretty(&report).unwrap()).unwrap();
    }
}
