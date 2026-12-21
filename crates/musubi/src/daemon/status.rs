//! A copy's persisted sync status and the synchronized snapshot shared with control requests.
//!
//! The worker records changes through `SharedStatus`, which keeps the memory update and the
//! best-effort file write under one lock. Foreground syncs use the same status format directly.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write as _;
use std::path::Path;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;
use std::time::SystemTime;

use musubi_sync::node::history_lost;
use serde::Deserialize;
use serde::Serialize;

use crate::control::FailureKind;
use crate::control::SyncFailure;
use crate::control::Synced;
use crate::repo::Located;

/// A repository's replication state, written after every sync attempt, by the daemon or by
/// `musubi sync` without one.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Status {
    pub last_attempt: Option<u64>,
    pub last_success: Option<u64>,
    pub known_seq: Option<u64>,
    pub known_head: Option<String>,
    pub error: Option<String>,
    /// Whether the error is one that syncing again can't get past, as after `jj op abandon`.
    #[serde(default)]
    pub paused: bool,
    /// Outgoing snapshot content needs a decision; receiving continues normally.
    #[serde(default)]
    pub publication_held: bool,
}

impl Status {
    pub fn path(repo_path: &Path) -> PathBuf {
        repo_path.join("musubi/status.json")
    }

    pub fn load(repo_path: &Path) -> Option<Self> {
        serde_json::from_slice(&fs::read(Self::path(repo_path)).ok()?).ok()
    }

    /// Records a sync: its error, if it failed, and the hive's head as it left the node
    /// knowing it.
    pub(super) fn synced(&mut self, error: Option<&SyncFailure>, known: &Synced) {
        self.last_attempt = Some(now());
        if error.is_none() {
            self.last_success = self.last_attempt;
        }
        self.set_error(error);
        self.known_seq = Some(known.seq);
        self.known_head = Some(known.head.clone());
    }

    /// Records an attempt that failed before it could sync, as to reach the hub.
    pub(super) fn failed(&mut self, error: &SyncFailure) {
        self.last_attempt = Some(now());
        self.set_error(Some(error));
    }

    fn set_error(&mut self, failure: Option<&SyncFailure>) {
        let kind = failure.map(|failure| failure.kind);
        self.paused = kind == Some(FailureKind::HistoryLost);
        self.publication_held = kind == Some(FailureKind::PublicationHeld);
        self.error = failure.map(|failure| failure.message.clone());
    }

    /// Overwrites the status in place: it changes at every sync attempt, and ext4 writes out
    /// at once a file truncated to nothing, or renamed over another. A reader that comes
    /// while it is written may find no status.
    pub(super) fn save(&self, repo_path: &Path) {
        let Ok(json) = serde_json::to_vec_pretty(self) else {
            return;
        };
        let write = || -> std::io::Result<()> {
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(false)
                .open(Self::path(repo_path))?;
            file.write_all(&json)?;
            file.set_len(json.len() as u64)
        };
        write().ok();
    }
}

pub fn publication_held(error: &anyhow::Error) -> bool {
    error
        .chain()
        .any(|cause| cause.is::<musubi_jj::node::PublicationHeld>())
}

/// What a sync that failed for a request to the hub timing out says. The hub may be working
/// out a large reply, which it gives when asked again, so the daemon retries.
pub const HUB_UNANSWERED: &str =
    "the hub didn't answer in time; it may still be busy, as with a large first sync";

/// A bare request timeout. A timeout with context, such as why ssh can't reach the hub,
/// keeps that more specific explanation.
pub fn hub_unanswered(error: &anyhow::Error) -> bool {
    let timeout = error
        .chain()
        .next()
        .and_then(|outer| outer.downcast_ref::<musubi_transport::TransportError>());
    matches!(timeout, Some(musubi_transport::TransportError::Timeout))
}

impl SyncFailure {
    pub(super) fn of(error: &anyhow::Error) -> Self {
        let kind = if publication_held(error) {
            FailureKind::PublicationHeld
        } else if history_lost(error) {
            FailureKind::HistoryLost
        } else if hub_unanswered(error) {
            FailureKind::HubUnanswered
        } else {
            FailureKind::Other
        };
        let message = if kind == FailureKind::HubUnanswered {
            HUB_UNANSWERED.to_owned()
        } else {
            format!("{error:#}")
        };
        Self { kind, message }
    }
}

pub fn now() -> u64 {
    SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

/// A worker's status, readable by the server without exposing its locking or file updates.
#[derive(Clone)]
pub(super) struct SharedStatus(Arc<Mutex<WorkerStatus>>);

struct WorkerStatus {
    sync: Status,
    snapshot_issues: BTreeMap<String, String>,
}

impl SharedStatus {
    pub(super) fn new(status: Status) -> Self {
        Self(Arc::new(Mutex::new(WorkerStatus {
            sync: status,
            snapshot_issues: BTreeMap::new(),
        })))
    }

    pub(super) fn snapshot(&self) -> Status {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .sync
            .clone()
    }

    pub(super) fn snapshot_issues(&self) -> BTreeMap<String, String> {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .snapshot_issues
            .clone()
    }

    pub(super) fn set_snapshot_issues(&self, issues: BTreeMap<String, String>) {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .snapshot_issues = issues;
    }

    pub(super) fn succeeded_since(&self, started: u64) -> bool {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .sync
            .last_success
            .is_some_and(|time| time >= started)
    }

    pub(super) fn publication_held(&self) -> bool {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .sync
            .publication_held
    }

    /// Records in memory and, if this is still the copy being served, in its status file.
    pub(super) fn record(&self, copy: Option<&Located>, change: impl FnOnce(&mut Status)) {
        let mut status = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        change(&mut status.sync);
        if let Some(located) = copy {
            status.sync.save(&located.repo_path);
        }
    }
}

#[cfg(test)]
mod tests {
    use musubi_transport::TransportError;

    use super::FailureKind;
    use super::HUB_UNANSWERED;
    use super::SyncFailure;

    /// A request to the hub timing out says that the hub didn't answer, rather than the
    /// transport's bare "request timed out". Under context, such as why ssh can't reach the
    /// hub, it keeps the context, which says more. Other errors say what they say.
    #[test]
    fn a_timeout_says_the_hub_did_not_answer() {
        let timeout = || anyhow::Error::new(TransportError::Timeout);
        let failure = SyncFailure::of(&timeout());
        assert_eq!(failure.kind, FailureKind::HubUnanswered);
        assert_eq!(failure.message, HUB_UNANSWERED);
        let same_text = anyhow::anyhow!(HUB_UNANSWERED);
        assert_eq!(SyncFailure::of(&same_text).kind, FailureKind::Other);
        let explained = timeout().context("ssh: connection refused");
        assert_eq!(
            SyncFailure::of(&explained).message,
            "ssh: connection refused: request timed out"
        );
        let other = anyhow::Error::new(TransportError::Disconnected).context("pushing");
        assert_eq!(SyncFailure::of(&other).message, "pushing: disconnected");
    }
}
