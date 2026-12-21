//! A copy's worker: its command channel, status, progress and dedicated sync thread.
//!
//! The server owns only a `Worker` handle. This module owns stopping and joining the thread,
//! locating its copy, retrying failed sessions, and reacting to repository and hub changes.

use std::collections::BTreeMap;
#[cfg(unix)]
use std::fs;
use std::panic::AssertUnwindSafe;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::time::Duration;
use std::time::SystemTime;

use anyhow::Context as _;
use bytes::Bytes;
use futures::FutureExt as _;
use musubi_hub::activity::Report;
use musubi_hub::hub_dir::HiveId;
use musubi_sync::driver::NodeDriver;
use musubi_sync::node::slashed_workspaces;
use musubi_sync::progress::Activity;
use musubi_sync::progress::Progress;
use musubi_sync::remote::HiveGone;
use musubi_sync::wire::Envelope;
use musubi_sync::wire::HUB_TOKEN;
use musubi_sync::wire::HeadNotice;
use musubi_sync::wire::HubWideReply;
use musubi_sync::wire::HubWideRequest;
use musubi_sync::wire::RELEASE;
use musubi_sync::wire::release_of;
use musubi_sync::wire::rpc_subject;
use tokio::sync::mpsc;
use tokio::sync::oneshot;
use tokio::sync::watch;

use super::Suspended;
use super::connections::Hubs;
use super::snapshots;
use super::status::SharedStatus;
use super::status::Status;
use super::status::now;
use super::status::publication_held;
use super::sync::Left;
use super::sync::known;
use super::sync::leave_hive;
use super::sync::open_driver;
use super::sync::unjoin;
use crate::backoff::Backoff;
use crate::config::Entry;
use crate::config::HiveConfig;
use crate::config::Membership;
use crate::config::UserState;
use crate::control::Cancelled;
use crate::control::FailureKind;
use crate::control::SyncFailure;
use crate::control::SyncResult;
use crate::control::Synced;
use crate::copy;
use crate::hub::Connection;
use crate::repo::Located;
use crate::watch::Watcher;

const POLL_INTERVAL: Duration = Duration::from_secs(30);
const MAX_BACKOFF: Duration = Duration::from_secs(60);
const MAX_SYNC_WAITERS: usize = 64;
const REPORT_TIMEOUT: Duration = Duration::from_secs(10);
/// How often a repository that syncs is checked for whether gc is due.
const GC_CHECK_INTERVAL: Duration = Duration::from_secs(60 * 60);
/// How often a sync that takes long logs what it is doing, as a first sync of much does.
const LONG_SYNC_LOG_INTERVAL: Duration = Duration::from_secs(30);

pub(super) type SyncReply = oneshot::Sender<SyncResult>;

/// Whether the command waiting on a copy's first sync, which `musubi join`, `create` and
/// `clone` ask for ([`crate::control::Request::Join`]), can still stop it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    /// Not known yet: the copy's worker is starting over for the sync.
    Starting,
    /// None can: none waits on it, or it has answered the one that did.
    Closed,
    /// One can: the copy has applied nothing of the hive's history since it joined, and
    /// applies nothing while this lasts.
    Open,
    /// Too late: the copy has begun applying the hive's history, which goes on.
    Applying,
    /// Closed after allowing an application. A replacement worker needs to know this too.
    Applied,
    /// Leaving. The gate refuses to apply until the outcome is known.
    Stopping,
    /// The copy left its hive. End its worker.
    Stopped,
}

#[derive(Clone, Copy)]
enum Event {
    Start,
    Inherit,
    Apply,
    Close,
    Stop,
    Left,
    Failed,
}

impl Stage {
    /// The transitions of `formal/Musubi/FirstSync.lean`. A stop reserves the gate until the
    /// copy leaves or fails to leave. Only a successful leave ends the worker.
    fn next(self, event: Event) -> Self {
        match (self, event) {
            (Self::Starting, Event::Start) => Self::Open,
            (Self::Starting, Event::Inherit | Event::Apply) | (Self::Open, Event::Apply) => {
                Self::Applying
            }
            (Self::Closed, Event::Inherit | Event::Apply) | (Self::Applying, Event::Close) => {
                Self::Applied
            }
            (Self::Starting | Self::Open, Event::Close) | (Self::Stopping, Event::Failed) => {
                Self::Closed
            }
            (Self::Open, Event::Stop) => Self::Stopping,
            (Self::Stopping, Event::Left) => Self::Stopped,
            _ => self,
        }
    }
}

/// A copy's first sync, as far as stopping it goes, shared by the server, the copy's worker,
/// its thread and its sync's gate ([`NodeDriver::before_applying`]). Each change of stage is
/// made under the channel's lock, so that the gate and a command stopping the sync never
/// both win.
#[derive(Clone)]
pub(super) struct FirstSync(Arc<Shared>);

struct Shared {
    /// The copy's machine key.
    key: String,
    stage: watch::Sender<Stage>,
}

impl FirstSync {
    fn new(key: &str, stage: Stage) -> Self {
        Self(Arc::new(Shared {
            key: key.to_owned(),
            stage: watch::Sender::new(stage),
        }))
    }

    /// A sync of `key`'s copy no command can stop.
    pub(super) fn closed(key: &str) -> Self {
        Self::new(key, Stage::Closed)
    }

    /// A sync of `key`'s copy that a command waits on, whose worker is about to start over.
    pub(super) fn starting(key: &str) -> Self {
        Self::new(key, Stage::Starting)
    }

    /// Takes one step under the channel lock and returns the stage before it.
    fn step(&self, event: Event) -> Stage {
        let mut before = None;
        self.0.stage.send_if_modified(|stage| {
            let old = *stage;
            before = Some(old);
            *stage = old.next(event);
            *stage != old
        });
        before.expect("send_if_modified always runs its closure")
    }

    /// A worker we replaced may already have applied some of the hive's history.
    pub(super) fn started(&self, applied: bool) {
        self.step(if applied {
            Event::Inherit
        } else {
            Event::Start
        });
    }

    fn applied(&self) -> bool {
        matches!(*self.0.stage.borrow(), Stage::Applying | Stage::Applied)
    }

    fn may_apply(&self) -> anyhow::Result<()> {
        let before = self.step(Event::Apply);
        anyhow::ensure!(
            !matches!(before, Stage::Stopping | Stage::Stopped),
            "the first sync was stopped"
        );
        Ok(())
    }

    /// No command can stop the sync any more, unless one has.
    pub(super) fn close(&self) {
        self.step(Event::Close);
    }

    /// Stops the sync, if it can be, because of `why`, taking the copy out of its hive with
    /// `leave`. Says how that went, once the copy has left, or why it couldn't leave, in which
    /// case the sync goes on.
    pub(super) async fn stop(
        &self,
        why: &str,
        leave: impl FnOnce(&str) -> anyhow::Result<()>,
    ) -> Result<Cancelled, String> {
        let gone = |_| "the repository's thread stopped".to_owned();
        let mut stage = self.0.stage.subscribe();
        stage
            .wait_for(|stage| *stage != Stage::Starting)
            .await
            .map_err(gone)?;
        let stopping = self.step(Event::Stop) == Stage::Open;
        // At once, and not once the worker has ended, which may be after a long import, by
        // when the user may have joined again. Safe, as the copy has applied none of the
        // hive's history, and the gate lets its sync apply none now, wherever it is. Open, the
        // stage is its worker's, the one serving the copy (`Supervisor::replace`); one another
        // command starts in its place, once it has gone, finds the copy left before it syncs,
        // since this leaves without waiting for anything.
        if stopping {
            let key = &self.0.key;
            tracing::info!(copy = %key, "stopping the first sync, as {why}; the copy leaves its hive");
            match leave(key) {
                Ok(()) => {
                    self.step(Event::Left);
                }
                Err(err) if err.is::<Left>() => {
                    // The membership write committed. The stale entry fails the daemon's
                    // membership check even if it survives until the next restart.
                    tracing::warn!(copy = %key, "{err:#}");
                    self.step(Event::Left);
                }
                // Not stopped after all: the sync goes on, as the copy is still in its hive.
                // Its gate may have refused it meanwhile, which a retry gets past.
                Err(err) => {
                    let err = format!("{err:#}");
                    tracing::error!(copy = %key, "the copy couldn't leave its hive: {err}");
                    self.step(Event::Failed);
                    return Err(err);
                }
            }
        }
        Ok(match self.settled().await {
            Stage::Stopped => Cancelled::Stopped,
            Stage::Applying => Cancelled::TooLate,
            _ => Cancelled::Answered,
        })
    }

    /// The worker may finish a sync while the command is writing the membership record.
    /// Wait for the outcome before deciding whether to discard the result and exit.
    async fn settled(&self) -> Stage {
        let mut stage = self.0.stage.subscribe();
        *stage
            .wait_for(|stage| *stage != Stage::Stopping)
            .await
            .expect("the sender is held by self")
    }

    /// Resolves once the sync is stopped.
    async fn stopped(&self) {
        let mut stage = self.0.stage.subscribe();
        stage.wait_for(|stage| *stage == Stage::Stopped).await.ok();
    }
}

/// The server's handle to one copy. Its channel, state and thread stay together until stopped.
pub(super) struct Worker {
    requests: mpsc::UnboundedSender<SyncReply>,
    /// Stopping abandons any sync in progress, as a crash the protocol recovers from.
    stop: watch::Sender<bool>,
    status: SharedStatus,
    progress: Progress,
    first: FirstSync,
    thread: std::thread::JoinHandle<()>,
}

impl Worker {
    /// Serves `key`'s copy, its first sync stoppable as `first` says.
    pub(super) fn start(key: String, hubs: Arc<Hubs>, first: FirstSync) -> Self {
        let (requests, receiver) = mpsc::unbounded_channel();
        let (stop, stopped) = watch::channel(false);
        let initial = held_copy(&key)
            .and_then(|located| Status::load(&located.repo_path))
            .unwrap_or_default();
        let status = SharedStatus::new(initial);
        let progress = Progress::default();
        let thread = {
            let status = status.clone();
            let progress = progress.clone();
            let first = first.clone();
            std::thread::Builder::new()
                .name(format!("serve {key}"))
                .spawn(move || serve(&key, receiver, stopped, &status, &progress, &hubs, &first))
                .expect("spawning a thread")
        };
        Self {
            requests,
            stop,
            status,
            progress,
            first,
            thread,
        }
    }

    pub(super) fn is_finished(&self) -> bool {
        self.thread.is_finished()
    }

    /// Enqueues the request while the registry is locked; waiting for it needs no registry lock.
    pub(super) fn request_sync(&self) -> Result<oneshot::Receiver<SyncResult>, String> {
        let (reply, result) = oneshot::channel();
        self.requests
            .send(reply)
            .map_err(|_| "the daemon stopped serving this repository".to_owned())?;
        Ok(result)
    }

    /// Whether this worker could have applied history, even as it stopped. A worker
    /// already finished served the copy before it last left its hive.
    pub(super) async fn stop(self) -> bool {
        let live = !self.is_finished();
        self.first.close();
        self.stop.send(true).ok();
        tokio::task::spawn_blocking(move || self.thread.join().ok())
            .await
            .ok();
        // A cancellation that won before close may still be writing the leave.
        self.first.settled().await;
        live && self.first.applied()
    }

    pub(super) fn progress(&self) -> Activity {
        self.progress.get()
    }

    pub(super) fn status(&self) -> Status {
        self.status.snapshot()
    }

    pub(super) fn snapshot_issues(&self) -> BTreeMap<String, String> {
        self.status.snapshot_issues()
    }
}

/// Serves one copy until told to stop: a single-threaded runtime, since jj-lib's
/// repository handles are used from one thread.
fn serve(
    key: &str,
    requests: mpsc::UnboundedReceiver<SyncReply>,
    stop: watch::Receiver<bool>,
    status: &SharedStatus,
    progress: &Progress,
    hubs: &Hubs,
    first: &FirstSync,
) {
    // Everything this thread logs is about this copy. At error level, the span stays on
    // under any filter that shows anything.
    let _span = tracing::error_span!("sync", copy = %key).entered();
    let runtime = match tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
    {
        Ok(runtime) => runtime,
        Err(err) => {
            tracing::error!("{err}");
            return;
        }
    };
    runtime.block_on(async {
        let mut stop = stop;
        tokio::select! {
            () = serve_retrying(key, requests, status, progress, hubs, first) => {}
            () = snapshotting(key, status) => {}
            () = stopped(&mut stop) => {}
            // Ending the sync wherever it waits, as a crash would. Safe, as nothing of the
            // hive's history has been applied, and the gate lets none be applied now.
            () = first.stopped() => {}
        }
    });
    // Dropping the runtime joins blocking work, including a snapshot already in flight.
    // `Worker::stop` joins this thread before letting another worker take its place.
}

/// Takes `key`'s copy, whose first sync was stopped, out of its hive, without telling the
/// hive, which would take the sync that was stopped. It keeps its key, which joining again
/// takes up ([`super::sync::unjoin`]).
pub(super) fn leave_unsynced(key: &str) -> anyhow::Result<()> {
    let Some(located) = held_copy(key) else {
        anyhow::bail!("the copy is no longer where it joined");
    };
    let Some(hive) = HiveConfig::load(&located.repo_path)? else {
        return Ok(());
    };
    // False if it isn't part of that hive any more, as after `musubi leave` meanwhile.
    unjoin(&located, &hive)?;
    Ok(())
}

/// Waits until told to stop, or until nothing can tell it anything any more.
async fn stopped(stop: &mut watch::Receiver<bool>) {
    stop.wait_for(|stop| *stop).await.ok();
}

/// Serves a copy, starting over after anything goes wrong, such as the hub being out of
/// reach, the repository's git store moving, or the copy not being where its entry says: it
/// may be servable soon.
///
/// So does a panic, which jj-lib and jj-core raise on some input they can't handle, and
/// which the thread would otherwise end by, leaving the copy unserved until the daemon
/// restarts. The sync of the copy fails with what it said, as any other does.
async fn serve_retrying(
    key: &str,
    requests: mpsc::UnboundedReceiver<SyncReply>,
    status: &SharedStatus,
    progress: &Progress,
    hubs: &Hubs,
    first: &FirstSync,
) {
    retrying(
        requests,
        status,
        || held_copy(key),
        async |requests, waiting| {
            serve_async(key, requests, status, progress, waiting, hubs, first).await
        },
    )
    .await;
}

/// Calls `serve` until it ends without failing, or nothing can send requests any more, backing
/// off after each failure, a panic included. `copy` finds the copy being served, if it is
/// where its entry says.
async fn retrying(
    mut requests: mpsc::UnboundedReceiver<SyncReply>,
    status: &SharedStatus,
    copy: impl Fn() -> Option<Located>,
    mut serve: impl AsyncFnMut(
        &mut mpsc::UnboundedReceiver<SyncReply>,
        &mut Vec<SyncReply>,
    ) -> anyhow::Result<()>,
) {
    let mut waiting = vec![];
    let mut backoff = Backoff::new(Duration::from_secs(1), MAX_BACKOFF);
    loop {
        collect_waiters(&mut requests, &mut waiting);
        let started = now();
        match catching("the sync", serve(&mut requests, &mut waiting))
            .await
            .and_then(|served| served)
        {
            Ok(()) => return,
            Err(err) => {
                if err.downcast_ref::<Suspended>().is_some() {
                    tracing::warn!("{err:#}; looking again in {:?}", backoff.peek());
                } else {
                    tracing::error!("{err:#}; retrying in {:?}", backoff.peek());
                }
                let failure = SyncFailure::of(&err);
                // Into the copy, if it is where its entry says; never into what is there
                // instead.
                status.record(copy().as_ref(), |status| status.failed(&failure));
                answer_all(&mut waiting, &Err(failure));
            }
        }
        let succeeded = status.succeeded_since(started);
        if succeeded {
            backoff.reset();
        }
        if pause(backoff.next(), &mut requests, &mut waiting).await {
            return;
        }
    }
}

/// Keeps `key`'s snapshots going, starting over after a panic, which would otherwise end the
/// copy's thread.
async fn snapshotting(key: &str, status: &SharedStatus) {
    let mut backoff = Backoff::new(Duration::from_secs(1), MAX_BACKOFF);
    loop {
        match catching("snapshotting", snapshots::serve(key, status)).await {
            Ok(()) => return,
            Err(err) => {
                tracing::error!("{err:#}; starting over in {:?}", backoff.peek());
                tokio::time::sleep(backoff.next()).await;
            }
        }
    }
}

/// Awaits `work`, whose panic is an error saying what it said, as the hub's worker answers a
/// request that panics. The thread goes on, and drops what the panic left behind as it
/// unwound: nothing the work shares is left half-changed that a new attempt doesn't open
/// afresh.
async fn catching<T>(what: &str, work: impl Future<Output = T>) -> anyhow::Result<T> {
    AssertUnwindSafe(work)
        .catch_unwind()
        .await
        .map_err(|panic| anyhow::anyhow!("{what} panicked: {}", panic_message(panic.as_ref())))
}

/// What a panic said, if it said it as text.
fn panic_message(panic: &(dyn std::any::Any + Send)) -> &str {
    panic
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| panic.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("a panic")
}

/// Waits `delay` or takes a batch of sync requests. Returns whether the channel closed.
pub(super) async fn pause(
    delay: Duration,
    requests: &mut mpsc::UnboundedReceiver<SyncReply>,
    waiting: &mut Vec<SyncReply>,
) -> bool {
    tokio::select! {
        () = tokio::time::sleep(delay) => false,
        ready = next_batch(requests, waiting) => !ready,
    }
}

/// Wait for requests, both in backoff and in a running session. A busy sender cannot
/// delay the sync indefinitely. False means the last sender is gone.
async fn next_batch(
    requests: &mut mpsc::UnboundedReceiver<SyncReply>,
    waiting: &mut Vec<SyncReply>,
) -> bool {
    let room = MAX_SYNC_WAITERS - waiting.len();
    requests.recv_many(waiting, room).await;
    !waiting.is_empty()
}

/// A poll or another trigger already called for an attempt. Add any queued callers
/// without waiting for more. Cancelling a pending `recv_many` takes nothing.
fn collect_waiters(
    requests: &mut mpsc::UnboundedReceiver<SyncReply>,
    waiting: &mut Vec<SyncReply>,
) {
    let _ = next_batch(requests, waiting).now_or_never();
}

/// Answers every command waiting for a sync with `reply`, and forgets them. A command that has
/// stopped waiting is no one to tell.
fn answer_all(waiting: &mut Vec<SyncReply>, reply: &SyncResult) {
    for waiter in waiting.drain(..) {
        waiter.send(reply.clone()).ok();
    }
}

/// The copy `key`'s entry names, if it is where the entry says, and its repository is there
/// to find; any failure to tell is that there is none.
fn held_copy(key: &str) -> Option<Located> {
    UserState::load()
        .ok()
        .and_then(|state| state.entry(key).cloned())
        .filter(|entry| copy::holds(entry, &entry.path))
        .and_then(|entry| Located::find(&entry.path).ok())
}

/// Finds the copy `key`'s entry names: at its path, or where jj last saw it, which moves the
/// entry there.
fn find_copy(key: &str) -> anyhow::Result<Option<(Entry, Located)>> {
    let Some(entry) = UserState::load()?.entry(key).cloned() else {
        return Ok(None);
    };
    if copy::holds(&entry, &entry.path) {
        let located = Located::find(&entry.path)?;
        return Ok(Some((entry, located)));
    }
    if let Some(path) = copy::moved_to(&entry) {
        tracing::info!(
            "the copy moved from {} to {}; serving it there",
            entry.path.display(),
            path.display()
        );
        if !UserState::move_entry(&entry, path.clone())? {
            return Err(Suspended("its entry changed while the daemon found it".to_owned()).into());
        }
        let moved = Entry { path, ..entry };
        let located = Located::find(&moved.path)?;
        return Ok(Some((moved, located)));
    }
    let why = match Located::find(&entry.path) {
        Err(_) => format!("{} is missing", entry.path.display()),
        Ok(located) => {
            let found = copy::Found::read(&located.repo_path)?;
            let why = copy::check(&entry, &found)
                .err()
                .unwrap_or_else(|| "it changed".to_owned());
            format!(
                "the repository at {} isn't the copy: {why}",
                entry.path.display()
            )
        }
    };
    Err(Suspended(why).into())
}

/// The identity of `path`'s directory, which changes when it is replaced, as by restoring a
/// backup, though what is in it may not.
#[cfg(unix)]
fn identity(path: &Path) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt as _;
    let metadata = fs::metadata(path).ok()?;
    Some((metadata.dev(), metadata.ino()))
}

#[cfg(not(unix))]
fn identity(_path: &Path) -> Option<(u64, u64)> {
    None
}

async fn serve_async(
    key: &str,
    requests: &mut mpsc::UnboundedReceiver<SyncReply>,
    status: &SharedStatus,
    progress: &Progress,
    waiting: &mut Vec<SyncReply>,
    hubs: &Hubs,
    first: &FirstSync,
) -> anyhow::Result<()> {
    // No entry: the copy left, or its hive was removed.
    let Some(mut session) =
        Session::open(key, requests, status, progress, waiting, hubs, first).await?
    else {
        return Ok(());
    };
    loop {
        let trigger = match session.next_trigger().await? {
            Flow::On(trigger) => trigger,
            Flow::Again => continue,
            Flow::Done => return Ok(()),
        };
        // Attach the batch before the copy and settings checks. Requests arriving during
        // this attempt can have changes of their own for the next one to see.
        collect_waiters(session.requests, session.waiting);
        session.check_copy()?;
        match session.wait_for_hub().await {
            Flow::On(()) => {}
            Flow::Again => continue,
            Flow::Done => return Ok(()),
        }
        session.reopen_if_changed()?;
        let attempt = session.sync(&trigger).await;
        if let Flow::Done = session.after_sync(attempt).await? {
            return Ok(());
        }
    }
}

/// Where the serving loop goes after a step.
enum Flow<T> {
    /// On to the next step, with what this one found.
    On(T),
    /// Back to waiting for a reason to sync.
    Again,
    /// Serving is over: the copy left its hive, or nothing can send requests any more.
    Done,
}

/// How a sync went, for [`Session::after_sync`].
struct Attempt {
    result: anyhow::Result<usize>,
    /// What the copy knows of the hive after it.
    synced: Synced,
    /// Whether publication was held before it.
    held_before: bool,
    /// Why the sync before it failed, if it did.
    error_before: Option<String>,
}

/// One copy served in its hive, from opening it until something calls for starting over.
///
/// Fields drop in the order they are declared: the watches, subscription and driver before
/// the connection they use, as when they were locals declared in the opposite order.
struct Session<'a> {
    requests: &'a mut mpsc::UnboundedReceiver<SyncReply>,
    status: &'a SharedStatus,
    waiting: &'a mut Vec<SyncReply>,
    gc_checked: Option<std::time::Instant>,
    /// Why the hub was out of reach when last asked, to log once rather than at every retry.
    unreachable: Option<String>,
    /// Whether the connection coming back has cut short a wait to retry since the last sync
    /// that worked.
    woke_early: bool,
    retry: bool,
    backoff: Backoff,
    poll: tokio::time::Interval,
    /// Where jj records the copy's path, which it rewrites when it finds the copy moved. A
    /// copy moved is news only there, until the poll: the op heads watch, on the old path,
    /// sees nothing on macOS, and on Linux sees heads under paths that no longer exist.
    moves: Option<Watcher>,
    watcher: Option<Watcher>,
    reconnections: musubi_transport::Reconnections,
    notices: musubi_transport::Subscription,
    driver: NodeDriver,
    /// What the sync is doing, for its log while it takes long.
    progress: Progress,
    first: FirstSync,
    machine: String,
    connection: Arc<Connection>,
    /// The identity of the repository's directory when it was last opened.
    opened: Option<(u64, u64)>,
    hive: HiveConfig,
    located: Located,
    entry: Entry,
}

/// One poll sees all the work that arrived during a long sync or a disconnection.
fn polling() -> tokio::time::Interval {
    let mut poll = tokio::time::interval(POLL_INTERVAL);
    poll.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
    poll
}

/// Running out of filesystem watches costs prompt notification, but polling still works.
fn watch_heads(repo_path: &Path) -> Option<Watcher> {
    Watcher::op_heads(repo_path)
        .inspect_err(|err| tracing::debug!("polling for new operations: {err:#}"))
        .ok()
}

impl<'a> Session<'a> {
    /// Finds the copy `key`'s entry names, connects to its hub and opens it, or finds no
    /// entry.
    async fn open(
        key: &str,
        requests: &'a mut mpsc::UnboundedReceiver<SyncReply>,
        status: &'a SharedStatus,
        progress: &Progress,
        waiting: &'a mut Vec<SyncReply>,
        hubs: &Hubs,
        first: &FirstSync,
    ) -> anyhow::Result<Option<Self>> {
        let Some((entry, located)) = find_copy(key)? else {
            return Ok(None);
        };
        let hive = HiveConfig::load(&located.repo_path)?
            .with_context(|| format!("{} is not part of a hive", entry.path.display()))?;
        let opened = identity(&located.repo_path);
        let connection = hubs.connect(&hive.hub).await?;
        let own = hubs.own_connections(&hive.hub);
        let (mut driver, machine) = open_driver(&located, &hive, &connection, own, progress)?;
        let gate = first.clone();
        driver.before_applying(move || gate.may_apply());
        let transport = &connection.transport;
        let notices = transport.subscribe(&hive.head_subject()).await?;
        let reconnections = transport.reconnections();
        let watcher = watch_heads(&located.repo_path);
        let moves = crate::settings::config_id_dir(&entry.config_id).and_then(|dir| {
            Watcher::moves(&dir)
                .inspect_err(|err| tracing::debug!("{err:#}"))
                .ok()
        });
        let poll = polling();
        tracing::info!("serving in hive {}", hive.display_name());
        Ok(Some(Self {
            requests,
            status,
            waiting,
            gc_checked: None,
            unreachable: None,
            woke_early: false,
            retry: false,
            backoff: Backoff::new(Duration::from_millis(500), MAX_BACKOFF),
            poll,
            moves,
            watcher,
            reconnections,
            notices,
            driver,
            progress: progress.clone(),
            first: first.clone(),
            machine,
            connection,
            opened,
            hive,
            located,
            entry,
        }))
    }

    /// Why to sync next. After a failure, try again once the backoff has passed, rather than
    /// waiting for something to change; and sync at once when asked.
    async fn next_trigger(&mut self) -> anyhow::Result<Flow<String>> {
        if self.retry {
            return Ok(Flow::On("a retry".to_owned()));
        }
        if !self.waiting.is_empty() {
            return Ok(Flow::On("a request".to_owned()));
        }
        let trigger = tokio::select! {
            _ = self.poll.tick() => {
                if self.watcher.is_none() {
                    self.watcher = watch_heads(&self.located.repo_path);
                }
                "the poll interval".to_owned()
            }
            () = crate::watch::changed(self.watcher.as_mut()) => "a local operation".to_owned(),
            () = crate::watch::changed(self.moves.as_mut()) => match copy::moved_to(&self.entry) {
                // Served where it is now, once found again.
                Some(path) => {
                    return Err(Suspended(format!("the copy moved to {}", path.display())).into());
                }
                None => return Ok(Flow::Again),
            },
            // Announcements made while it was disconnected, as while the machine
            // slept, are lost.
            () = self.reconnections.next() => "reconnecting to the hub".to_owned(),
            notice = self.notices.next() => {
                let Some(notice) = notice else { anyhow::bail!("lost the head subscription") };
                match Envelope::<HeadNotice>::decode(&notice.payload) {
                    Ok(notice) => {
                        let seq = notice.seq;
                        self.driver.notice(notice)?;
                        format!("the hub announcing {seq}")
                    }
                    Err(err) => {
                        tracing::warn!("ignoring announcement: {err:#}");
                        "an unreadable announcement".to_owned()
                    }
                }
            }
            ready = next_batch(self.requests, self.waiting) => {
                if !ready {
                    return Ok(Flow::Done);
                }
                "a request".to_owned()
            }
        };
        Ok(Flow::On(trigger))
    }

    /// Checks that the repository is still the copy, before anything is read from it or
    /// written to it, its status included.
    fn check_copy(&mut self) -> anyhow::Result<()> {
        let found = copy::Found::read(&self.located.repo_path)?;
        if let Err(why) = copy::check(&self.entry, &found) {
            let why = format!(
                "the repository at {} isn't the copy: {why}",
                self.entry.path.display()
            );
            return Err(Suspended(why).into());
        }
        Ok(())
    }

    /// While the hub is out of reach, a sync could only wait for its requests to time out.
    /// Say why instead, to `musubi status` and to any command waiting, and wait for the
    /// connection to come back, or for the backoff to pass.
    async fn wait_for_hub(&mut self) -> Flow<()> {
        // A reconnection from now on ends the wait.
        self.reconnections.seen();
        if !self.connection.transport.connected()
            && let Some(why) = self.connection.out_of_reach().await
        {
            if self.unreachable.as_ref() != Some(&why) {
                tracing::warn!("{why}");
            }
            let failure = SyncFailure::from(why.clone());
            self.status
                .record(Some(&self.located), |status| status.failed(&failure));
            answer_all(self.waiting, &Err(failure));
            self.unreachable = Some(why);
            self.retry = true;
            // Nothing failed here, so nothing need start over; and the connection coming
            // back always ends the wait, since no sync ran that could lose it again.
            let stopped = tokio::select! {
                stopped = pause(self.backoff.next(), self.requests, self.waiting) => stopped,
                () = self.reconnections.next() => false,
            };
            return if stopped { Flow::Done } else { Flow::Again };
        }
        self.unreachable = None;
        Flow::On(())
    }

    /// Reopens the repository when its directory or jj's settings change. The stores keep
    /// their signer and other settings from when they opened, so updating the loader alone
    /// would keep signing with the old key. An unchanged config keeps the existing caches.
    fn reopen_if_changed(&mut self) -> anyhow::Result<()> {
        let now_identity = identity(&self.located.repo_path);
        let settings =
            crate::settings::load(&self.located.workspace_root, &self.located.repo_path)?;
        if now_identity != self.opened
            || !crate::settings::unchanged(self.driver.settings(), &settings)
        {
            tracing::info!("the repository's directory or settings changed; opening it afresh");
            let settings = self
                .driver
                .settings()
                .with_new_config(settings.config().clone())?;
            self.driver
                .reopen(self.located.open_with_settings(&settings)?)?;
            self.watcher = watch_heads(&self.located.repo_path);
            self.opened = now_identity;
        }
        Ok(())
    }

    /// Syncs once, for `trigger`.
    async fn sync(&mut self, trigger: &str) -> Attempt {
        tracing::debug!("syncing after {trigger}");
        let started = std::time::Instant::now();
        // Reconnecting during the sync, which may miss announcements, calls for another.
        self.reconnections.seen();
        let held_before = self.status.publication_held();
        let error_before = self.status.snapshot().error;
        // Saying what it does every so often, so that a long one, as a first sync of much is,
        // shows in the log as going on.
        let result = {
            let sync = self.driver.sync();
            tokio::pin!(sync);
            let mut every = tokio::time::interval_at(
                tokio::time::Instant::now() + LONG_SYNC_LOG_INTERVAL,
                LONG_SYNC_LOG_INTERVAL,
            );
            loop {
                tokio::select! {
                    result = &mut sync => break result,
                    _ = every.tick() => tracing::info!(
                        "syncing for {}s so far: {}",
                        started.elapsed().as_secs(),
                        doing(self.progress.get())
                    ),
                }
            }
        };
        tracing::debug!("sync took {:?}", started.elapsed());
        let synced = known(&self.driver);
        // Why the hub is out of reach, if the connector knows, says more than a timeout.
        let result = match result {
            Ok(synced) => Ok(synced),
            Err(err) => Err(self.connection.explain(err).await),
        };
        Attempt {
            result,
            synced,
            held_before,
            error_before,
        }
    }

    /// Records and reports how a sync went, answers whoever asked for it, and readies the
    /// next: [`Flow::Done`] when serving is over, else [`Flow::Again`].
    async fn after_sync(&mut self, attempt: Attempt) -> anyhow::Result<Flow<()>> {
        let Attempt {
            result,
            synced,
            held_before,
            error_before,
        } = attempt;
        // The copy has left its hive: nothing of this sync is its to record, nor the hub's to
        // hear. Serving ends as soon as this waits.
        if self.first.settled().await == Stage::Stopped {
            return Ok(Flow::Done);
        }
        // The hive is over: leave it, then say so, so that whoever asked finds it left.
        if let Err(err) = &result
            && HiveGone::of(err) == Some(HiveGone::Removed)
        {
            let message = format!(
                "{err:#}, so this repository no longer syncs with it; everything it has stays"
            );
            // Changed meanwhile, as by `musubi join --hub`: start over with what it is now.
            match leave_hive(&self.located, &self.hive, Membership::Removed) {
                Ok(true) => {}
                Ok(false) => anyhow::bail!("this repository's hive or hub changed while it synced"),
                // As with cancellation, the membership write already committed.
                Err(err) if err.is::<Left>() => tracing::warn!("{err:#}"),
                Err(err) => return Err(err),
            }
            tracing::warn!("{message}");
            let failure = SyncFailure {
                kind: FailureKind::HiveRemoved,
                message,
            };
            answer_all(self.waiting, &Err(failure));
            return Ok(Flow::Done);
        }
        let reply = match &result {
            Ok(_) => Ok(synced.clone()),
            Err(err) => Err(SyncFailure::of(err)),
        };
        self.status.record(Some(&self.located), |status| {
            status.synced(reply.as_ref().err(), &synced);
        });
        report(
            &self.connection,
            &self.located.repo_path,
            &self.hive,
            &self.machine,
            synced.seq,
            reply.as_ref().err().map(|failure| &failure.message),
        );
        answer_all(self.waiting, &reply);
        match result {
            Ok(_) => {
                self.backoff.reset();
                self.retry = false;
                self.woke_early = false;
                if self
                    .gc_checked
                    .is_none_or(|checked| checked.elapsed() >= GC_CHECK_INTERVAL)
                {
                    self.gc_checked = Some(std::time::Instant::now());
                    collect_garbage(&self.located);
                }
                Ok(Flow::Again)
            }
            // Renaming a workspace with a `/` in its name wakes the next sync, so there's no
            // need to retry here.
            Err(err) if slashed_workspaces(&err) => {
                if error_before.as_deref() != Some(format!("{err:#}").as_str()) {
                    tracing::warn!("{err:#}");
                }
                self.retry = false;
                self.backoff.reset();
                Ok(Flow::Again)
            }
            Err(err) if publication_held(&err) => {
                if !held_before {
                    tracing::warn!("{err:#}");
                }
                // No reconnect/reopen loop for a policy hold. Keep the immutable accounting
                // cache, and keep listening for incoming and local work.
                self.retry = false;
                self.backoff.reset();
                Ok(Flow::Again)
            }
            Err(err) => self.after_failure(&err).await,
        }
    }

    /// Starts over after a sync failed, reopened, and waits out the backoff before retrying.
    async fn after_failure(&mut self, err: &anyhow::Error) -> anyhow::Result<Flow<()>> {
        tracing::warn!("{err:#}");
        // What failed may be that the copy is no longer there, as when it was moved or
        // deleted during the sync: then open nothing there, which would write.
        if !copy::holds(&self.entry, &self.entry.path) {
            return Err(Suspended(format!(
                "the copy is no longer at {}",
                self.entry.path.display()
            ))
            .into());
        }
        // Lost replies are indistinguishable from lost requests, and the open repository's
        // cached state may be what failed: start over, reopened.
        if let Err(err) = self
            .located
            .open()
            .and_then(|repo| self.driver.reopen(repo))
        {
            tracing::warn!("cannot reopen: {err:#}");
            self.driver.restart();
        }
        // So too may the watcher, if the directory it watches was replaced, as by restoring
        // a backup: one watching a deleted directory never wakes.
        self.watcher = watch_heads(&self.located.repo_path);
        self.retry = true;
        // The connection coming back while it waits, as after the machine slept, ends the
        // wait, but only once: a sync that itself loses the connection would otherwise come
        // straight back, again and again.
        self.reconnections.seen();
        let stopped = tokio::select! {
            stopped = pause(self.backoff.next(), self.requests, self.waiting) => stopped,
            () = self.reconnections.next(), if !self.woke_early => {
                self.woke_early = true;
                false
            }
        };
        Ok(if stopped { Flow::Done } else { Flow::Again })
    }
}

/// What a sync is doing, as its log says it.
fn doing(activity: Activity) -> String {
    match activity {
        Activity::Asking => "waiting for the hub".to_owned(),
        Activity::Sending { done, total } => format!("sending {}", crate::ui::bytes(done, total)),
        Activity::Receiving { done, total } => {
            format!("receiving {}", crate::ui::bytes(done, total))
        }
        Activity::Importing => "importing commits".to_owned(),
        Activity::Applying { done } => format!("applying operations, {done} so far"),
    }
}

/// Whether a gc runs, in any repository the daemon serves: one at a time is enough.
static COLLECTING: AtomicBool = AtomicBool::new(false);

/// Starts a gc in the repository on a thread of its own, if it is due (see `musubi_jj::gc`)
/// and none is running, so that syncs go on meanwhile.
fn collect_garbage(located: &Located) {
    if !musubi_jj::gc::due(&located.repo_path, SystemTime::now())
        || COLLECTING.swap(true, Ordering::AcqRel)
    {
        return;
    }
    let (workspace_root, repo_path) = (located.workspace_root.clone(), located.repo_path.clone());
    let spawned = std::thread::Builder::new()
        .name(format!("gc {}", repo_path.display()))
        .spawn(move || {
            /// Lets the next gc start once this one ends, however it ends.
            struct Done;
            impl Drop for Done {
                fn drop(&mut self) {
                    COLLECTING.store(false, Ordering::Release);
                }
            }
            let _done = Done;
            let collected = crate::settings::load(&workspace_root, &repo_path)
                .and_then(|settings| Ok(musubi_jj::gc::collect_if_due(&repo_path, &settings)?));
            match collected {
                Ok(true) => tracing::info!("collected garbage in {}", repo_path.display()),
                Ok(false) => {}
                Err(err) => {
                    tracing::warn!("collecting garbage in {}: {err:#}", repo_path.display());
                }
            }
        });
    if let Err(err) = spawned {
        COLLECTING.store(false, Ordering::Release);
        tracing::warn!("starting gc: {err}");
    }
}

/// Tells the hub how a sync went, for `musubi top`, without waiting for its answer: a sync
/// that failed may have failed to reach it. The answer, when it comes, has the hive's name,
/// recorded for `musubi status` should the hive have been renamed, and the hub's release,
/// which any release can read, for this machine to upgrade to if it is newer.
fn report(
    connection: &Arc<Connection>,
    repo_path: &Path,
    hive: &HiveConfig,
    machine: &str,
    seq: u64,
    error: Option<&String>,
) {
    let request = HubWideRequest::Report {
        hive: HiveId::from(hive.hive),
        report: Report {
            machine: machine.to_owned(),
            seq,
            error: error.cloned(),
            version: RELEASE.to_owned(),
        },
    };
    let Ok(payload) = Envelope::encode(request) else {
        return;
    };
    // The connection, not just its transport, so that while the report waits, the daemon
    // shares it rather than connecting again.
    let connection = connection.clone();
    let (repo_path, hive) = (repo_path.to_owned(), hive.clone());
    tokio::spawn(async move {
        let subject = rpc_subject(HUB_TOKEN);
        match connection
            .transport
            .request(&subject, Bytes::from(payload), REPORT_TIMEOUT)
            .await
        {
            Ok(reply) => {
                if let Some(release) = release_of(&reply) {
                    crate::upgrade::consider(release);
                }
                if let Ok(HubWideReply::Reported { id, name }) = Envelope::decode(&reply)
                    && id == HiveId::from(hive.hive)
                {
                    hive.note_name(&repo_path, &name);
                }
            }
            Err(err) => tracing::debug!("could not report to the hub: {err}"),
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A missing watch leaves the timer running. A long first sync doesn't queue a
    /// separate fetch for each missed period.
    #[tokio::test(start_paused = true)]
    async fn polling_skips_missed_intervals() {
        let dir = musubi_testutil::tempdir();
        let mut watcher = watch_heads(dir.path());
        assert!(watcher.is_none());
        let mut poll = polling();
        poll.tick().await;
        tokio::time::advance(POLL_INTERVAL * 20).await;
        assert!(
            crate::watch::changed(watcher.as_mut())
                .now_or_never()
                .is_none()
        );
        poll.tick().await;
        assert!(poll.tick().now_or_never().is_none());
    }

    /// Every transition and gate decision, including carrying an application through the
    /// end of a command, as the Lean oracle gives it.
    #[cfg_attr(target_os = "illumos", ignore = "no Lean on illumos")]
    #[test]
    fn first_sync_conforms() {
        use serde_json::json;

        use crate::copy::conformance::oracle::Oracle;

        let stages = [
            Stage::Starting,
            Stage::Closed,
            Stage::Open,
            Stage::Applying,
            Stage::Applied,
            Stage::Stopping,
            Stage::Stopped,
        ];
        let events = [
            Event::Start,
            Event::Inherit,
            Event::Apply,
            Event::Close,
            Event::Stop,
            Event::Left,
            Event::Failed,
        ];
        let rows = stages.map(|stage| {
            let first = FirstSync::new("k", stage);
            let applied = first.applied();
            let may_apply = first.may_apply().is_ok();
            let next = events.map(|event| {
                let first = FirstSync::new("k", stage);
                assert_eq!(first.step(event), stage);
                format!("{:?}", *first.0.stage.borrow())
            });
            json!({
                "stage": format!("{stage:?}"),
                "applied": applied,
                "mayApply": may_apply,
                "next": next,
            })
        });
        let reply = Oracle::with(|oracle| oracle.call(&json!({"op": "firstSync"})));
        assert_eq!(reply, json!({"ok": true, "stages": rows}));
    }

    fn left(_: &str) -> anyhow::Result<()> {
        Ok(())
    }

    /// A `Cancel` that comes before its `Join` waits for the worker to start over, and then
    /// stops the sync; once stopped, nothing more of the hive's is applied.
    #[tokio::test]
    async fn a_cancel_before_its_join_waits_and_stops_it() {
        let first = FirstSync::starting("k");
        let stopping = tokio::spawn({
            let first = first.clone();
            async move { first.stop("asked", left).await }
        });
        tokio::task::yield_now().await;
        assert!(!stopping.is_finished());
        first.started(false);
        assert_eq!(stopping.await.unwrap(), Ok(Cancelled::Stopped));
        assert!(first.may_apply().is_err());
        assert!(!first.applied());
        // Stopping again says the same, and leaves again nothing.
        let never = |_: &str| -> anyhow::Result<()> { panic!("left twice") };
        assert_eq!(first.stop("asked", never).await, Ok(Cancelled::Stopped));
    }

    /// Once the sync has applied some of the hive's history, here or in the worker it
    /// replaced, it can't be stopped; nor once it has answered.
    #[tokio::test]
    async fn applying_or_answered_is_too_late_to_stop() {
        let never = |_: &str| -> anyhow::Result<()> { panic!("left") };
        let first = FirstSync::starting("k");
        first.started(false);
        first.may_apply().unwrap();
        assert!(first.applied());
        assert_eq!(first.stop("asked", never).await, Ok(Cancelled::TooLate));
        let carried = FirstSync::starting("k");
        carried.started(true);
        assert_eq!(carried.stop("asked", never).await, Ok(Cancelled::TooLate));
        let answered = FirstSync::starting("k");
        answered.started(false);
        answered.close();
        assert_eq!(answered.stop("asked", never).await, Ok(Cancelled::Answered));
        // Closed before the worker started over: it never opens.
        let closed = FirstSync::starting("k");
        closed.close();
        closed.started(false);
        assert_eq!(closed.stop("asked", never).await, Ok(Cancelled::Answered));
    }

    /// Queued callers share the result of trying to serve the copy. Excess requests and
    /// requests arriving during the attempt belong to a later attempt.
    #[tokio::test(start_paused = true)]
    async fn queued_sync_requests_share_a_bounded_attempt() {
        let (requests, receiver) = mpsc::unbounded_channel();
        let mut answers: Vec<_> = (0..=MAX_SYNC_WAITERS)
            .map(|_| {
                let (reply, answer) = oneshot::channel();
                requests.send(reply).unwrap();
                answer
            })
            .collect();
        let (reply, answer) = oneshot::channel();
        let mut late = Some(reply);
        answers.push(answer);
        let status = SharedStatus::new(Status::default());
        let mut attempts = 0;
        retrying(
            receiver,
            &status,
            || None,
            async |_, _| {
                attempts += 1;
                match attempts {
                    1 => anyhow::bail!("hub offline"),
                    2 => {
                        requests.send(late.take().unwrap()).unwrap();
                        anyhow::bail!("hub still offline");
                    }
                    3 => anyhow::bail!("hub unavailable"),
                    _ => Ok(()),
                }
            },
        )
        .await;

        for (index, mut answer) in answers.into_iter().enumerate() {
            let expected = match index {
                MAX_SYNC_WAITERS => "hub still offline",
                index if index < MAX_SYNC_WAITERS => "hub offline",
                _ => "hub unavailable",
            };
            assert_eq!(answer.try_recv().unwrap().unwrap_err().message, expected);
        }
    }

    /// A worker whose sync panics, as jj-lib does on some input, serves the copy again once it
    /// has backed off, rather than ending its thread and leaving the copy unserved; and
    /// the status says what the panic said. A sync that ends without failing ends the loop.
    #[tokio::test(start_paused = true)]
    async fn a_sync_that_panics_is_tried_again() {
        let (_requests, receiver) = mpsc::unbounded_channel();
        let status = SharedStatus::new(Status::default());
        let mut attempts = 0;
        let mut says = None;
        retrying(
            receiver,
            &status,
            || None,
            async |_, _| {
                attempts += 1;
                if attempts == 1 {
                    panic!("no luck");
                }
                says = status.snapshot().error;
                Ok(())
            },
        )
        .await;
        assert_eq!(attempts, 2);
        assert_eq!(says.as_deref(), Some("the sync panicked: no luck"));
    }

    /// The membership write succeeded. A later error dropping the entry cannot reopen the
    /// gate for a worker still importing a fetch.
    #[tokio::test]
    async fn a_failed_cleanup_after_leaving_keeps_the_gate_shut() {
        let first = FirstSync::starting("k");
        first.started(false);
        let stopped = first
            .stop("asked", |_| Err(anyhow::anyhow!("disk full").context(Left)))
            .await;
        assert_eq!(stopped, Ok(Cancelled::Stopped));
        assert!(first.may_apply().is_err());
        assert!(futures::poll!(std::pin::pin!(first.stopped())).is_ready());
    }

    /// A copy that can't leave its hive goes on syncing, and the stop says why.
    #[tokio::test]
    async fn a_copy_that_cant_leave_goes_on() {
        let first = FirstSync::starting("k");
        first.started(false);
        let mut exit = std::pin::pin!(first.stopped());
        let mut result = std::pin::pin!(first.settled());
        let stuck = |_: &str| -> anyhow::Result<()> {
            use futures::FutureExt as _;

            // A sync that reaches the gate during the write must wait to decide whether
            // to exit or retry. Neither path out of the worker may end it here.
            assert!(first.may_apply().is_err());
            assert!(exit.as_mut().now_or_never().is_none());
            assert!(result.as_mut().now_or_never().is_none());
            anyhow::bail!("stuck")
        };
        assert_eq!(first.stop("asked", stuck).await, Err("stuck".to_owned()));
        assert!(futures::poll!(&mut exit).is_pending());
        assert_eq!(result.await, Stage::Closed);
        assert!(first.may_apply().is_ok());
    }
}
