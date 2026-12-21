//! The daemon's control server and registry of copy workers.
//!
//! The registry owns registration and shutdown order; each `Worker` owns its thread and
//! command channel. This server does not read or mutate a worker's internal synchronization.

use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;
use std::time::Duration;

use musubi_sync::progress::Activity;

use super::connections::Hubs;
use super::worker::FirstSync;
use super::worker::Worker;
use super::worker::leave_unsynced;
use crate::config::Settings;
use crate::config::UserState;
use crate::control;
use crate::control::Abandoned;
use crate::control::Request;
use crate::control::Response;
use crate::control::Summary;
use crate::control::SyncResult;
use crate::socket::Socket;
use crate::watch::Watcher;

/// The copies being served, by machine key, and the connections to hubs they share.
struct Supervisor {
    repos: Mutex<HashMap<String, Worker>>,
    handoffs: Mutex<HashMap<String, Arc<tokio::sync::Mutex<()>>>>,
    /// The first syncs commands asked for, by the token each `Join` names, which its `Cancel`
    /// names too. Kept, closed, once answered: a `Cancel` that comes late finds it so.
    first_syncs: Mutex<HashMap<String, FirstSync>>,
    hubs: Arc<Hubs>,
}

enum Replacement {
    Serve(FirstSync),
    Stop,
    StopIfUnregistered,
}

impl Supervisor {
    fn new(hubs: Hubs) -> Self {
        Self {
            repos: Mutex::default(),
            handoffs: Mutex::default(),
            first_syncs: Mutex::default(),
            hubs: Arc::new(hubs),
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, HashMap<String, Worker>> {
        self.repos.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Only one command at a time may take out a worker and install its successor.
    /// Another copy needn't wait for this one's thread to finish a long import.
    async fn handoff(&self, key: &str) -> tokio::sync::OwnedMutexGuard<()> {
        let lock = {
            let mut locks = self.handoffs.lock().unwrap_or_else(PoisonError::into_inner);
            locks.retain(|_, lock| Arc::strong_count(lock) > 1);
            locks.entry(key.to_owned()).or_default().clone()
        };
        lock.lock_owned().await
    }

    /// The first sync of `key`'s copy that the `Join` of `token` asks for, whichever of it and
    /// its `Cancel` comes first.
    fn first_sync(&self, key: &str, token: String) -> FirstSync {
        self.first_syncs
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .entry(token)
            .or_insert_with(|| FirstSync::starting(key))
            .clone()
    }

    async fn sync(&self, key: &str) -> SyncResult {
        let result = self
            .lock()
            .get(key)
            .ok_or_else(|| "the daemon does not serve this repository".to_owned())?
            .request_sync()?;
        result
            .await
            .unwrap_or_else(|_| Err("the repository's thread stopped".to_owned().into()))
    }

    /// Stops the previous worker, if any, and starts its replacement if requested.
    /// Keep the handoff until the new worker is visible. Otherwise a concurrent Join
    /// could see an empty slot and allow cancellation after history was applied.
    async fn replace(&self, key: &str, next: Replacement) -> bool {
        let _handoff = self.handoff(key).await;
        // A rejoin may have installed a new worker since cleanup noticed this entry
        // was gone. Check again under the same lock that protects replacement.
        if matches!(next, Replacement::StopIfUnregistered)
            && !UserState::load().is_ok_and(|state| state.entry(key).is_none())
        {
            return false;
        }
        let previous = self.lock().remove(key);
        let removed = previous.is_some();
        let applied = match previous {
            Some(served) => served.stop().await,
            None => false,
        };
        if let Replacement::Serve(first) = next {
            first.started(applied);
            let worker = Worker::start(key.to_owned(), self.hubs.clone(), first);
            self.lock().insert(key.to_owned(), worker);
        }
        removed
    }

    async fn stop_all(&self) {
        let keys: Vec<String> = self.lock().keys().cloned().collect();
        for key in keys {
            self.replace(&key, Replacement::Stop).await;
        }
    }

    /// What `key`'s sync is doing, if the daemon serves it.
    fn progress(&self, key: &str) -> Option<Activity> {
        self.lock().get(key).map(|served| served.progress())
    }

    fn summary(&self, key: Option<String>) -> Summary {
        let mut summary = Summary::default();
        for (name, worker) in self.lock().iter() {
            if !worker.is_finished() {
                summary.served += 1;
                if key.as_ref() == Some(name) {
                    summary.repo = Some(Box::new(worker.report()));
                }
            }
        }
        summary
    }
}

#[derive(Clone)]
struct Daemon {
    supervisor: Arc<Supervisor>,
    stop: Arc<tokio::sync::Notify>,
}

impl Daemon {
    /// Does what a command asks, given when it has gone away. (Each [`Request`] is
    /// documented where it is defined.)
    async fn answer(self, request: Request, abandoned: Abandoned) -> Response {
        match request {
            Request::Version => Response::Version(control::VERSION.to_owned()),
            Request::Add { key } => Response::Add(self.add(key).await),
            Request::Join { key, token } => Response::Join(self.join(key, token, abandoned).await),
            Request::Cancel { key, token } => Response::Cancel(
                self.supervisor
                    .first_sync(&key, token)
                    .stop("the command waiting on it was interrupted", leave_unsynced)
                    .await,
            ),
            Request::Remove { key } => {
                // A deadline must not release the handoff while the thread still runs.
                tokio::spawn(async move {
                    if self.supervisor.replace(&key, Replacement::Stop).await {
                        tracing::info!("stopped serving {key}");
                    }
                })
                .await
                .ok();
                Response::Remove(Ok(()))
            }
            Request::Sync { key } => Response::Sync(self.supervisor.sync(&key).await),
            Request::Progress { key } => Response::Progress(self.supervisor.progress(&key)),
            Request::Status => Response::Status(
                self.supervisor
                    .lock()
                    .iter()
                    .filter(|(_, worker)| !worker.is_finished())
                    .map(|(key, worker)| (key.clone(), worker.status()))
                    .collect(),
            ),
            Request::Summary { key } => Response::Summary(self.supervisor.summary(key)),
            Request::Stop => {
                tracing::info!("asked to stop");
                self.stop.notify_one();
                Response::Stop
            }
        }
    }

    /// [`Request::Join`]: as `add`, stopping the first sync if its command goes away first.
    async fn join(&self, key: String, token: String, abandoned: Abandoned) -> SyncResult {
        /// Lets no command stop the first sync once this ends: answered, or dropped, as when
        /// the request's deadline passes. One that has stopped it already, has.
        struct Closing(FirstSync);
        impl Drop for Closing {
            fn drop(&mut self) {
                self.0.close();
            }
        }
        // Known before the restart, so that a `Cancel` meanwhile waits for it.
        let first = self.supervisor.first_sync(&key, token);
        let _closing = Closing(first.clone());
        let restart = self.clone().restart(key.clone(), first.clone());
        match wait_for_join(restart, self.supervisor.sync(&key), abandoned).await {
            Some(answer) => answer,
            None => {
                first
                    .stop("the command waiting on it went away", leave_unsynced)
                    .await
                    .ok();
                Err("the command went away".to_owned().into())
            }
        }
    }

    async fn add(&self, key: String) -> SyncResult {
        let restart = self.clone().restart(key.clone(), FirstSync::closed(&key));
        tokio::spawn(restart).await.ok();
        self.supervisor.sync(&key).await
    }

    /// Starts serving the copy with its current entry. Both callers spawn this as a separate
    /// task so cancellation cannot strand the copy between stopping and starting.
    async fn restart(self, restart: String, first: FirstSync) {
        tracing::info!("serving {restart} from now on");
        let supervisor = self.supervisor;
        supervisor
            .replace(&restart, Replacement::Serve(first))
            .await;
        // An entry at the same path may have lost its place to this copy.
        let Ok(state) = UserState::load() else { return };
        let stale: Vec<_> = supervisor
            .lock()
            .keys()
            .filter(|key| **key != restart && state.entry(key).is_none())
            .cloned()
            .collect();
        for key in stale {
            supervisor
                .replace(&key, Replacement::StopIfUnregistered)
                .await;
        }
    }
}

/// Start the task before polling either branch. An already disconnected client can win
/// the select before the sync is polled even once, and stopping needs the restart to finish.
async fn wait_for_join<T>(
    restart: impl Future<Output = ()> + Send + 'static,
    sync: impl Future<Output = T>,
    abandoned: Abandoned,
) -> Option<T> {
    let restarting = tokio::spawn(restart);
    tokio::select! {
        biased;
        () = abandoned => None,
        answer = async {
            restarting.await.ok();
            sync.await
        } => Some(answer),
    }
}

/// Whether copies open another connection for a large transfer: unless
/// `musubi.daemon.connections` says `one`.
fn own_connections() -> bool {
    let setting = match Settings::load() {
        Ok(settings) => settings.daemon_connections,
        Err(err) => {
            tracing::warn!(
                "couldn't read musubi.daemon.connections ({err:#}); taking it for as-needed"
            );
            None
        }
    };
    match setting.as_deref() {
        None | Some("as-needed") => true,
        Some("one") => false,
        Some(other) => {
            tracing::warn!(
                "musubi.daemon.connections is {other:?}, neither `one` nor `as-needed`; taking \
                 it for as-needed"
            );
            true
        }
    }
}

/// How long the daemon leaves between listening again on its socket and the next time, so
/// that whatever goes on deleting it, as a cleaner still running, doesn't keep it busy.
const RELISTEN_GAP: Duration = Duration::from_secs(1);

/// Watches for the daemon's socket going, where the system can say: a named pipe can't be
/// deleted. Without a watch, the daemon still looks every few seconds.
fn watch_socket(socket: &Socket) -> Option<Watcher> {
    let Socket::Path(path) = socket else {
        return None;
    };
    Watcher::removal(path)
        .inspect_err(|err| {
            tracing::debug!(
                "not watching for {socket} to go, only looking every few seconds: {err:#}"
            );
        })
        .ok()
}

/// Waits until it is time for the daemon to look at its lock file and socket: at `check`'s
/// next tick, once `gone` reports the socket gone, or at `soon`.
async fn look(
    check: &mut tokio::time::Interval,
    gone: Option<&mut Watcher>,
    soon: Option<tokio::time::Instant>,
) {
    let soon = async {
        match soon {
            Some(at) => tokio::time::sleep_until(at).await,
            None => std::future::pending().await,
        }
    };
    tokio::select! {
        _ = check.tick() => {}
        () = crate::watch::changed(gone) => {}
        () = soon => {}
    }
}

/// Serves until stopped. Returns the binary to start again from, if an upgrade installed it.
pub(super) async fn listen(
    socket: &Socket,
    lock_path: &Path,
) -> anyhow::Result<Option<&'static Path>> {
    let copies = UserState::load()?.copies;
    let mut listener = socket.listen()?;
    // Before reading what is bound, so that a deletion in between is news.
    let mut gone = watch_socket(socket);
    let mut bound = socket.file();
    let daemon = Daemon {
        supervisor: Arc::new(Supervisor::new(Hubs::new(
            tokio::runtime::Handle::current(),
            own_connections(),
        ))),
        stop: Arc::new(tokio::sync::Notify::new()),
    };
    let requests = control::service({
        let daemon = daemon.clone();
        move |request, abandoned| daemon.clone().answer(request, abandoned)
    })
    .await?;
    for entry in copies {
        let first = FirstSync::closed(&entry.key);
        daemon
            .supervisor
            .replace(&entry.key, Replacement::Serve(first))
            .await;
    }
    tracing::info!("listening on {socket}");
    // A daemon whose lock file was deleted, as by cleaning up its directory, has nothing to
    // stop a second one starting, and no business running on. One whose socket was deleted,
    // as temp cleaners do, can't be reached, so it listens again; but one whose socket
    // another process has taken leaves it be. It looks every few seconds, and at once when
    // its socket's directory reports the socket gone, so that a command run just after
    // doesn't wait for the next look; but it listens again at most once in `RELISTEN_GAP`.
    // A named pipe has no file to go, and lasts as long as its listener.
    let mut check = tokio::time::interval(Duration::from_secs(5));
    let path = matches!(socket, Socket::Path(_));
    // Gone before what was bound was read, and so before the watch saw it go.
    let mut soon = (path && bound.is_none()).then(tokio::time::Instant::now);
    // When the daemon may next listen again.
    let mut allowed: Option<tokio::time::Instant> = None;
    let mut upgraded = None;
    loop {
        tokio::select! {
            stream = crate::socket::accept(&listener) => {
                tokio::spawn(control::serve(requests.clone(), stream));
            }
            () = daemon.stop.notified() => break,
            exe = crate::upgrade::installed() => {
                upgraded = Some(exe);
                break;
            }
            () = crate::hub::interrupted() => break,
            () = look(&mut check, gone.as_mut(), soon) => {
                soon = None;
                if !lock_path.exists() {
                    tracing::warn!("{} is gone; stopping", lock_path.display());
                    break;
                }
                match socket.file() {
                    // Before `bound`, which is none if the socket went before it was read.
                    None if path => {
                        let now = tokio::time::Instant::now();
                        if let Some(next) = allowed.filter(|&next| next > now) {
                            soon = Some(next);
                            continue;
                        }
                        allowed = Some(now + RELISTEN_GAP);
                        tracing::warn!("{socket} is gone; listening there again");
                        match socket.listen() {
                            Ok(again) => {
                                listener = again;
                                // The watch ends only with the directory, which takes the
                                // socket with it, so that the daemon comes here: re-armed
                                // here, then, it covers the directory as made again. Before
                                // reading what is bound, so that a deletion in between is
                                // news.
                                gone = watch_socket(socket);
                                bound = socket.file();
                                if bound.is_none() {
                                    soon = allowed;
                                }
                            }
                            Err(err) => {
                                tracing::error!("{err:#}; stopping");
                                break;
                            }
                        }
                    }
                    now if now == bound => {}
                    // A file, since a pipe has none, which is never gone.
                    _ => {
                        tracing::warn!("{socket} is another process's now; stopping");
                        bound = None;
                        break;
                    }
                }
            }
        }
    }
    daemon.supervisor.stop_all().await;
    // Unless another process has put its own in its place.
    if bound.is_some()
        && socket.file() == bound
        && let Socket::Path(path) = socket
    {
        fs::remove_file(path).ok();
    }
    tracing::info!("stopped");
    Ok(upgraded)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::control::Cancelled;

    /// During the gap between workers a join and a removal must both wait.
    #[tokio::test]
    async fn a_handoff_blocks_only_commands_replacing_the_same_worker() {
        let supervisor = Supervisor::new(Hubs::new(tokio::runtime::Handle::current(), false));
        let _handoff = supervisor.handoff("k").await;
        let first = FirstSync::starting("k");
        let mut join = std::pin::pin!(supervisor.replace("k", Replacement::Serve(first)));
        let mut remove = std::pin::pin!(supervisor.replace("k", Replacement::Stop));
        let mut cleanup = std::pin::pin!(supervisor.replace("k", Replacement::StopIfUnregistered));
        assert!(futures::poll!(&mut cleanup).is_pending());
        assert!(futures::poll!(&mut join).is_pending());
        assert!(futures::poll!(&mut remove).is_pending());
        assert!(!supervisor.replace("other", Replacement::Stop).await);
    }

    /// The client has already gone by the first poll. The restart must still release the
    /// command waiting to stop the sync. The deadline is on Tokio's paused clock.
    #[tokio::test(start_paused = true)]
    async fn an_abandoned_join_still_restarts() {
        let first = FirstSync::starting("k");
        let starting = first.clone();
        let answer = wait_for_join(
            async move { starting.started(false) },
            std::future::pending::<()>(),
            Box::pin(std::future::ready(())),
        )
        .await;
        assert!(answer.is_none());
        let stopped = tokio::time::timeout(Duration::from_secs(1), first.stop("gone", |_| Ok(())))
            .await
            .expect("the restart was never started");
        assert_eq!(stopped, Ok(Cancelled::Stopped));
    }
}
