//! Polls, retries and command replies under lost push replies and delayed notifications.
#![allow(clippy::unwrap_used)]

#[cfg(not(unix))]
use std::fs;

use musubi_sync::hub::HubAdapter;
use musubi_sync::remote::{REQUEST_TIMEOUT, RESENDS};
use musubi_sync::service::HubService;
use musubi_sync::wire::{HubReply, HubRequest, WireRequest};
use musubi_transport::{MemoryNetwork, MemoryTransport, Message, Subscription, Transport as _};
use serde_json::json;
use tokio::time::{Instant, timeout};

use super::*;
use crate::copy::conformance::oracle::Oracle;

#[cfg_attr(target_os = "illumos", ignore = "no Lean on illumos")]
#[test]
fn lost_push_replies_and_silent_watches_do_not_stop_polling() {
    run_worker("trace");
}

#[test]
fn the_serving_loop_recovers_under_command_and_notification_load() {
    run_worker("loop");
}

fn run_worker(case: &str) {
    // Session::open reads jj's configuration and musubi's registry from the environment.
    let env = musubi_testutil::TestEnv::new();
    let repo = env.init_repo("laptop");
    let trace = env.root().join("worker.json");
    let output = repo
        .program(&std::env::current_exe().unwrap())
        .args([
            "--exact",
            "daemon::worker::service::worker_process",
            "--ignored",
            "--nocapture",
        ])
        .env("MUSUBI_WORKER_TRACE", &trace)
        .env("MUSUBI_WORKER_CASE", case)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains("1 passed"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    if case == "trace" {
        let steps: serde_json::Value = serde_json::from_slice(&fs::read(trace).unwrap()).unwrap();
        let result = Oracle::query(&json!({"op": "worker", "steps": steps}));
        assert_eq!(result["valid"], true, "{steps}");
    }
}

fn phase(flow: &Flow) -> &'static str {
    match flow {
        Flow::Wait => "wait",
        Flow::Sync(_) => "sync",
        Flow::Done => panic!("worker stopped"),
    }
}

enum Turn {
    Initial,
    Retry,
    CatchUp,
    Quiet,
    FullBatch,
    Remaining,
}

struct Hub {
    server: MemoryTransport,
    requests: Subscription,
    service: HubService,
    lost: Vec<Instant>,
    notice: Option<HeadNotice>,
}

impl Hub {
    // Save the announcement for the caller to deliver or withhold. Lose the reply
    // to the push and each resend. A retry needs a fresh poll to learn that it won.
    async fn answer(&mut self, request: Message) -> Option<&'static str> {
        let (reply, notice) = self
            .service
            .handle_bytes(&request.payload, self.server.max_payload())
            .unwrap();
        if let Some(notice) = notice {
            assert!(self.notice.replace(notice).is_none());
        }
        let kind = match Envelope::decode(&request.payload).unwrap() {
            HubRequest::Protocol(WireRequest::Fetch { .. }) => Some("fetch"),
            HubRequest::Protocol(WireRequest::Push { .. }) => {
                self.lost.push(Instant::now());
                return Some("other");
            }
            HubRequest::Protocol(_) | HubRequest::Indirect { .. } => Some("other"),
            _ => None,
        };
        self.server
            .publish(&request.reply.unwrap(), reply.into())
            .await
            .unwrap();
        kind
    }

    async fn attempt(&mut self, session: &mut Session<'_>, trigger: &str) -> (Flow, &'static str) {
        let attempt = session.sync_attempt(trigger);
        tokio::pin!(attempt);
        let mut first = None;
        loop {
            let request = tokio::select! {
                result = &mut attempt => return (result.unwrap(), first.unwrap_or("none")),
                request = self.requests.next() => request.unwrap(),
            };
            let kind = self.answer(request).await;
            first = first.or(kind);
        }
    }

    async fn fetch(&mut self) {
        let request = self.requests.next().await.unwrap();
        assert_eq!(self.answer(request).await, Some("fetch"));
    }
}

#[tokio::test(start_paused = true)]
#[ignore = "run by the worker test in an isolated jj and musubi environment"]
async fn worker_process() -> anyhow::Result<()> {
    use Turn::{CatchUp, FullBatch, Initial, Quiet, Remaining, Retry};

    let trace = std::env::var_os("MUSUBI_WORKER_TRACE").unwrap();
    let located = Located::find(&std::env::current_dir()?)?;
    let joined = copy::conformance::detach::join_first(&located);
    let key = copy::Found::read(&located.repo_path)?.key.unwrap();
    let hive = HiveConfig::load(&located.repo_path)?.unwrap();
    let dir = musubi_testutil::tempdir();
    let path = dir.path().join("hub");
    let hub = HubAdapter::init(&path, joined.hive.backend)?;
    let service = HubService::new(hub, &path)?;
    let network = MemoryNetwork::new(0, 1 << 20);
    let server = network.connect();
    let requests = server.subscribe(&hive.rpc_subject()).await?;
    let mut hub = Hub {
        server,
        requests,
        service,
        lost: vec![],
        notice: None,
    };
    let connection = Arc::new(crate::hub::request_tests::connection(&network, &path));
    let hubs = Hubs::new(tokio::runtime::Handle::current(), false);
    hubs.remember(&hive.hub, &connection);
    match std::env::var("MUSUBI_WORKER_CASE")?.as_str() {
        "loop" => return run_loop(&key, &located, &hive, &hubs, &mut hub).await,
        "trace" => {}
        other => panic!("unknown worker test {other}"),
    }
    let (commands, mut rx) = mpsc::unbounded_channel();
    let mut waiting = vec![];
    let status = SharedStatus::new(Status::default());
    let mut session = Session::open(
        &key,
        &mut rx,
        &status,
        &Progress::default(),
        &mut waiting,
        &hubs,
        &FirstSync::closed(&key),
    )
    .await?
    .expect("copy is registered");

    let mut answers = vec![];
    let mut steps = vec![];
    let mut next = Flow::Wait;
    for turn in [Initial, Retry, CatchUp, Quiet, FullBatch, Remaining] {
        // After the timer-only attempts, keep the command channel ready for
        // two batches. Serving busy callers must still fetch the hub's head.
        if matches!(turn, FullBatch) {
            for _ in 0..=MAX_SYNC_WAITERS {
                let (tx, rx) = oneshot::channel();
                commands.send(tx).unwrap();
                answers.push(rx);
            }
        }
        if matches!(next, Flow::Wait) {
            session.watcher = None;
            session.moves = None;
            let before = phase(&next);
            let start = Instant::now();
            if matches!(turn, Quiet) {
                // A spurious move part way through the interval must leave the
                // original poll deadline intact, even with no subsequent events.
                tokio::time::advance(POLL_INTERVAL / 2).await;
                session.moves = Some(Watcher::ready());
                next = session.next_trigger().now_or_never().unwrap().unwrap();
                assert!(hub.requests.next().now_or_never().is_none());
                steps.push(json!({
                    "before": before, "event": "spurious", "after": phase(&next), "first": "none"
                }));
                assert!(matches!(next, Flow::Wait));
            }
            next = timeout(
                POLL_INTERVAL + Duration::from_secs(1),
                session.next_trigger(),
            )
            .await??;
            if matches!(turn, Quiet) {
                assert!(start.elapsed() > POLL_INTERVAL / 2);
                assert!(start.elapsed() <= POLL_INTERVAL + Duration::from_secs(1));
            } else if matches!(turn, CatchUp | FullBatch | Remaining) {
                assert_eq!(start.elapsed(), Duration::ZERO);
                match turn {
                    FullBatch => assert_eq!(session.waiting.len(), MAX_SYNC_WAITERS),
                    Remaining => assert_eq!(session.waiting.len(), 1),
                    _ => {}
                }
            }
            assert!(hub.requests.next().now_or_never().is_none());
            steps.push(json!({
                "before": before, "event": "trigger", "after": phase(&next), "first": "none"
            }));
        }
        let before = phase(&next);
        let Flow::Sync(trigger) = next else {
            panic!("no attempt after a wakeup")
        };
        let (flow, first) = timeout(
            REQUEST_TIMEOUT * (RESENDS + 2),
            hub.attempt(&mut session, &trigger),
        )
        .await?;
        next = flow;
        let observed = status.snapshot();
        assert_eq!(
            observed.error.is_some(),
            matches!(turn, Initial),
            "{:?}",
            observed.error
        );
        if matches!(turn, Initial) {
            assert_eq!(hub.service.hub().store().head().0, 1);
            assert!(
                hub.lost.last().unwrap().elapsed() >= REQUEST_TIMEOUT + Duration::from_millis(500)
            );
        } else {
            assert_eq!(observed.known_seq, Some(1));
            assert_eq!(
                &session.driver.known().head,
                hub.service.hub().store().head().1
            );
        }
        let event = if observed.error.is_some() {
            "retry"
        } else {
            "success"
        };
        steps.push(json!({
            "before": before, "event": event, "after": phase(&next), "first": first
        }));
    }
    assert_eq!(hub.lost.len(), RESENDS as usize + 1);
    assert_eq!(hub.service.hub().store().head().0, 1);
    for mut answer in answers {
        assert_eq!(answer.try_recv().unwrap().unwrap().seq, 1);
    }
    fs::write(trace, serde_json::to_vec(&steps)?)?;
    Ok(())
}

fn ask(commands: &mpsc::UnboundedSender<SyncReply>) -> oneshot::Receiver<SyncResult> {
    let (reply, answer) = oneshot::channel();
    commands.send(reply).unwrap();
    answer
}

/// Run the production loop, including deciding what to do with each returned Flow.
/// Only the peer and the callers drive the schedule. Neither can inspect the session.
async fn run_loop(
    key: &str,
    located: &Located,
    hive: &HiveConfig,
    hubs: &Hubs,
    hub: &mut Hub,
) -> anyhow::Result<()> {
    let (commands, rx) = mpsc::unbounded_channel();
    let (moves, events) = mpsc::channel(1);
    let status = SharedStatus::new(Status::default());
    let progress = Progress::default();
    let first = FirstSync::closed(key);
    let worker = crate::watch::MOVES_ONLY.scope(
        std::cell::Cell::new(Some(events)),
        serve_retrying(key, rx, &status, &progress, hubs, &first),
    );
    tokio::pin!(worker);
    let schedule = async {
        // Ask while the first sync is in flight. The hub accepts the push but all
        // replies are lost. This caller belongs to the next attempt and wakes it
        // without waiting through backoff. No head announcement has arrived.
        hub.fetch().await;
        let late = ask(&commands);
        for _ in 0..=RESENDS {
            let push = hub.requests.next().await.unwrap();
            assert_eq!(hub.answer(push).await, Some("other"));
        }
        assert_eq!(hub.lost.len(), RESENDS as usize + 1);
        assert_eq!(hub.service.hub().store().head().0, 1);
        hub.fetch().await;
        assert!(hub.lost.last().unwrap().elapsed() < REQUEST_TIMEOUT + Duration::from_millis(500));
        assert_eq!(late.await?.unwrap().seq, 1);

        // The timer is overdue after all those timeouts. Fail its fetch promptly.
        // With all other triggers silent, retry must drive a new attempt itself.
        let catch_up = hub.requests.next().await.unwrap();
        assert!(matches!(
            Envelope::decode(&catch_up.payload)?,
            HubRequest::Protocol(WireRequest::Fetch { .. })
        ));
        let error = Envelope::encode(HubReply::Error("temporarily unavailable".to_owned()))?;
        let failed = Instant::now();
        hub.server
            .publish(&catch_up.reply.unwrap(), error.into())
            .await?;
        timeout(Duration::from_secs(1), hub.fetch()).await?;
        assert!(failed.elapsed() >= Duration::from_millis(500));

        // Each spurious move has to be consumed before the next one. None should
        // trigger a sync or postpone the original timer.
        for _ in 0..8 {
            tokio::time::advance(POLL_INTERVAL / 16).await;
            moves.send(()).await.unwrap();
            drop(moves.reserve().await.unwrap());
        }
        assert!(hub.requests.next().now_or_never().is_none());
        hub.fetch().await;
        assert!(failed.elapsed() <= POLL_INTERVAL + Duration::from_secs(1));

        // First show that an announcement by itself wakes the worker. Then race
        // duplicates against more callers than one attempt can serve. Either
        // ready branch may win the select, and duplicate notices may coalesce.
        let notice = Envelope::encode(hub.notice.take().unwrap())?;
        hub.server
            .publish(&hive.head_subject(), notice.clone().into())
            .await?;
        timeout(Duration::from_secs(1), hub.fetch()).await?;
        for _ in 0..6 {
            hub.server
                .publish(&hive.head_subject(), notice.clone().into())
                .await?;
        }
        let batch = (0..MAX_SYNC_WAITERS)
            .map(|_| ask(&commands))
            .collect::<Vec<_>>();
        let mut overflow = ask(&commands);
        let busy = Instant::now();
        hub.fetch().await;
        for answer in batch {
            assert_eq!(answer.await?.unwrap().seq, 1);
        }
        assert!(matches!(
            overflow.try_recv(),
            Err(oneshot::error::TryRecvError::Empty)
        ));
        hub.fetch().await;
        assert_eq!(overflow.await?.unwrap().seq, 1);
        assert_eq!(busy.elapsed(), Duration::ZERO);
        // Drain the remaining notices and stop before another timer tick.
        let mut extra = 0;
        while timeout(Duration::from_millis(1), hub.fetch()).await.is_ok() {
            extra += 1;
            assert!(extra <= 6);
        }

        // A missing membership record suspends this session. Once the copy is
        // back, the outer retry loop must reopen it even without a new request.
        let record = HiveConfig::path(&located.repo_path);
        let hidden = record.with_extension("hidden");
        assert!(!moves.is_closed());
        fs::rename(&record, &hidden)?;
        assert!(
            ask(&commands)
                .await?
                .unwrap_err()
                .message
                .contains("suspended")
        );
        assert!(moves.is_closed(), "suspended session kept its move watch");
        fs::rename(hidden, record)?;
        let suspended = Instant::now();
        timeout(Duration::from_secs(2), hub.fetch()).await?;
        assert!(suspended.elapsed() >= Duration::from_secs(1));
        let final_answer = ask(&commands);
        hub.fetch().await;
        assert_eq!(final_answer.await?.unwrap().seq, 1);
        assert_eq!(hub.service.hub().store().head().0, 1);
        anyhow::Ok(())
    };
    tokio::select! {
        () = &mut worker => panic!("worker stopped while the copy was still registered"),
        result = timeout(REQUEST_TIMEOUT * (RESENDS + 2), schedule) => result??,
    }
    drop(commands);
    timeout(Duration::from_secs(1), worker).await?;
    Ok(())
}
