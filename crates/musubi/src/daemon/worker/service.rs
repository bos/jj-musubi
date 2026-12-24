//! What a worker actually sends after losing its push reply and missing every notification.
#![allow(clippy::unwrap_used)]

#[cfg(not(unix))]
use std::fs;

use musubi_sync::hub::HubAdapter;
use musubi_sync::remote::{REQUEST_TIMEOUT, RESENDS};
use musubi_sync::service::HubService;
use musubi_sync::wire::{HubRequest, WireRequest};
use musubi_transport::{MemoryNetwork, MemoryTransport, Subscription, Transport as _};
use serde_json::json;
use tokio::time::{Instant, timeout};

use super::*;
use crate::copy::conformance::oracle::Oracle;

#[cfg_attr(target_os = "illumos", ignore = "no Lean on illumos")]
#[test]
fn lost_push_replies_and_silent_watches_do_not_stop_polling() {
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
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains("1 passed"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let steps: serde_json::Value = serde_json::from_slice(&fs::read(trace).unwrap()).unwrap();
    let result = Oracle::query(&json!({"op": "worker", "steps": steps}));
    assert_eq!(result["valid"], true, "{steps}");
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
}

impl Hub {
    // No announcements. Handle every request, but lose the reply to the push
    // and to each resend. A retry needs a fresh poll to learn that it won.
    async fn attempt(&mut self, session: &mut Session<'_>, trigger: &str) -> (Flow, &'static str) {
        let attempt = session.sync_attempt(trigger);
        tokio::pin!(attempt);
        let mut first = None;
        loop {
            let request = tokio::select! {
                result = &mut attempt => return (result.unwrap(), first.unwrap_or("none")),
                request = self.requests.next() => request.unwrap(),
            };
            let (reply, _) = self
                .service
                .handle_bytes(&request.payload, self.server.max_payload())
                .unwrap();
            if let HubRequest::Protocol(message) = Envelope::decode(&request.payload).unwrap() {
                first.get_or_insert(if matches!(message, WireRequest::Fetch { .. }) {
                    "fetch"
                } else {
                    "other"
                });
                if matches!(message, WireRequest::Push { .. }) {
                    self.lost.push(Instant::now());
                    continue;
                }
            }
            self.server
                .publish(&request.reply.unwrap(), reply.into())
                .await
                .unwrap();
        }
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
    };
    let connection = Arc::new(crate::hub::request_tests::connection(&network, &path));
    let hubs = Hubs::new(tokio::runtime::Handle::current(), false);
    hubs.remember(&hive.hub, &connection);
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
