//! What the protocol tests never send: malformed requests and replies, and a link that dies
//! or stalls partway through a sync (docs/internals/testing.md, "Faults").
//!
//! The protocol tests deliver well-formed messages, and lose, duplicate, or delay whole ones.
//! Here the hub takes requests no honest node sends, built from a real session's: cut short,
//! corrupted, spliced, pointing at the wrong blobs, from another version. A node takes
//! replies no honest hub sends, made the same way. And a real node's link fails partway
//! through a sync, as when the wifi goes off or a laptop's lid closes, while the hub hears
//! such requests and another machine carries on.

#![allow(clippy::unwrap_used)]

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt;
use std::fmt::Debug;
use std::fmt::Write as _;
use std::path::Path;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::OnceLock;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
use std::time::Duration;
use std::time::SystemTime;

use bytes::Bytes;
use hegel::TestCase;
use hegel::generators as gs;
use hegel::generators::Generator as _;
use jj_lib::backend::CommitId;
use jj_lib::object_id::ObjectId as _;
use musubi_core::hub::HubStorage as _;
use musubi_core::hub::PushCheck;
use musubi_core::message::Head;
use musubi_core::message::HeadKind;
use musubi_core::message::Reply;
use musubi_core::message::Request;
use musubi_jj::node::NodeRepo;
use musubi_jj::objects::Backend;
use musubi_jj::op_id::CanonicalOp;
use musubi_sync::Attachment;
use musubi_sync::OpId;
use musubi_sync::blobs::BlobId;
use musubi_sync::driver::NodeDriver;
use musubi_sync::hub::HubAdapter;
use musubi_sync::remote::REQUEST_TIMEOUT;
use musubi_sync::remote::RESENDS;
use musubi_sync::remote::RemoteHub;
use musubi_sync::remote::WINDOW;
use musubi_sync::service::HubService;
use musubi_sync::wire::Envelope;
use musubi_sync::wire::HubReply;
use musubi_sync::wire::HubRequest;
use musubi_sync::wire::HubWideReply;
use musubi_sync::wire::HubWideRequest;
use musubi_sync::wire::WireAttachment;
use musubi_sync::wire::WireReply;
use musubi_sync::wire::WireRequest;
use musubi_sync::wire::chunk_size;
use musubi_sync::wire::fit_error;
use musubi_sync::wire::map_reply;
use musubi_sync::wire::map_request;
use musubi_testutil::TestEnv;
use musubi_testutil::TestRepo;
use musubi_testutil::copy_tree;
use musubi_transport::MemoryNetwork;
use musubi_transport::Subscription;
use musubi_transport::Transport;
use musubi_transport::TransportError;

use crate::serve::serve_hive;

const RPC: &str = "musubi.test.rpc";
const HEAD: &str = "musubi.test.head";

/// Small, so that bundles travel as blobs of several chunks, more than a window of them.
const MAX_PAYLOAD: usize = 4096;

const TIMEOUT: Duration = Duration::from_secs(10);

/// How many requests a node may send once its link works. A sync here takes a few dozen; a
/// node that keeps sending without getting anywhere runs past this.
const RUNAWAY: usize = 2000;

/// The hub answers every request without panicking, with a reply that fits the transport,
/// its head only ever moves forward to an operation whose closure it has, and afterwards it
/// still answers a fetch from the root, which reads everything up to its head.
#[hegel::test(profile = "slow-cases", test_cases = 50)]
fn hub_survives_malformed_requests(tc: TestCase) {
    let session = session();
    let dir = musubi_testutil::tempdir();
    // Partway through a real session: blobs half uploaded, the head moved or not.
    let replayed = tc.draw(gs::integers::<usize>().max_value(session.seen.requests.len()));
    let mut hub = session.hub_after(replayed, &dir.path().join("hub"));
    let rounds = tc.draw(gs::integers::<usize>().min_value(1).max_value(6));
    for _ in 0..rounds {
        let heads = heads(&hub, session);
        for request in malformed(&tc, &session.seen, &heads) {
            let before = hub.hub().head();
            let reply = match hub.handle_bytes(&request, MAX_PAYLOAD) {
                Ok((reply, _)) => reply,
                // As `serve_hive` and the hub's server answer an error.
                Err(err) => {
                    let error = fit_error(format!("{err:#}"), MAX_PAYLOAD);
                    Envelope::encode(HubReply::Error(error)).unwrap()
                }
            };
            assert!(reply.len() <= MAX_PAYLOAD, "a {}-byte reply", reply.len());
            Envelope::<HubReply>::decode(&reply).unwrap();
            check_head(&hub, &before);
        }
    }
    // Nothing it stored on the way keeps it from reading everything up to its head.
    let root = hub
        .hub()
        .store()
        .canonical()
        .root_operation_id()
        .0
        .to_bytes();
    let fetch = encode(HubRequest::Protocol(Request::Fetch {
        base: root,
        haves: WireAttachment::None,
    }));
    let (reply, _) = hub.handle_bytes(&fetch, MAX_PAYLOAD).unwrap();
    match Envelope::<HubReply>::decode(&reply).unwrap() {
        HubReply::Protocol(Reply::Fetched { head, .. }) => {
            assert_eq!(head, hub.hub().head().head.to_bytes());
        }
        HubReply::Indirect { .. } => {}
        other => panic!("a fetch from scratch got {other:?}"),
    }
}

/// A call whose link fails partway, in any of the ways a link fails, gets the reply it
/// would have had once the link is back and the call is made again, without sending
/// requests forever, while the hub hears malformed requests made from what the node sent.
/// Each case is one call of the session: a push and its uploads, or a fetch and its
/// downloads, from the hub's state just before it. A malformed push can still be a valid
/// one, though, and move the head; then the call need only succeed.
#[hegel::test(profile = "slow-cases", test_cases = 50)]
fn calls_finish_once_the_link_is_back(tc: TestCase) {
    let session = session();
    let call = pick(&tc, "call", &session.calls);
    let at = tc.draw(gs::integers::<usize>().max_value(call.requests));
    let fault = link_fault(&tc);
    run_local(async {
        let served = Served::new(session, call, MAX_PAYLOAD).await;
        let link = served.link(Some((at, fault)));
        let remote = served.remote(link.clone(), TIMEOUT);
        let blobs = &served.blobs;
        let mut reply = remote.call(call.request(&session.seen, blobs)).await;
        link.check_progress();
        let mut moved = false;
        if reply.is_err() {
            let seen = Seen::new(link.sent());
            let stranger = served.network.connect();
            let strangers = tc.draw(gs::integers::<usize>().max_value(3));
            for _ in 0..strangers {
                for request in malformed(&tc, &seen, &[]) {
                    let reply = stranger.request(RPC, request.into(), TIMEOUT).await;
                    if let Ok(reply) = reply
                        && let Ok(HubReply::Protocol(Reply::Head {
                            kind: HeadKind::Accepted,
                            ..
                        })) = Envelope::decode(&reply)
                    {
                        moved = true;
                    }
                }
            }
            let hour = tc.draw(gs::booleans());
            if hour {
                an_hour_passes(&served.hub_dir);
            }
            link.heal();
            reply = remote.call(call.request(&session.seen, blobs)).await;
            link.check_progress();
        }
        let reply = map_reply(reply.unwrap(), |id| id.to_bytes(), |_| Ok(())).unwrap();
        if !moved {
            assert_eq!(reply, call.reply);
        }
    });
}

/// A call that gets replies no honest hub sends, in place of some of the real ones, ends,
/// failing or not, without panicking or sending requests forever; and once the hub answers
/// honestly again, the call made again gets the reply it got in the session, so nothing the
/// replies left in the node's blob store stands in its way. Each case is one call of the
/// session, from the hub's state just before it, as in
/// [`calls_finish_once_the_link_is_back`].
#[hegel::test(profile = "slow-cases", test_cases = 50)]
fn calls_survive_malformed_replies(tc: TestCase) {
    let session = session();
    let call = pick(&tc, "call", &session.calls);
    // The call's requests by kind, so that the one protocol request among a download's
    // dozens of chunks is as likely to get a bad reply as they are.
    let mut kinds: BTreeMap<(u8, &str), Vec<usize>> = BTreeMap::new();
    for at in 0..call.requests {
        let kind = match Envelope::decode(&session.seen.requests[call.start + at]).unwrap() {
            HubRequest::Protocol(_) => (0, "protocol"),
            HubRequest::PutChunk { .. } => (1, "put_chunk"),
            HubRequest::GetChunk { .. } => (2, "get_chunk"),
            HubRequest::Indirect { .. } => (3, "indirect"),
        };
        kinds.entry(kind).or_default().push(at);
    }
    // Each kind printed by name, with the requests of that kind in the call.
    let kinds: Vec<(&str, Vec<usize>)> = kinds
        .into_iter()
        .map(|((_, name), ats)| (name, ats))
        .collect();
    let mut garbled = BTreeMap::new();
    let replies = tc.draw(gs::integers::<usize>().min_value(1).max_value(3));
    for _ in 0..replies {
        let at = *pick(&tc, "request_at", &pick(&tc, "kind", &kinds).1);
        let reply = malformed_reply(&tc, session, call.start + at);
        tc.note(&format!(
            "to request {at} of the call, {}, the hub replies {}",
            describe_request(&session.seen.requests[call.start + at]),
            describe_reply(&reply),
        ));
        garbled.insert(at, reply);
    }
    run_local(async {
        let served = Served::new(session, call, MAX_PAYLOAD).await;
        let link = served.link(None);
        link.garble(garbled);
        let remote = served.remote(link.clone(), TIMEOUT);
        let blobs = &served.blobs;
        // Whatever it makes of them, as long as it gets there.
        drop(remote.call(call.request(&session.seen, blobs)).await);
        link.check_progress();
        link.heal();
        let reply = remote.call(call.request(&session.seen, blobs)).await;
        link.check_progress();
        let reply = map_reply(reply.unwrap(), |id| id.to_bytes(), |_| Ok(())).unwrap();
        assert_eq!(reply, call.reply);
    });
}

/// A node whose link fails partway through a sync gets its work to the hub once the link
/// is back, as the daemon retries, while the hub hears malformed requests and another
/// machine syncs. Slow, so fewer cases: [`calls_finish_once_the_link_is_back`] explores the
/// faults.
#[hegel::test(profile = "slow-cases", test_cases = 6)]
fn node_recovers_when_its_link_fails_partway(tc: TestCase) {
    run_local(async {
        let env = TestEnv::new();
        let alpha = env.init_repo("alpha");
        let beta = env.init_repo("beta");
        let hub_dir = env.root().join("hub");
        let network = MemoryNetwork::new(1, MAX_PAYLOAD);
        serve(fresh_hub(&hub_dir), Arc::new(network.connect())).await;
        let mut beta_node = driver(&beta, Arc::new(network.connect()));
        big_commit(&beta, "from beta");
        beta_node.sync().await.unwrap();

        // alpha downloads beta's commit and uploads its own, each several windows of chunks.
        big_commit(&alpha, "from alpha");
        let at = tc.draw(gs::integers::<usize>().max_value(50));
        let fault = link_fault(&tc);
        let link = Link::new(Arc::new(network.connect()), &hub_dir, Some((at, fault)));
        let mut alpha_node = driver(&alpha, link.clone());
        // It fails, unless the fault comes after its last request or it gets past it.
        let failed = alpha_node.sync().await.is_err();
        link.check_progress();

        let seen = Seen::new(link.sent());
        let stranger = network.connect();
        let strangers = tc.draw(gs::integers::<usize>().max_value(3));
        for _ in 0..strangers {
            for request in malformed(&tc, &seen, &[]) {
                stranger.request(RPC, request.into(), TIMEOUT).await.ok();
            }
        }
        beta.write_file("more", "more");
        beta.jj(&["commit", "-m", "more from beta"]);
        beta_node.sync().await.unwrap();
        let hour = tc.draw(gs::booleans());
        if hour {
            an_hour_passes(&hub_dir);
        }

        link.heal();
        if failed {
            // As the daemon does after a failed sync.
            alpha_node.restart();
        }
        for attempt in 0.. {
            let synced = alpha_node.sync().await;
            link.check_progress();
            match synced {
                Ok(_) => break,
                Err(err) if attempt < 5 => {
                    eprintln!("sync attempt {attempt} failed: {err:#}");
                    alpha_node.restart();
                }
                Err(err) => panic!("alpha never synced again: {err:#}"),
            }
        }
        beta_node.sync().await.unwrap();
        assert_eq!(visible(&alpha), visible(&beta));
        assert!(visible(&beta).contains("from alpha"));
    });
}

/// A blob the hub prepares again, for another reply with the same content, lasts as long as
/// one it prepares for the first time, however old it is, and whether another download of
/// it finished just before or finishes during this one: the hub neither sweeps it as old
/// nor forgets it as downloaded while a node downloads it again. The stalls above sweep
/// every blob at once, so they never meet a blob prepared twice.
#[test]
fn blobs_prepared_again_last_as_long_as_new_ones() {
    let session = session();
    // A fetch with downloads: the objects it brings travel as a blob.
    let call = session
        .calls
        .iter()
        .find(|call| matches!(call.request, Request::Fetch { .. }) && call.requests > 1)
        .unwrap();
    let dir = musubi_testutil::tempdir();
    let hub_dir = dir.path().join("hub");
    // How long the hub keeps a blob it has served, a minute here, shorter than the hub's own,
    // which the test makes pass without waiting it out.
    let served_lifetime = Duration::from_secs(60);
    let mut hub = session
        .hub_after(call.start, &hub_dir)
        .with_served_blob_lifetime(served_lifetime);
    let fetch = encode(HubRequest::Protocol(call.request.clone()));
    let (blob, len) = prepare(&mut hub, &fetch);
    download(&mut hub, blob, len);

    // Just after, another node's fetch gets the same blob, prepared long ago as far as the
    // sweep can tell.
    let file = hub_dir.join("blobs/prepared/complete").join(blob.hex());
    std::fs::File::options()
        .write(true)
        .open(file)
        .unwrap()
        .set_modified(SystemTime::now() - Duration::from_secs(2 * 3600))
        .unwrap();
    assert_eq!(prepare(&mut hub, &fetch), (blob, len));
    hub.age_served_blobs(served_lifetime);
    // It downloads slowly enough that the hub sweeps, as it does every hundred requests.
    for _ in 0..100 {
        chunk(&mut hub, blob, 0);
    }

    // Before it finishes, a third node's fetch gets the same blob. Then the second node
    // finishes, and the third downloads at a steady pace for longer than the hub keeps a
    // blob after its last chunk is served.
    assert_eq!(prepare(&mut hub, &fetch), (blob, len));
    download(&mut hub, blob, len);
    for _ in 0..11 {
        hub.age_served_blobs(served_lifetime / 10);
        chunk(&mut hub, blob, 0);
    }
    download(&mut hub, blob, len);
}

/// A call that moves its blobs slowly enough that the hub sweeps, every hundred requests, what
/// has gone untouched for an hour, still gets its reply: the hub renews a blob a chunk of it
/// moves to or from, and the node keeps the others the call moves at the hub, with chunks
/// that move nothing beside each window, while it moves one. A push's attachments, uploaded
/// one after another, and a fetch's, downloaded so, each take the call longer than the hub
/// keeps a blob nobody touches, and no chunk moves twice. Without renewal the hub sweeps the
/// blob a download is reading, or an upload that the request names, and the call fails,
/// saying the attachment was not uploaded, or that there is no such blob; or the node finds
/// it gone, and uploads it again.
#[test]
fn blobs_last_while_chunks_of_them_move() {
    let session = session();
    // Each attachment a blob of many chunks.
    let max_payload = 512;
    for kind in ["push", "fetch"] {
        let call = session
            .calls
            .iter()
            .find(|call| {
                let of_kind = match call.request {
                    Request::Push { .. } => kind == "push",
                    Request::Fetch { .. } => kind == "fetch",
                    Request::GetObjects { .. } => false,
                };
                of_kind && blobs_moved(session, call) >= 2
            })
            .unwrap_or_else(|| panic!("no {kind} of the session moves two blobs"));
        run_local(async {
            let served = Served::new(session, call, max_payload).await;
            let link = Arc::new(Ageing {
                inner: Arc::new(served.network.connect()),
                hub_dir: served.hub_dir.clone(),
                requests: AtomicUsize::new(0),
                moved: Mutex::new(BTreeSet::new()),
                blobs: Mutex::new(BTreeMap::new()),
                asked: Mutex::new(None),
            });
            let remote = served.remote(link.clone(), TIMEOUT);
            let reply = remote
                .call(call.request(&session.seen, &served.blobs))
                .await
                .unwrap_or_else(|err| panic!("the {kind} failed: {err:#}"));
            // Some blob waits, untouched but for chunks that move nothing, for over an hour:
            // one uploaded first, until the push goes, or one downloaded last, from the
            // fetch's reply. Which it is depends on the session's blobs.
            let asked = link.asked.lock().unwrap().unwrap();
            let blobs = link.blobs.lock().unwrap();
            let waited = blobs
                .values()
                .map(|&(first, last)| match kind {
                    "push" => asked.saturating_sub(last),
                    _ => first.saturating_sub(asked),
                })
                .max()
                .unwrap();
            assert!(waited > 60, "no blob of the {kind} waited an hour");
            let reply = map_reply(reply, |id| id.to_bytes(), |_| Ok(())).unwrap();
            assert_eq!(reply, call.reply, "the {kind}");
        });
    }
}

/// A call on a link too slow to carry more than one chunk of a window before its deadline,
/// so that every window of more is cut short, and the call times out again and again, more
/// often than it sends a request again when nothing moves, still gets its reply, a push and a
/// fetch of two blobs each, since each timeout comes after its window moved the transfer on.
/// No chunk whose reply came is asked for again, as the call's next attempt would ask for a
/// blob downloaded before a later one timed out, if the call forgot it, or the hub forgot the
/// reply because a blob it prepared for it had gone.
#[test]
fn calls_finish_on_a_link_that_cuts_every_window_short() {
    let session = session();
    let max_payload = 512;
    for kind in ["push", "fetch"] {
        let call = session
            .calls
            .iter()
            .find(|call| {
                let of_kind = match call.request {
                    Request::Push { .. } => kind == "push",
                    Request::Fetch { .. } => kind == "fetch",
                    Request::GetObjects { .. } => false,
                };
                of_kind && blobs_moved(session, call) >= 2
            })
            .unwrap_or_else(|| panic!("no {kind} of the session moves two blobs"));
        run_local(async {
            let served = Served::new(session, call, max_payload).await;
            let link = Arc::new(Cutting {
                inner: Arc::new(served.network.connect()),
                state: Mutex::new(CuttingState::default()),
            });
            let remote = served.remote(link.clone(), TIMEOUT);
            let reply = remote
                .call(call.request(&session.seen, &served.blobs))
                .await
                .unwrap_or_else(|err| panic!("the {kind} failed: {err:#}"));
            let cut = link.state.lock().unwrap().cut;
            assert!(
                cut > 2 * RESENDS as usize,
                "the {kind} timed out only {cut} times"
            );
            let reply = map_reply(reply, |id| id.to_bytes(), |_| Ok(())).unwrap();
            assert_eq!(reply, call.reply, "the {kind}");
        });
    }
}

/// A link that, of each window of chunks in flight at once, carries back in time the reply
/// to the first only, the others reaching the hub but timing out. It checks that no chunk
/// whose reply came is asked for again.
struct Cutting {
    inner: Arc<dyn Transport>,
    state: Mutex<CuttingState>,
}

#[derive(Default)]
struct CuttingState {
    /// Requests in flight: a window starts once none are.
    in_flight: usize,
    /// Whether the current window has had its chunk.
    carried: bool,
    /// The chunks whose replies came, by blob and offset.
    came: BTreeSet<(BlobId, u64)>,
    /// How many times a reply timed out.
    cut: usize,
}

/// Ready the second time it is polled: a request that waits on it lets the sender put the
/// rest of its window in flight before any reply comes.
#[derive(Default)]
struct YieldOnce(bool);

impl Future for YieldOnce {
    type Output = ();

    fn poll(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<()> {
        if self.0 {
            return std::task::Poll::Ready(());
        }
        self.0 = true;
        cx.waker().wake_by_ref();
        std::task::Poll::Pending
    }
}

/// A request in flight on a [`Cutting`] link, until it is answered or dropped.
struct InFlight<'a>(&'a Mutex<CuttingState>);

impl Drop for InFlight<'_> {
    fn drop(&mut self) {
        self.0.lock().unwrap().in_flight -= 1;
    }
}

#[async_trait::async_trait]
impl Transport for Cutting {
    fn max_payload(&self) -> usize {
        self.inner.max_payload()
    }

    async fn publish(&self, subject: &str, payload: Bytes) -> Result<(), TransportError> {
        self.inner.publish(subject, payload).await
    }

    async fn subscribe(&self, subject: &str) -> Result<Subscription, TransportError> {
        self.inner.subscribe(subject).await
    }

    async fn request(
        &self,
        subject: &str,
        payload: Bytes,
        timeout: Duration,
    ) -> Result<Bytes, TransportError> {
        let chunk = match Envelope::decode(&payload).unwrap() {
            HubRequest::PutChunk {
                blob, offset, data, ..
            } if !data.is_empty() => Some((blob, offset)),
            HubRequest::GetChunk { blob, offset, len } if len > 0 => Some((blob, offset)),
            _ => None,
        };
        let comes = {
            let mut state = self.state.lock().unwrap();
            if state.in_flight == 0 {
                state.carried = false;
            }
            state.in_flight += 1;
            match chunk {
                Some(chunk) => {
                    assert!(
                        !state.came.contains(&chunk),
                        "{chunk:?} was asked for again"
                    );
                    !std::mem::replace(&mut state.carried, true)
                }
                None => true,
            }
        };
        let _in_flight = InFlight(&self.state);
        YieldOnce::default().await;
        let reply = self.inner.request(subject, payload, timeout).await;
        let mut state = self.state.lock().unwrap();
        if !comes {
            state.cut += 1;
            return Err(TransportError::Timeout);
        }
        if let (Some(chunk), Ok(_)) = (chunk, &reply) {
            state.came.insert(chunk);
        }
        reply
    }
}

/// A call over a link that takes 80 seconds to carry a chunk each way, slower than a chunk
/// per minute, yet faster than one per [`REQUEST_TIMEOUT`], gets its reply, a push and a
/// fetch of more than a window of chunks, without any chunk crossing the link twice: each
/// chunk of a window waits for its reply as long again for each chunk ahead of it, so that
/// none is cut short, carried for nothing, and sent again behind those that were.
#[test]
fn calls_finish_on_a_slow_link() {
    let session = session();
    let chunk = chunk_size(MAX_PAYLOAD);
    for kind in ["push", "fetch"] {
        let call = session
            .calls
            .iter()
            .find(|call| {
                let of_kind = match call.request {
                    Request::Push { .. } => kind == "push",
                    Request::Fetch { .. } => kind == "fetch",
                    Request::GetObjects { .. } => false,
                };
                of_kind && chunks_moved(session, call) > WINDOW
            })
            .unwrap_or_else(|| panic!("no {kind} of the session moves a window of chunks"));
        run_paused(async {
            let served = Served::new(session, call, MAX_PAYLOAD).await;
            let link = Throttled::new(
                Arc::new(served.network.connect()),
                Duration::from_secs(80) / u32::try_from(chunk).unwrap(),
            );
            let remote = served.remote(link.clone(), REQUEST_TIMEOUT);
            let started = tokio::time::Instant::now();
            let reply = remote
                .call(call.request(&session.seen, &served.blobs))
                .await
                .unwrap_or_else(|err| panic!("the {kind} failed: {err:#}"));
            let took = started.elapsed();
            let reply = map_reply(reply, |id| id.to_bytes(), |_| Ok(())).unwrap();
            assert_eq!(reply, call.reply, "the {kind}");
            let state = link.state.lock().unwrap();
            let carried = state.carried.len();
            assert!(carried > WINDOW, "the {kind} carried only {carried} chunks");
            assert!(
                took >= link.carrying(state.bytes),
                "the {kind} took only {took:?} to carry {} bytes of chunks",
                state.bytes
            );
        });
    }
}

/// How many chunks of blobs `call` moved, when the session was recorded.
fn chunks_moved(session: &Session, call: &Call) -> usize {
    session.seen.requests[call.start..call.start + call.requests]
        .iter()
        .filter(|bytes| match Envelope::decode(bytes).unwrap() {
            HubRequest::PutChunk { data, .. } => !data.is_empty(),
            HubRequest::GetChunk { len, .. } => len > 0,
            _ => false,
        })
        .count()
}

/// A link that carries a byte each `per_byte` each way, one message after another, as a slow
/// link does, on Tokio's paused clock. A request reaches the hub once the link has carried it
/// and every request before it, whether its sender still waits or not, and the reply comes
/// back once the link has carried it and the replies before it; the sender gets it if it comes
/// within the request's timeout. It checks that no chunk crosses the link twice.
struct Throttled {
    per_byte: Duration,
    /// Requests, in the order the link carries them.
    up: tokio::sync::mpsc::UnboundedSender<Carry>,
    state: Mutex<ThrottledState>,
}

#[derive(Default)]
struct ThrottledState {
    /// The chunks that crossed the link, by blob and offset, and their bytes.
    carried: BTreeSet<(BlobId, u64)>,
    bytes: usize,
}

/// A request on its way up a [`Throttled`] link, sent at `sent`.
struct Carry {
    sent: tokio::time::Instant,
    subject: String,
    payload: Bytes,
    reply: tokio::sync::oneshot::Sender<Result<Bytes, TransportError>>,
}

impl Throttled {
    /// A link to `inner`, carrying its requests up, then its replies down.
    fn new(inner: Arc<dyn Transport>, per_byte: Duration) -> Arc<Self> {
        let (up, mut carrying) = tokio::sync::mpsc::unbounded_channel::<Carry>();
        let link = Arc::new(Self {
            per_byte,
            up,
            state: Mutex::default(),
        });
        let weak = Arc::downgrade(&link);
        tokio::task::spawn_local(async move {
            let mut up_free = tokio::time::Instant::now();
            let mut down_free = up_free;
            while let Some(carry) = carrying.recv().await {
                let Some(link) = weak.upgrade() else { return };
                let (up, down) = match Envelope::decode(&carry.payload).unwrap() {
                    HubRequest::PutChunk {
                        blob, offset, data, ..
                    } if !data.is_empty() => (Some((blob, offset, data.len())), None),
                    HubRequest::GetChunk { blob, offset, len } if len > 0 => {
                        (None, Some((blob, offset)))
                    }
                    _ => (None, None),
                };
                up_free = up_free.max(carry.sent) + link.carrying(carry.payload.len());
                tokio::time::sleep_until(up_free).await;
                if let Some((blob, offset, len)) = up {
                    link.carried(blob, offset, len);
                }
                let reply = inner
                    .request(&carry.subject, carry.payload, Duration::from_secs(3600))
                    .await;
                let len = reply.as_ref().map_or(0, Bytes::len);
                down_free = down_free.max(up_free) + link.carrying(len);
                if let (Some((blob, offset)), Ok(reply)) = (down, &reply) {
                    let HubReply::Chunk { data, .. } = Envelope::decode(reply).unwrap() else {
                        panic!("the hub sent no chunk of {blob:?} at {offset}");
                    };
                    link.carried(blob, offset, data.len());
                }
                tokio::task::spawn_local(async move {
                    tokio::time::sleep_until(down_free).await;
                    // A sender that has stopped waiting just misses the reply.
                    carry.reply.send(reply).ok();
                });
            }
        });
        link
    }

    /// How long the link takes to carry `len` bytes.
    fn carrying(&self, len: usize) -> Duration {
        self.per_byte * u32::try_from(len).unwrap()
    }

    /// Notes that the chunk of `blob` at `offset`, `len` bytes long, crossed the link.
    fn carried(&self, blob: BlobId, offset: u64, len: usize) {
        let mut state = self.state.lock().unwrap();
        assert!(
            state.carried.insert((blob, offset)),
            "{:?} crossed the link twice",
            (blob, offset)
        );
        state.bytes += len;
    }
}

#[async_trait::async_trait]
impl Transport for Throttled {
    fn max_payload(&self) -> usize {
        MAX_PAYLOAD
    }

    async fn publish(&self, _: &str, _: Bytes) -> Result<(), TransportError> {
        unimplemented!("a node publishes nothing here")
    }

    async fn subscribe(&self, _: &str) -> Result<Subscription, TransportError> {
        unimplemented!("a node subscribes to nothing here")
    }

    async fn request(
        &self,
        subject: &str,
        payload: Bytes,
        timeout: Duration,
    ) -> Result<Bytes, TransportError> {
        let (reply, replied) = tokio::sync::oneshot::channel();
        let carry = Carry {
            sent: tokio::time::Instant::now(),
            subject: subject.to_owned(),
            payload,
            reply,
        };
        self.up
            .send(carry)
            .map_err(|_| TransportError::Disconnected)?;
        match tokio::time::timeout(timeout, replied).await {
            Ok(Ok(reply)) => reply,
            Ok(Err(_)) => Err(TransportError::Disconnected),
            Err(_) => Err(TransportError::Timeout),
        }
    }
}

/// A call whose request the hub never answers in time gives up, rather than asking again
/// forever, though each time it asks it uploads the request again, too large to send whole:
/// that takes no blob further than the call has had it already.
#[test]
fn calls_give_up_on_a_request_never_answered() {
    let session = session();
    let call = session
        .calls
        .iter()
        .find(|call| matches!(call.request, Request::Push { .. }) && call.requests > 1)
        .unwrap();
    run_local(async {
        // Small enough that the push goes as a blob.
        let served = Served::new(session, call, 256).await;
        let link = served.link(Some((0, Fault::Unanswered)));
        let remote = served.remote(link.clone(), TIMEOUT);
        let err = remote
            .call(call.request(&session.seen, &served.blobs))
            .await
            .unwrap_err();
        link.check_progress();
        assert!(format!("{err:#}").contains("timed out"), "{err:#}");
        let indirect = link
            .sent()
            .iter()
            .filter(|bytes| matches!(Envelope::decode(bytes), Ok(HubRequest::Indirect { .. })))
            .count();
        assert!(indirect > 1, "the push went whole");
    });
}

/// How many blobs `call` moved, in chunks, when the session was recorded.
fn blobs_moved(session: &Session, call: &Call) -> usize {
    let blobs: BTreeSet<BlobId> = session.seen.requests[call.start..call.start + call.requests]
        .iter()
        .filter_map(|bytes| match Envelope::decode(bytes).unwrap() {
            HubRequest::PutChunk { blob, .. } | HubRequest::GetChunk { blob, .. } => Some(blob),
            _ => None,
        })
        .collect();
    blobs.len()
}

/// A link on which a minute passes before each request, as far as the hub's blobs can tell:
/// each is a minute older than it was. It checks that no chunk moves twice.
struct Ageing {
    inner: Arc<dyn Transport>,
    hub_dir: PathBuf,
    requests: AtomicUsize,
    /// The chunks that moved, by blob and offset.
    moved: Mutex<BTreeSet<(BlobId, u64)>>,
    /// The first and last request to move a chunk of each blob, and the first protocol
    /// request, counted in minutes.
    blobs: Mutex<BTreeMap<BlobId, (usize, usize)>>,
    asked: Mutex<Option<usize>>,
}

#[async_trait::async_trait]
impl Transport for Ageing {
    fn max_payload(&self) -> usize {
        self.inner.max_payload()
    }

    async fn publish(&self, subject: &str, payload: Bytes) -> Result<(), TransportError> {
        self.inner.publish(subject, payload).await
    }

    async fn subscribe(&self, subject: &str) -> Result<Subscription, TransportError> {
        self.inner.subscribe(subject).await
    }

    async fn request(
        &self,
        subject: &str,
        payload: Bytes,
        timeout: Duration,
    ) -> Result<Bytes, TransportError> {
        let minute = self.requests.fetch_add(1, Ordering::SeqCst);
        let chunk = match Envelope::decode(&payload).unwrap() {
            HubRequest::PutChunk {
                blob, offset, data, ..
            } if !data.is_empty() => Some((blob, offset)),
            HubRequest::GetChunk { blob, offset, len } if len > 0 => Some((blob, offset)),
            HubRequest::Protocol(_) | HubRequest::Indirect { .. } => {
                self.asked.lock().unwrap().get_or_insert(minute);
                None
            }
            _ => None,
        };
        if let Some(chunk) = chunk {
            assert!(
                self.moved.lock().unwrap().insert(chunk),
                "{chunk:?} moved twice"
            );
            let mut blobs = self.blobs.lock().unwrap();
            blobs.entry(chunk.0).or_insert((minute, minute)).1 = minute;
        }
        for store in ["blobs", "blobs/prepared"] {
            for sub in ["partial", "complete"] {
                for entry in std::fs::read_dir(self.hub_dir.join(store).join(sub)).unwrap() {
                    let file = std::fs::File::options()
                        .write(true)
                        .open(entry.unwrap().path())
                        .unwrap();
                    let modified = file.metadata().unwrap().modified().unwrap();
                    file.set_modified(modified - Duration::from_secs(60))
                        .unwrap();
                }
            }
        }
        self.inner.request(subject, payload, timeout).await
    }
}

/// A node may upload a bundle with the same content as a blob the hub prepared for another
/// node's download, as a push of what the other node fetched. Its upload is its own: the
/// hub deletes it once it has the push, and the blob for the download stays.
#[test]
fn uploads_leave_prepared_blobs_alone() {
    let session = session();
    let fetch_call = session
        .calls
        .iter()
        .find(|call| matches!(call.request, Request::Fetch { .. }) && call.requests > 1)
        .unwrap();
    // A push that uploads its objects.
    let push_call = session
        .calls
        .iter()
        .find(|call| matches!(call.request, Request::Push { .. }) && call.requests > 1)
        .unwrap();
    let dir = musubi_testutil::tempdir();
    let mut hub = session.hub_after(fetch_call.start, &dir.path().join("hub"));
    let fetch = encode(HubRequest::Protocol(fetch_call.request.clone()));
    let (blob, len) = prepare(&mut hub, &fetch);
    let content = download(&mut hub, blob, len);

    // Another node pushes the same content.
    for request in upload(&content) {
        hub.handle_bytes(&request, MAX_PAYLOAD).unwrap();
    }
    let push = map_request(
        push_call.request.clone(),
        |id| id,
        |attachment| {
            Ok(match attachment {
                WireAttachment::Blob { .. } => WireAttachment::Blob { blob, len },
                other => other,
            })
        },
    )
    .unwrap();
    hub.handle_bytes(&encode(HubRequest::Protocol(push)), MAX_PAYLOAD)
        .ok();
    let upload = dir.path().join("hub/blobs/complete").join(blob.hex());
    assert!(!upload.exists(), "the hub kept the push's upload");
    // The first node asks again, as when a reply was lost.
    download(&mut hub, blob, len);
}

/// A node removes what it put in its blob store to upload, however the call ends: when the
/// link fails partway through the upload, and when the call is dropped partway, as the
/// daemon drops a sync when the connection to the hub comes back.
#[test]
fn calls_leave_no_uploads_behind() {
    let session = session();
    // A push that uploads its objects.
    let call = session
        .calls
        .iter()
        .find(|call| matches!(call.request, Request::Push { .. }) && call.requests > 1)
        .unwrap();
    run_local(async {
        let served = Served::new(session, call, MAX_PAYLOAD).await;
        let blobs = &served.blobs;
        let stored = || std::fs::read_dir(blobs.join("complete")).unwrap().count();

        let remote = served.remote(served.link(Some((1, Fault::Lost))), TIMEOUT);
        let reply = remote.call(call.request(&session.seen, blobs)).await;
        assert!(reply.is_err());
        assert_eq!(stored(), 0);

        let remote = served.remote(Arc::new(served.network.connect()), TIMEOUT);
        let mut reply = Box::pin(remote.call(call.request(&session.seen, blobs)));
        // The hub can't answer until this yields, so the upload has begun and waits.
        assert!(futures::poll!(reply.as_mut()).is_pending());
        assert!(stored() > 0);
        drop(reply);
        assert_eq!(stored(), 0);
    });
}

/// A node deletes what it downloads once it is done with it, however the call ends: when
/// the link fails partway through the call's second download, when the call is dropped
/// there, and when it succeeds, once the reply is dropped. A partial download stays for a
/// later call to resume, until it has gone a day untouched.
#[test]
fn calls_leave_no_downloads_behind() {
    let session = session();
    // A fetch that brings both operations and objects. Use smaller chunks here so both
    // attachments span chunks, independently of their hash order and encoding size.
    let call = session
        .calls
        .iter()
        .find(|call| matches!(call.request, Request::Fetch { .. }) && call.requests > 1)
        .unwrap();
    run_local(async {
        let served = Served::new(session, call, 512).await;
        // Record this read-only fetch at this payload size before choosing its failure
        // point. An indirect reply may precede the two retained attachment downloads.
        let probe = served.link(None);
        let probe_dir = served.dir.path().join("probe");
        let remote = RemoteHub::new(probe.clone(), RPC.into(), &probe_dir, TIMEOUT).unwrap();
        drop(
            remote
                .call(call.request(&session.seen, &probe_dir))
                .await
                .unwrap(),
        );
        let requests = probe.sent();
        // Not the chunks that move nothing, which keep the second blob at the hub while the
        // first downloads.
        let downloads: Vec<_> = requests
            .iter()
            .enumerate()
            .filter_map(|(n, bytes)| match Envelope::decode(bytes) {
                Ok(HubRequest::GetChunk { blob, len, .. }) if len > 0 => Some((n, blob)),
                _ => None,
            })
            .collect();
        let (_, last) = downloads.last().unwrap();
        let second = downloads.iter().find(|(_, blob)| blob == last).unwrap().0;
        assert!(downloads.iter().filter(|(_, blob)| blob == last).count() >= 2);
        let blobs = &served.blobs;
        let stored = |sub: &str| std::fs::read_dir(blobs.join(sub)).unwrap().count();
        let failing = |at| served.remote(served.link(Some((at, Fault::Lost))), TIMEOUT);

        // The link fails just after the second download's first chunk.
        let reply = failing(second + 1)
            .call(call.request(&session.seen, blobs))
            .await;
        assert!(reply.is_err());
        assert_eq!(stored("complete"), 0);
        assert_eq!(stored("partial"), 1);
        // A later call keeps the partial download until it has gone a day untouched.
        let request = call.request(&session.seen, blobs);
        assert!(failing(0).call(request).await.is_err());
        assert_eq!(stored("partial"), 1);
        let partial = std::fs::read_dir(blobs.join("partial"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        std::fs::File::options()
            .write(true)
            .open(partial)
            .unwrap()
            .set_modified(SystemTime::now() - Duration::from_secs(2 * 24 * 3600))
            .unwrap();
        let request = call.request(&session.seen, blobs);
        assert!(failing(0).call(request).await.is_err());
        assert_eq!(stored("partial"), 0);

        let remote = served.remote(Arc::new(served.network.connect()), TIMEOUT);
        let mut reply = Box::pin(remote.call(call.request(&session.seen, blobs)));
        // Until the first download is done, and the second waits on the hub.
        while stored("complete") == 0 {
            assert!(futures::poll!(reply.as_mut()).is_pending());
            tokio::task::yield_now().await;
        }
        drop(reply);
        assert_eq!(stored("complete"), 0);

        let reply = remote
            .call(call.request(&session.seen, blobs))
            .await
            .unwrap();
        assert_eq!(stored("complete"), 2);
        drop(reply);
        assert_eq!(stored("complete"), 0);
    });
}

/// How a [`Link`] fails, from a given request on.
#[derive(Clone, Copy, Debug)]
enum Fault {
    /// The request and every later one never reach the hub: the wifi is off.
    Lost,
    /// The request reaches the hub, but its reply and every later request are lost: the
    /// lid closed just after it went.
    ReplyLost,
    /// Before the request arrives, an hour passes, and the hub gives up on the node's
    /// transfers in progress; then the link carries on, as when the lid opens again.
    Stall,
    /// From the request on, the hub hears every request, but no reply to a protocol request
    /// comes in time, as from a hub that takes longer than the timeout to answer each.
    Unanswered,
}

/// A node's link to the hub: it records what the node sends, and fails as told.
struct Link {
    inner: Arc<dyn Transport>,
    hub_dir: PathBuf,
    state: Mutex<LinkState>,
}

struct LinkState {
    sent: Vec<Vec<u8>>,
    /// The replies that came back, by request.
    replies: BTreeMap<usize, Vec<u8>>,
    fault: Option<(usize, Fault)>,
    /// Replies to give in place of the hub's, by request.
    garbled: BTreeMap<usize, Vec<u8>>,
    since_healed: usize,
}

impl Link {
    fn new(inner: Arc<dyn Transport>, hub_dir: &Path, fault: Option<(usize, Fault)>) -> Arc<Self> {
        Arc::new(Self {
            inner,
            hub_dir: hub_dir.to_owned(),
            state: Mutex::new(LinkState {
                sent: vec![],
                replies: BTreeMap::new(),
                fault,
                garbled: BTreeMap::new(),
                since_healed: 0,
            }),
        })
    }

    fn sent(&self) -> Vec<Vec<u8>> {
        self.state.lock().unwrap().sent.clone()
    }

    fn replies(&self) -> BTreeMap<usize, Vec<u8>> {
        self.state.lock().unwrap().replies.clone()
    }

    /// From now on, gives `replies` in place of the hub's to the requests they're keyed by,
    /// counting from the first this link carried. The hub still gets each request. A garbled
    /// reply comes back even where a fault would have lost it, and is what `replies` records.
    fn garble(&self, replies: BTreeMap<usize, Vec<u8>>) {
        self.state.lock().unwrap().garbled = replies;
    }

    fn heal(&self) {
        let mut state = self.state.lock().unwrap();
        state.fault = None;
        state.garbled.clear();
        state.since_healed = 0;
    }

    fn check_progress(&self) {
        let since_healed = self.state.lock().unwrap().since_healed;
        assert!(
            since_healed <= RUNAWAY,
            "the node sent {since_healed} requests without finishing: it never starts over"
        );
    }
}

#[async_trait::async_trait]
impl Transport for Link {
    fn max_payload(&self) -> usize {
        self.inner.max_payload()
    }

    async fn publish(&self, subject: &str, payload: Bytes) -> Result<(), TransportError> {
        self.inner.publish(subject, payload).await
    }

    async fn subscribe(&self, subject: &str) -> Result<Subscription, TransportError> {
        self.inner.subscribe(subject).await
    }

    async fn request(
        &self,
        subject: &str,
        payload: Bytes,
        timeout: Duration,
    ) -> Result<Bytes, TransportError> {
        let (n, fault) = {
            let mut state = self.state.lock().unwrap();
            state.sent.push(payload.to_vec());
            state.since_healed += 1;
            if state.since_healed > RUNAWAY {
                return Err(TransportError::Other("runaway".to_owned()));
            }
            (state.sent.len() - 1, state.fault)
        };
        let reply = match fault {
            Some((at, Fault::Lost)) if n >= at => Err(TransportError::Timeout),
            Some((at, Fault::ReplyLost)) if n >= at => {
                if n == at {
                    self.inner.request(subject, payload, timeout).await.ok();
                }
                Err(TransportError::Timeout)
            }
            Some((at, Fault::Stall)) if n == at => {
                an_hour_passes(&self.hub_dir);
                self.inner.request(subject, payload, timeout).await
            }
            Some((at, Fault::Unanswered))
                if n >= at
                    && matches!(
                        Envelope::decode(&payload),
                        Ok(HubRequest::Protocol(_) | HubRequest::Indirect { .. })
                    ) =>
            {
                self.inner.request(subject, payload, timeout).await.ok();
                Err(TransportError::Timeout)
            }
            _ => self.inner.request(subject, payload, timeout).await,
        };
        let garbled = self.state.lock().unwrap().garbled.remove(&n);
        let reply = garbled.map_or(reply, |garbled| Ok(Bytes::from(garbled)));
        if let Ok(reply) = &reply {
            self.state.lock().unwrap().replies.insert(n, reply.to_vec());
        }
        reply
    }
}

/// How a link fails, drawn: any of the ways a link comes back from. Hegel shrinks to the
/// first, the wifi going off.
fn link_fault(tc: &TestCase) -> Fault {
    tc.draw_named(
        "fault",
        gs::sampled_from(vec![Fault::Lost, Fault::ReplyLost, Fault::Stall]),
    )
}

/// A hub as the session left it just before a call, listening on a network of its own, and
/// where a node keeps its blobs.
struct Served {
    dir: tempfile::TempDir,
    network: MemoryNetwork,
    hub_dir: PathBuf,
    /// A node's blob store, for [`Self::remote`].
    blobs: PathBuf,
}

impl Served {
    /// The hub as it was when `call` began, on a network carrying messages of at most
    /// `max_payload` bytes.
    async fn new(session: &Session, call: &Call, max_payload: usize) -> Self {
        let dir = musubi_testutil::tempdir();
        let hub_dir = dir.path().join("hub");
        let network = MemoryNetwork::new(1, max_payload);
        serve(
            session.hub_after(call.start, &hub_dir),
            Arc::new(network.connect()),
        )
        .await;
        let blobs = dir.path().join("node");
        Self {
            dir,
            network,
            hub_dir,
            blobs,
        }
    }

    /// A node's link to the hub, failing as `fault` says.
    fn link(&self, fault: Option<(usize, Fault)>) -> Arc<Link> {
        Link::new(Arc::new(self.network.connect()), &self.hub_dir, fault)
    }

    /// A node that reaches the hub over `link`.
    fn remote(&self, link: Arc<dyn Transport>, timeout: Duration) -> RemoteHub {
        RemoteHub::new(link, RPC.into(), &self.blobs, timeout).unwrap()
    }
}

/// What an hour without a word from a node does at the hub: its sweep removes the
/// transfers in progress, uploads and prepared downloads alike.
fn an_hour_passes(hub_dir: &Path) {
    for store in ["blobs", "blobs/prepared"] {
        for sub in ["partial", "complete"] {
            for entry in std::fs::read_dir(hub_dir.join(store).join(sub)).unwrap() {
                std::fs::remove_file(entry.unwrap().path()).unwrap();
            }
        }
    }
}

/// The requests of a real session: one machine pushes, another fetches that and pushes its
/// own, and the first fetches that.
struct Session {
    seen: Seen,
    /// The hub's replies, by request.
    replies: BTreeMap<usize, Vec<u8>>,
    calls: Vec<Call>,
    head: Vec<u8>,
    /// The hub's directory as each call starts, `<n>` after the first `n` requests: copying
    /// one is much faster than replaying the requests. Not after every request: a hub is
    /// dozens of files, and while the rest of the suite runs, making thousands of files
    /// takes many times longer than replaying part of a call.
    snapshots: PathBuf,
}

impl Session {
    /// The session recorded in `dir`: its requests, their replies, by request, the head it
    /// ends at, and the hub's snapshots.
    fn load(dir: &Path) -> Self {
        let requests = read_frames(&dir.join("requests"));
        let replies: BTreeMap<usize, Vec<u8>> = read_frames(&dir.join("replies"))
            .into_iter()
            .map(|frame| {
                let (n, reply) = frame.split_at(8);
                (
                    u64::from_le_bytes(n.try_into().unwrap()) as usize,
                    reply.to_vec(),
                )
            })
            .collect();
        Self {
            calls: Call::all(&requests, &replies),
            seen: Seen::new(requests),
            replies,
            head: std::fs::read(dir.join("head")).unwrap(),
            snapshots: dir.join("snapshots"),
        }
    }

    /// A hub in `dir` that has handled the first `n` requests.
    fn hub_after(&self, n: usize, dir: &Path) -> HubService {
        let start = self
            .calls
            .iter()
            .map(|call| call.start)
            .filter(|&start| start <= n)
            .max()
            .unwrap_or(0);
        copy_tree(&self.snapshots.join(start.to_string()), dir);
        let mut hub = HubService::new(HubAdapter::open(dir).unwrap(), dir).unwrap();
        for request in &self.seen.requests[start..n] {
            hub.handle_bytes(request, MAX_PAYLOAD).unwrap();
        }
        hub
    }
}

/// A protocol call in a session: `requests` of them from `start`, uploading its
/// attachments, then making the call, then downloading the reply's attachments.
struct Call {
    start: usize,
    requests: usize,
    request: WireRequest,
    /// The reply, without its attachments.
    reply: Reply<Vec<u8>, ()>,
}

/// As [`Call::describe`] says it, for a failure that picked it.
impl Debug for Call {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.describe())
    }
}

impl Call {
    /// Which call of the session this is, for a note or a failure.
    fn describe(&self) -> String {
        let kind = match self.request {
            Request::Fetch { .. } => "a fetch",
            Request::GetObjects { .. } => "a request for objects",
            Request::Push { .. } => "a push",
        };
        format!(
            "the call is {kind}, {} requests from request {} of the session",
            self.requests, self.start
        )
    }

    /// The calls of a session's requests.
    fn all(requests: &[Vec<u8>], replies: &BTreeMap<usize, Vec<u8>>) -> Vec<Self> {
        let requests: Vec<HubRequest> = requests
            .iter()
            .map(|bytes| Envelope::decode(bytes).unwrap())
            .collect();
        let mut calls = vec![];
        let mut start = 0;
        for (n, request) in requests.iter().enumerate() {
            let HubRequest::Protocol(request) = request else {
                continue;
            };
            let Ok(HubReply::Protocol(reply)) = Envelope::decode(&replies[&n]) else {
                panic!("request {n} of the session failed");
            };
            let downloads = requests[n + 1..]
                .iter()
                .take_while(|request| matches!(request, HubRequest::GetChunk { .. }))
                .count();
            let end = n + 1 + downloads;
            calls.push(Self {
                start,
                requests: end - start,
                request: request.clone(),
                reply: map_reply(reply, |id| id, |_| Ok(())).unwrap(),
            });
            start = end;
        }
        calls
    }

    /// The call as a node makes it, its attachments in files in `dir`.
    fn request(&self, seen: &Seen, dir: &Path) -> Request<OpId, Attachment> {
        map_request(self.request.clone(), OpId::new, |attachment| {
            let bytes = match attachment {
                WireAttachment::None => return Ok(Attachment::None),
                WireAttachment::Haves(ids) => {
                    return Ok(Attachment::Haves(
                        ids.into_iter().map(CommitId::new).collect(),
                    ));
                }
                WireAttachment::Inline(bytes) => bytes,
                WireAttachment::Blob { blob, .. } => seen.contents[&blob].clone(),
            };
            let file = tempfile::NamedTempFile::new_in(dir)?;
            std::fs::write(file.path(), bytes)?;
            Ok(Attachment::bundle(file.into_temp_path()))
        })
        .unwrap()
    }
}

/// The session, recorded once per build of this test binary (see
/// [`musubi_testutil::recorded`]): every test that uses it would otherwise record it again.
fn session() -> &'static Session {
    static SESSION: OnceLock<Session> = OnceLock::new();
    SESSION.get_or_init(|| {
        let base = Path::new(env!("CARGO_TARGET_TMPDIR"));
        Session::load(&musubi_testutil::recorded(base, "faults-session", record))
    })
}

/// Records a session in `dir`, for [`Session::load`].
fn record(dir: &Path) {
    let mut session = None;
    run_local(async {
        let env = TestEnv::new();
        let alpha = env.init_repo("alpha");
        let beta = env.init_repo("beta");
        let hub_dir = env.root().join("hub");
        let network = MemoryNetwork::new(1, MAX_PAYLOAD);
        serve(fresh_hub(&hub_dir), Arc::new(network.connect())).await;
        let link = Link::new(Arc::new(network.connect()), &hub_dir, None);
        let mut alpha_node = driver(&alpha, link.clone());
        let mut beta_node = driver(&beta, link.clone());
        big_commit(&alpha, "from alpha");
        alpha_node.sync().await.unwrap();
        big_commit(&beta, "from beta");
        beta_node.sync().await.unwrap();
        alpha_node.sync().await.unwrap();
        session = Some((
            link.sent(),
            link.replies(),
            alpha_node.known().head.to_bytes(),
        ));
    });
    let (requests, replies, head) = session.unwrap();
    std::fs::create_dir_all(dir).unwrap();
    write_frames(&dir.join("requests"), &requests);
    let replies: Vec<Vec<u8>> = replies
        .into_iter()
        .map(|(n, reply)| [(n as u64).to_le_bytes().as_slice(), &reply].concat())
        .collect();
    write_frames(&dir.join("replies"), &replies);
    std::fs::write(dir.join("head"), &head).unwrap();
    // Replayed, the requests take a fresh hub to the same head, so each snapshot is a
    // state the hub really passes through.
    let snapshots = dir.join("snapshots");
    let calls = Session::load(dir).calls;
    let hub_dir = musubi_testutil::tempdir();
    let hub_dir = hub_dir.path().join("hub");
    let mut hub = fresh_hub(&hub_dir);
    let starts: BTreeSet<usize> = calls.iter().map(|call| call.start).collect();
    copy_tree(&hub_dir, &snapshots.join("0"));
    for (n, request) in requests.iter().enumerate() {
        hub.handle_bytes(request, MAX_PAYLOAD).unwrap();
        if starts.contains(&(n + 1)) {
            copy_tree(&hub_dir, &snapshots.join((n + 1).to_string()));
        }
    }
    assert_eq!(hub.hub().head().head.to_bytes(), head);
}

/// Writes `frames` to one file, each after its length.
fn write_frames(path: &Path, frames: &[Vec<u8>]) {
    let mut bytes = vec![];
    for frame in frames {
        bytes.extend_from_slice(&(frame.len() as u64).to_le_bytes());
        bytes.extend_from_slice(frame);
    }
    std::fs::write(path, bytes).unwrap();
}

fn read_frames(path: &Path) -> Vec<Vec<u8>> {
    let bytes = std::fs::read(path).unwrap();
    let mut rest = bytes.as_slice();
    let mut frames = vec![];
    while !rest.is_empty() {
        let (len, tail) = rest.split_at(8);
        let (frame, tail) = tail.split_at(u64::from_le_bytes(len.try_into().unwrap()) as usize);
        frames.push(frame.to_vec());
        rest = tail;
    }
    frames
}

/// What some requests carried, to build malformed ones from. Each list but `numbers` is in the
/// order its items first appeared, which is the same in every run, so that an index Hegel
/// draws, and replays exactly, names the same item. Sorted by id, it would not: operation ids
/// differ between runs, as jj records each command's arguments, which hold the test's temporary
/// paths, in its operation, and so do the ids of blobs that carry operations, which hash their
/// contents. Commit ids are the same in every run, as `TestEnv` seeds jj's randomness and the
/// times it records, so a `Haves` list, which comes sorted by commit id, comes in the same order.
#[derive(Default)]
struct Seen {
    requests: Vec<Vec<u8>>,
    /// Blobs uploaded or asked for.
    blobs: Vec<BlobId>,
    /// Attachments, and requests sent as blobs, that arrived whole.
    payloads: Vec<Vec<u8>>,
    /// The blobs among them, by id.
    contents: BTreeMap<BlobId, Vec<u8>>,
    pushes: Vec<WireRequest>,
    /// Operation and commit ids.
    ids: Vec<Vec<u8>>,
    /// Offsets, lengths, and totals, smallest first and each once: sizes of what was sent,
    /// which don't depend on any id, so that a drawn index names the same number, and a
    /// smaller one a smaller number.
    numbers: Vec<u64>,
}

/// `item` at the end of `list` unless it is there already.
fn push_new<T: PartialEq>(list: &mut Vec<T>, item: T) {
    if !list.contains(&item) {
        list.push(item);
    }
}

impl Seen {
    fn new(requests: Vec<Vec<u8>>) -> Self {
        let mut seen = Self::default();
        // The chunks of each blob uploaded, and the blobs in the order their uploads began.
        let mut chunks: BTreeMap<BlobId, BTreeMap<u64, Vec<u8>>> = BTreeMap::new();
        let mut uploaded = vec![];
        for bytes in &requests {
            let Ok(request) = Envelope::<HubRequest>::decode(bytes) else {
                continue;
            };
            match request {
                HubRequest::PutChunk {
                    blob,
                    total,
                    offset,
                    data,
                } => {
                    seen.numbers.extend([total, offset]);
                    push_new(&mut seen.blobs, blob);
                    push_new(&mut uploaded, blob);
                    chunks.entry(blob).or_default().insert(offset, data);
                }
                HubRequest::GetChunk { blob, offset, len } => {
                    push_new(&mut seen.blobs, blob);
                    seen.numbers.extend([offset, len]);
                }
                HubRequest::Indirect { blob } => push_new(&mut seen.blobs, blob),
                HubRequest::Protocol(request) => {
                    if let Request::Push { .. } = request {
                        seen.pushes.push(request.clone());
                    }
                    let mut attachments = vec![];
                    map_request(
                        request,
                        |id| push_new(&mut seen.ids, id),
                        |attachment| {
                            attachments.push(attachment);
                            Ok(())
                        },
                    )
                    .unwrap();
                    for attachment in attachments {
                        match attachment {
                            WireAttachment::None => {}
                            WireAttachment::Blob { blob, len } => {
                                push_new(&mut seen.blobs, blob);
                                seen.numbers.push(len);
                            }
                            WireAttachment::Inline(bytes) => seen.payloads.push(bytes),
                            WireAttachment::Haves(ids) => {
                                for id in ids {
                                    push_new(&mut seen.ids, id);
                                }
                            }
                        }
                    }
                }
            }
        }
        for blob in uploaded {
            let mut content = vec![];
            for (offset, data) in &chunks[&blob] {
                let have = content.len() as u64;
                if *offset <= have && offset + data.len() as u64 > have {
                    content.extend_from_slice(&data[usize::try_from(have - offset).unwrap()..]);
                }
            }
            if BlobId::of_bytes(&content) == blob {
                seen.payloads.push(content.clone());
                seen.contents.insert(blob, content);
            }
        }
        seen.numbers.sort_unstable();
        seen.numbers.dedup();
        seen.requests = requests;
        seen
    }
}

/// How `malformed` makes a request no honest node sends.
#[derive(Clone, Copy, Debug)]
enum BadRequest {
    Garbage,
    /// A real request cut short, corrupted, or spliced.
    Mutated,
    PutChunk,
    GetChunk,
    /// A request that arrives as a blob, and is itself malformed or indirect.
    ThroughBlob,
    Protocol,
    /// A listing request routed to a hive instead of the hub.
    Listing,
    /// A real push with one of its bundles damaged.
    DamagedPush,
    /// From a peer of another version, whose name for it can be too long to quote whole.
    OtherVersion,
}

/// Requests no honest node sends, built from what `seen` carried, as requests that fit the
/// transport.
#[hegel::test_helper]
fn malformed(tc: &TestCase, seen: &Seen, heads: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut kinds = vec![BadRequest::Garbage];
    if !seen.requests.is_empty() {
        kinds.push(BadRequest::Mutated);
    }
    kinds.extend([
        BadRequest::PutChunk,
        BadRequest::GetChunk,
        BadRequest::ThroughBlob,
        BadRequest::Protocol,
        BadRequest::Listing,
    ]);
    if !seen.pushes.is_empty() {
        kinds.push(BadRequest::DamagedPush);
    }
    kinds.push(BadRequest::OtherVersion);
    let request_kind = tc.draw(gs::sampled_from(kinds));
    let request = match request_kind {
        BadRequest::Garbage => tc.draw_named("garbage", gs::binary().max_size(64)),
        BadRequest::Mutated => mutate(tc, pick(tc, "request", &seen.requests), seen),
        BadRequest::PutChunk => {
            let data = tc.draw(gs::binary().max_size(256));
            encode(HubRequest::PutChunk {
                blob: blob(tc, seen),
                total: number(tc, seen),
                offset: number(tc, seen),
                data,
            })
        }
        BadRequest::GetChunk => encode(HubRequest::GetChunk {
            blob: blob(tc, seen),
            offset: number(tc, seen),
            len: number(tc, seen),
        }),
        BadRequest::ThroughBlob => {
            let indirect = seen.requests.is_empty() || tc.draw_named("indirect", gs::booleans());
            let inner = if indirect {
                encode(HubRequest::Indirect {
                    blob: blob(tc, seen),
                })
            } else {
                mutate(tc, pick(tc, "request", &seen.requests), seen)
            };
            tc.note(&format!(
                "the hub is sent, as a blob, {}",
                describe_request(&inner)
            ));
            return as_blob(&inner);
        }
        BadRequest::Protocol => encode(HubRequest::Protocol(protocol(tc, seen, heads))),
        BadRequest::Listing => Envelope::encode(HubWideRequest::List {
            after: Some(tc.draw(gs::text().max_size(64)).into()),
        })
        .unwrap(),
        BadRequest::DamagedPush => encode(HubRequest::Protocol(damaged_push(tc, seen))),
        BadRequest::OtherVersion => {
            let version = tc.draw(gs::integers::<u32>());
            let jj_lib = tc.draw(gs::text().max_size(8));
            let repeats = tc.draw(gs::integers::<usize>().min_value(1).max_value(MAX_PAYLOAD));
            let release = tc.draw(gs::text().max_size(8));
            postcard::to_stdvec(&Envelope {
                protocol: version,
                jj_lib: jj_lib.repeat(repeats),
                release,
                body: HubRequest::Protocol(protocol(tc, seen, heads)),
            })
            .unwrap()
        }
    };
    tc.note(&format!("the hub is sent {}", describe_request(&request)));
    if request.len() <= MAX_PAYLOAD {
        vec![request]
    } else {
        as_blob(&request)
    }
}

/// How `malformed_reply` makes a reply no honest hub sends, when it isn't the real reply with
/// its numbers wrong.
#[derive(Clone, Copy, Debug)]
enum BadReply {
    Garbage,
    /// The real reply, cut short, corrupted, or spliced.
    Mutated,
    /// The reply to another request, as from a hub that mixed them up.
    Another,
    ChunkAck,
    Indirect,
    /// A page of hives or an acknowledgement of a report sent to the wrong caller.
    HubWide,
    /// A reply of another kind: an error, no hive, or a removed one.
    Other,
    /// From a hub of another version.
    OtherVersion,
}

/// What a reply of another kind is.
#[derive(Clone, Copy, Debug)]
enum OtherReply {
    Error,
    NoHive,
    Removed,
}

/// A reply no honest hub sends to request `n` of the session, built from what the session
/// carried. Half the time it is the real reply with its numbers wrong: an acknowledgement of
/// any amount, a chunk of any total or the wrong data, an indirect reply or attachments of
/// any length, as the code that reads them takes on trust. Otherwise it is the real reply
/// corrupted, the reply to another request, a reply of another kind, garbage, or a reply
/// from another version.
#[hegel::test_helper]
fn malformed_reply(tc: &TestCase, session: &Session, n: usize) -> Vec<u8> {
    let seen = &session.seen;
    let encode = |reply| Envelope::encode(reply).unwrap();
    let real = session.replies.get(&n);
    let numbers_wrong = real.is_some() && tc.draw_named("numbers_wrong", gs::booleans());
    if numbers_wrong {
        return encode(match Envelope::decode(real.unwrap()).unwrap() {
            HubReply::ChunkAck { .. } => {
                let complete = tc.draw(gs::booleans());
                HubReply::ChunkAck {
                    received: number(tc, seen),
                    complete,
                }
            }
            HubReply::Chunk { total, data } => {
                let other_total = tc.draw(gs::booleans());
                HubReply::Chunk {
                    total: if other_total { number(tc, seen) } else { total },
                    data: mutate(tc, &data, seen),
                }
            }
            HubReply::Indirect { blob, .. } => HubReply::Indirect {
                blob,
                len: number(tc, seen),
            },
            HubReply::Protocol(reply) => HubReply::Protocol(damaged_reply(tc, seen, reply)),
            other => other,
        });
    }
    let mut kinds = vec![BadReply::Garbage];
    if real.is_some() {
        kinds.push(BadReply::Mutated);
    }
    kinds.extend([
        BadReply::Another,
        BadReply::ChunkAck,
        BadReply::Indirect,
        BadReply::Other,
        BadReply::HubWide,
        BadReply::OtherVersion,
    ]);
    let reply_kind = tc.draw(gs::sampled_from(kinds));
    match reply_kind {
        BadReply::Garbage => tc.draw_named("garbage", gs::binary().max_size(64)),
        BadReply::Mutated => mutate(tc, real.unwrap(), seen),
        BadReply::Another => {
            (*pick(tc, "reply", &session.replies.values().collect::<Vec<_>>())).clone()
        }
        BadReply::ChunkAck => {
            let complete = tc.draw(gs::booleans());
            encode(HubReply::ChunkAck {
                received: number(tc, seen),
                complete,
            })
        }
        BadReply::Indirect => encode(HubReply::Indirect {
            blob: blob(tc, seen),
            len: number(tc, seen),
        }),
        BadReply::HubWide => {
            let reply = if tc.draw(gs::booleans()) {
                HubWideReply::Hives {
                    hives: vec![],
                    more: true,
                }
            } else if tc.draw(gs::booleans()) {
                let name = tc
                    .draw(gs::booleans())
                    .then(|| tc.draw(gs::text().max_size(64)));
                HubWideReply::Changed(name)
            } else {
                HubWideReply::Reported {
                    id: tc.draw(gs::text().max_size(64)).into(),
                    name: tc.draw(gs::text().max_size(64)),
                }
            };
            Envelope::encode(reply).unwrap()
        }
        BadReply::Other => {
            let other_reply = tc.draw(gs::sampled_from(vec![
                OtherReply::Error,
                OtherReply::NoHive,
                OtherReply::Removed,
            ]));
            encode(match other_reply {
                OtherReply::Error => {
                    let message = tc.draw(gs::text().max_size(64));
                    HubReply::Error(message)
                }
                OtherReply::NoHive => HubReply::NoHive,
                OtherReply::Removed => HubReply::Removed,
            })
        }
        BadReply::OtherVersion => {
            let version = tc.draw(gs::integers::<u32>());
            let jj_lib = tc.draw(gs::text().max_size(8));
            let release = tc.draw(gs::text().max_size(8));
            postcard::to_stdvec(&Envelope {
                protocol: version,
                jj_lib,
                release,
                body: HubReply::NoHive,
            })
            .unwrap()
        }
    }
}

/// What `damaged_reply` does to an attachment.
#[derive(Clone, Copy, Debug)]
enum AttachmentDamage {
    Keep,
    /// The same blob, of any length.
    OtherLen,
    /// Another blob, of any length.
    OtherBlob,
    /// A real bundle, cut short or corrupted, inline.
    Inline,
}

/// `reply` with each attachment as it was, another blob or the same one of any length, or a
/// real bundle cut short or corrupted.
#[hegel::test_helper]
fn damaged_reply(tc: &TestCase, seen: &Seen, reply: WireReply) -> WireReply {
    map_reply(
        reply,
        |id| id,
        |attachment| {
            // Kept twice where it is no blob, as a draw that fell through was kept.
            let mut damages = vec![AttachmentDamage::Keep];
            if matches!(attachment, WireAttachment::Blob { .. }) {
                damages.push(AttachmentDamage::OtherLen);
            } else {
                damages.push(AttachmentDamage::Keep);
            }
            damages.push(AttachmentDamage::OtherBlob);
            if !seen.payloads.is_empty() {
                damages.push(AttachmentDamage::Inline);
            }
            let damage = tc.draw(gs::sampled_from(damages));
            Ok(match (damage, attachment) {
                (AttachmentDamage::OtherLen, WireAttachment::Blob { blob, .. }) => {
                    WireAttachment::Blob {
                        blob,
                        len: number(tc, seen),
                    }
                }
                (AttachmentDamage::OtherBlob, _) => WireAttachment::Blob {
                    blob: blob(tc, seen),
                    len: number(tc, seen),
                },
                (AttachmentDamage::Inline, _) => {
                    WireAttachment::Inline(mutate(tc, pick(tc, "payload", &seen.payloads), seen))
                }
                (_, attachment) => attachment,
            })
        },
    )
    .unwrap()
}

/// A real push with its bundles inline, one of them damaged: cut short, as by a connection
/// that died partway through its upload, or corrupted.
#[hegel::test_helper]
fn damaged_push(tc: &TestCase, seen: &Seen) -> WireRequest {
    let damaged = tc.draw(gs::integers::<usize>().max_value(1));
    let mut n = 0;
    map_request(
        pick(tc, "push", &seen.pushes).clone(),
        |id| id,
        |attachment| {
            let bytes = match attachment {
                WireAttachment::Inline(bytes) => bytes,
                WireAttachment::Blob { blob, .. } if seen.contents.contains_key(&blob) => {
                    seen.contents[&blob].clone()
                }
                other => return Ok(other),
            };
            let damage = n == damaged;
            n += 1;
            Ok(WireAttachment::Inline(if damage {
                mutate(tc, &bytes, seen)
            } else {
                bytes
            }))
        },
    )
    .unwrap()
}

/// Which protocol request `protocol` makes.
#[derive(Clone, Copy, Debug)]
enum ProtocolKind {
    Fetch,
    GetObjects,
    Push,
}

/// A protocol request with ids and attachments drawn from what `seen` carried and the
/// hub's `heads`, or made up.
#[hegel::test_helper]
fn protocol(tc: &TestCase, seen: &Seen, heads: &[Vec<u8>]) -> WireRequest {
    let ids = |tc: &TestCase| {
        let count = tc.draw(gs::integers::<usize>().max_value(3));
        (0..count).map(|_| id(tc, seen, heads)).collect()
    };
    let protocol_kind = tc.draw(gs::sampled_from(vec![
        ProtocolKind::Fetch,
        ProtocolKind::GetObjects,
        ProtocolKind::Push,
    ]));
    match protocol_kind {
        ProtocolKind::Fetch => Request::Fetch {
            base: id(tc, seen, heads),
            haves: attachment(tc, seen, heads),
        },
        ProtocolKind::GetObjects => Request::GetObjects {
            for_ops: ids(tc),
            base: id(tc, seen, heads),
            haves: attachment(tc, seen, heads),
        },
        ProtocolKind::Push => Request::Push {
            ops: ids(tc),
            ops_attachment: attachment(tc, seen, heads),
            objects: attachment(tc, seen, heads),
            expected: id(tc, seen, heads),
            new: id(tc, seen, heads),
        },
    }
}

/// What `attachment` makes.
#[derive(Clone, Copy, Debug)]
enum AttachmentKind {
    None,
    /// A real bundle cut short or corrupted.
    Inline,
    Blob,
    Haves,
}

#[hegel::test_helper]
fn attachment(tc: &TestCase, seen: &Seen, heads: &[Vec<u8>]) -> WireAttachment {
    let mut kinds = vec![AttachmentKind::None];
    if !seen.payloads.is_empty() {
        kinds.push(AttachmentKind::Inline);
    }
    kinds.extend([AttachmentKind::Blob, AttachmentKind::Haves]);
    let attachment_kind = tc.draw(gs::sampled_from(kinds));
    match attachment_kind {
        AttachmentKind::None => WireAttachment::None,
        AttachmentKind::Inline => {
            WireAttachment::Inline(mutate(tc, pick(tc, "payload", &seen.payloads), seen))
        }
        AttachmentKind::Blob => WireAttachment::Blob {
            blob: blob(tc, seen),
            len: number(tc, seen),
        },
        AttachmentKind::Haves => {
            let count = tc.draw(gs::integers::<usize>().max_value(3));
            WireAttachment::Haves((0..count).map(|_| id(tc, seen, heads)).collect())
        }
    }
}

/// What `mutate` does wrong to bytes.
#[derive(Clone, Copy, Debug)]
enum Damage {
    /// Cut short, as by a connection that died partway.
    Cut,
    /// One bit flipped.
    Flip,
    /// A length gone wrong: postcard's are varints, a bundle's little-endian u64s.
    Length,
    Insert,
    Drop,
}

/// `bytes` with up to three things gone wrong.
#[hegel::test_helper]
fn mutate(tc: &TestCase, bytes: &[u8], seen: &Seen) -> Vec<u8> {
    let mut bytes = bytes.to_vec();
    let edits = tc.draw(gs::integers::<usize>().min_value(1).max_value(3));
    for _ in 0..edits {
        let edit_at = tc.draw(gs::integers::<usize>().max_value(bytes.len()));
        let mut kinds = vec![Damage::Cut];
        if edit_at < bytes.len() {
            kinds.push(Damage::Flip);
        }
        kinds.extend([Damage::Length, Damage::Insert, Damage::Drop]);
        let damage = tc.draw(gs::sampled_from(kinds));
        match damage {
            Damage::Cut => {
                tc.note(&format!("cut {} bytes at {edit_at}", bytes.len()));
                bytes.truncate(edit_at);
            }
            Damage::Flip => {
                let bit = tc.draw(gs::integers::<u8>().max_value(7));
                tc.note(&format!("flip bit {bit} of byte {edit_at}"));
                bytes[edit_at] ^= 1 << bit;
            }
            Damage::Length => {
                let value = number(tc, seen).to_le_bytes();
                let end = (edit_at + 8).min(bytes.len());
                tc.note(&format!("overwrite {edit_at}..{end} with {value:02x?}"));
                bytes[edit_at..end].copy_from_slice(&value[..end - edit_at]);
            }
            Damage::Insert => {
                let inserted = tc.draw(gs::binary().max_size(16));
                tc.note(&format!("insert {inserted:02x?} at {edit_at}"));
                bytes.splice(edit_at..edit_at, inserted);
            }
            Damage::Drop => {
                let end = tc.draw(
                    gs::integers::<usize>()
                        .min_value(edit_at)
                        .max_value(bytes.len()),
                );
                tc.note(&format!("drop {edit_at}..{end}"));
                bytes.drain(edit_at..end);
            }
        }
    }
    bytes
}

/// What `number` makes.
#[derive(Clone, Copy, Debug)]
enum NumberKind {
    Extreme,
    /// Next to one `seen` carried.
    Near,
    Any,
}

/// An offset, length, or total: an extreme, one next to a number `seen` carried, or any.
#[hegel::test_helper]
fn number(tc: &TestCase, seen: &Seen) -> u64 {
    let mut kinds = vec![NumberKind::Extreme];
    if !seen.numbers.is_empty() {
        kinds.push(NumberKind::Near);
    }
    kinds.push(NumberKind::Any);
    let number_kind = tc.draw(gs::sampled_from(kinds));
    match number_kind {
        NumberKind::Extreme => tc.draw_named(
            "extreme",
            gs::sampled_from(vec![
                0,
                1,
                u64::from(u32::MAX),
                u64::MAX / 2,
                u64::MAX - 1,
                u64::MAX,
            ]),
        ),
        NumberKind::Near => {
            let near = *pick(tc, "number", &seen.numbers);
            let delta = tc.draw(gs::integers::<i64>().min_value(-2).max_value(2));
            near.wrapping_add_signed(delta)
        }
        NumberKind::Any => tc.draw_named("any", gs::integers::<u64>()),
    }
}

#[hegel::test_helper]
fn blob(tc: &TestCase, seen: &Seen) -> BlobId {
    let seen_one = !seen.blobs.is_empty() && tc.draw_named("seen_blob", gs::booleans());
    if seen_one {
        *pick(tc, "blob", &seen.blobs)
    } else {
        let content = tc.draw(gs::binary().max_size(8));
        BlobId::of_bytes(&content)
    }
}

/// What `id` makes.
#[derive(Clone, Copy, Debug)]
enum IdKind {
    /// One of the hub's `heads`.
    Head,
    /// One `seen` carried.
    Seen,
    /// As long as an id of some kind, so that it gets past checks of length: a commit's
    /// (SHA-1), a SHA-256 hash, which gix also reads as a commit's, or an operation's.
    Sized,
    Any,
}

#[hegel::test_helper]
fn id(tc: &TestCase, seen: &Seen, heads: &[Vec<u8>]) -> Vec<u8> {
    let mut kinds = vec![];
    if !heads.is_empty() {
        kinds.push(IdKind::Head);
    }
    if !seen.ids.is_empty() {
        kinds.push(IdKind::Seen);
    }
    kinds.extend([IdKind::Sized, IdKind::Any]);
    let id_kind = tc.draw(gs::sampled_from(kinds));
    match id_kind {
        IdKind::Head => pick(tc, "head", heads).clone(),
        IdKind::Seen => pick(tc, "id", &seen.ids).clone(),
        IdKind::Sized => {
            let len = tc.draw(gs::sampled_from(vec![20, 32, 64]));
            tc.draw_named("sized_id", gs::binary().min_size(len).max_size(len))
        }
        IdKind::Any => tc.draw_named("garbage_id", gs::binary().max_size(70)),
    }
}

/// `bytes` of a request as a note says it: what kind it is and what is in it, with ids and
/// blobs by their first bytes and bundles by their length.
fn describe_request(bytes: &[u8]) -> String {
    match Envelope::<HubRequest>::decode(bytes) {
        Ok(HubRequest::Protocol(request)) => {
            let request = map_request(
                request,
                |id| hex(&id),
                |attachment| Ok(describe_attachment(&attachment)),
            );
            brief(&format!("{:?}", request.unwrap()))
        }
        Ok(HubRequest::Indirect { blob }) => format!("an indirect request for {}", hex(&blob.0)),
        Ok(HubRequest::PutChunk {
            blob,
            total,
            offset,
            data,
        }) => format!(
            "a chunk of {} bytes at {offset} of a blob {} of {total} bytes",
            data.len(),
            hex(&blob.0)
        ),
        Ok(HubRequest::GetChunk { blob, offset, len }) => format!(
            "a request for {len} bytes at {offset} of a blob {}",
            hex(&blob.0)
        ),
        Err(err) => undecodable(bytes, &err),
    }
}

/// `bytes` of a reply, as [`describe_request`] says a request.
fn describe_reply(bytes: &[u8]) -> String {
    match Envelope::<HubReply>::decode(bytes) {
        Ok(HubReply::Protocol(reply)) => {
            let reply = map_reply(
                reply,
                |id| hex(&id),
                |attachment| Ok(describe_attachment(&attachment)),
            );
            brief(&format!("{:?}", reply.unwrap()))
        }
        Ok(HubReply::Indirect { blob, len }) => {
            format!(
                "an indirect reply naming a blob {} of {len} bytes",
                hex(&blob.0)
            )
        }
        Ok(HubReply::ChunkAck { received, complete }) => {
            format!("an acknowledgement of {received} bytes, complete: {complete}")
        }
        Ok(HubReply::Chunk { total, data }) => {
            format!("a chunk of {} bytes of a blob of {total} bytes", data.len())
        }
        Ok(other @ (HubReply::Error(_) | HubReply::NoHive | HubReply::Removed)) => {
            brief(&format!("{other:?}"))
        }
        Err(err) => undecodable(bytes, &err),
    }
}

fn describe_attachment(attachment: &WireAttachment) -> String {
    match attachment {
        WireAttachment::None => "no attachment".to_owned(),
        WireAttachment::Blob { blob, len } => format!("a blob {} of {len} bytes", hex(&blob.0)),
        WireAttachment::Inline(bytes) => format!("{} bytes inline", bytes.len()),
        WireAttachment::Haves(ids) => format!("{} haves", ids.len()),
    }
}

fn undecodable(bytes: &[u8], err: &anyhow::Error) -> String {
    format!(
        "{} bytes that don't decode, {}: {}",
        bytes.len(),
        brief(&format!("{err:#}")),
        hex(bytes)
    )
}

/// The first bytes of `bytes` in hex, and how many there are.
fn hex(bytes: &[u8]) -> String {
    const SHOWN: usize = 8;
    let mut head = String::new();
    for byte in bytes.iter().take(SHOWN) {
        write!(head, "{byte:02x}").unwrap();
    }
    if bytes.len() > SHOWN {
        format!("{head}..({} bytes)", bytes.len())
    } else {
        head
    }
}

/// `text` cut to a few hundred characters, for a note.
pub(crate) fn brief(text: &str) -> String {
    const LIMIT: usize = 600;
    match text.char_indices().nth(LIMIT) {
        Some((end, _)) => format!("{}...", &text[..end]),
        None => text.to_owned(),
    }
}

/// One of `items`, for the generators here and in [`crate::lies`]. A failure prints it as
/// `name`, by its `Debug` cut short as a note is, rather than as its index: one name for every
/// call, numbered, so it must not be the name of a draw in a test's own body.
pub(crate) fn pick<'a, T: Debug + Sync>(tc: &TestCase, name: &str, items: &'a [T]) -> &'a T {
    let items: Vec<&T> = items.iter().collect();
    let printed = gs::sampled_from(items)
        .print_with(|item, printer| printer.text(&brief(&format!("{item:?}"))));
    tc.draw_named(name, printed)
}

fn encode(request: HubRequest) -> Vec<u8> {
    Envelope::encode(request).unwrap()
}

/// `bytes` uploaded as a blob, then sent as an indirect request.
fn as_blob(bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut requests = upload(bytes);
    requests.push(encode(HubRequest::Indirect {
        blob: BlobId::of_bytes(bytes),
    }));
    requests
}

/// The requests that upload `bytes` as a blob.
fn upload(bytes: &[u8]) -> Vec<Vec<u8>> {
    let blob = BlobId::of_bytes(bytes);
    let chunk = chunk_size(MAX_PAYLOAD);
    bytes
        .chunks(chunk)
        .enumerate()
        .map(|(i, data)| {
            encode(HubRequest::PutChunk {
                blob,
                total: bytes.len() as u64,
                offset: (i * chunk) as u64,
                data: data.to_vec(),
            })
        })
        .collect()
}

/// Makes `fetch`, returning the blob the objects it brings travel as.
fn prepare(hub: &mut HubService, fetch: &[u8]) -> (BlobId, u64) {
    let (reply, _) = hub.handle_bytes(fetch, MAX_PAYLOAD).unwrap();
    let Ok(HubReply::Protocol(reply)) = Envelope::decode(&reply) else {
        panic!("the fetch failed");
    };
    // Operation metadata can make the operations travel as a blob too. These tests
    // exercise the large objects bundle, independently of the operations' encoding size.
    match reply {
        Reply::Fetched {
            objects: WireAttachment::Blob { blob, len },
            ..
        } => (blob, len),
        other => panic!("the fetch's reply has no objects blob: {other:?}"),
    }
}

/// The chunk of `blob` at `offset`, as a node asks for it.
fn chunk(hub: &mut HubService, blob: BlobId, offset: u64) -> Vec<u8> {
    let request = encode(HubRequest::GetChunk {
        blob,
        offset,
        len: chunk_size(MAX_PAYLOAD) as u64,
    });
    let (reply, _) = hub
        .handle_bytes(&request, MAX_PAYLOAD)
        .unwrap_or_else(|err| panic!("the chunk at {offset}: {err:#}"));
    match Envelope::decode(&reply).unwrap() {
        HubReply::Chunk { data, .. } => data,
        other => panic!("asked for a chunk, got {other:?}"),
    }
}

/// Downloads all of `blob`, a chunk at a time.
fn download(hub: &mut HubService, blob: BlobId, len: u64) -> Vec<u8> {
    let mut content = vec![];
    while (content.len() as u64) < len {
        let data = chunk(hub, blob, content.len() as u64);
        assert!(!data.is_empty(), "the blob ends early");
        content.extend(data);
    }
    assert_eq!(BlobId::of_bytes(&content), blob);
    content
}

/// The ids a malformed request most needs to get anywhere: the hub's head, the root, and
/// where the session left the head.
fn heads(hub: &HubService, session: &Session) -> Vec<Vec<u8>> {
    let canonical = hub.hub().store().canonical();
    vec![
        hub.hub().head().head.to_bytes(),
        canonical.root_operation_id().0.to_bytes(),
        session.head.clone(),
    ]
}

/// The head moves only forward, to an operation whose closure the hub has (HubMonotone and
/// HubClosed, docs/internals/protocol.md).
fn check_head(hub: &HubService, before: &Head<OpId>) {
    let adapter = hub.hub();
    let Head { seq, head } = adapter.head();
    if head == before.head {
        assert_eq!(seq, before.seq);
    } else {
        assert!(
            seq > before.seq,
            "the head's seq went from {} to {seq}",
            before.seq
        );
        assert!(
            adapter
                .store()
                .canonical()
                .is_ancestor_of(
                    &CanonicalOp(before.head.clone()),
                    &CanonicalOp(head.clone())
                )
                .unwrap(),
            "the head moved to an operation that doesn't descend from it"
        );
    }
    assert!(
        matches!(adapter.check_push(&head).unwrap(), PushCheck::Extends(_)),
        "the head's closure is incomplete"
    );
}

fn fresh_hub(dir: &Path) -> HubService {
    let adapter = HubAdapter::init(dir, Backend::GIT).unwrap();
    HubService::new(adapter, dir).unwrap()
}

/// Starts `service` answering on `transport`, once it is listening.
async fn serve(service: HubService, transport: Arc<dyn Transport>) {
    let (ready, listening) = tokio::sync::oneshot::channel();
    tokio::task::spawn_local(async move {
        serve_hive(service, transport, (RPC, HEAD), || ready.send(()).unwrap())
            .await
            .unwrap();
    });
    listening.await.unwrap();
}

fn driver(repo: &TestRepo, transport: Arc<dyn Transport>) -> NodeDriver {
    let mut node = NodeRepo::open(&repo.repo_path(), &repo.settings()).unwrap();
    node.create_join_operation(&format!("musubi: {} joins", repo.machine()))
        .unwrap();
    let blobs = repo.repo_path().join("musubi/blobs");
    let remote = RemoteHub::new(transport, RPC.into(), &blobs, TIMEOUT).unwrap();
    NodeDriver::new(node, remote).unwrap()
}

/// Commits a file of incompressible content, several windows of chunks long.
fn big_commit(repo: &TestRepo, message: &str) {
    let mut bytes = vec![0; 48 * 1024];
    blake3::Hasher::new()
        .update(message.as_bytes())
        .finalize_xof()
        .fill(&mut bytes);
    std::fs::write(repo.path().join(message.replace(' ', "-")), bytes).unwrap();
    repo.jj(&["commit", "-m", message]);
}

fn visible(repo: &TestRepo) -> String {
    let output = repo.jj(&[
        "log",
        "--no-graph",
        "-r",
        "all()",
        "-T",
        "commit_id ++ \" \" ++ description.first_line() ++ \"\\n\"",
    ]);
    // Concurrent commits can have different valid topological enumeration orders.
    let mut rows: Vec<_> = output.lines().collect();
    rows.sort_unstable();
    rows.join("\n")
}

fn run_local(future: impl Future<Output = ()>) {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    tokio::task::LocalSet::new().block_on(&runtime, future);
}

/// [`run_local`], on Tokio's paused clock, which jumps ahead whenever every task waits for it.
fn run_paused(future: impl Future<Output = ()>) {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .start_paused(true)
        .build()
        .unwrap();
    tokio::task::LocalSet::new().block_on(&runtime, future);
}
