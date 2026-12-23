//! Recovery through the production worker, after a push has changed real hub storage.

#![allow(clippy::unwrap_used)]

use std::sync::atomic::AtomicBool;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
use std::time::Duration;

use futures::FutureExt as _;
use jj_lib::object_id::ObjectId as _;
use musubi_core::message::Reply;
use musubi_core::message::Request;
use musubi_hub::hub_dir::JoinChoice;
use musubi_hub::hub_dir::JoinRequest;
use musubi_jj::node::NodeRepo;
use musubi_jj::objects::Backend;
use musubi_jj::op_id::CanonicalOp;
use musubi_testutil::TestEnv;
use musubi_testutil::TestRepo;
use musubi_transport::MemoryNetwork;
use musubi_transport::Subscription;
use musubi_transport::TransportError;

use super::*;
use crate::driver::NodeDriver;
use crate::remote::RemoteHub;
use crate::wire::HeadNotice;
use crate::wire::HubRequest;
use crate::wire::WireAttachment;

const TIMEOUT: Duration = Duration::from_secs(10);
const INJECTED: &str = "injected panic after accepting a head";

/// Per-worker hooks, absent outside unit tests. No storage or repository state is faked.
#[derive(Default)]
pub(super) struct WorkerHooks {
    opens: AtomicUsize,
    /// Whether to panic once the hub accepts a head.
    armed: AtomicBool,
    accepted: Mutex<Option<(u64, OpId)>>,
    /// How many protocol requests the hub has worked out an answer to, as of the reply it
    /// last sent.
    afresh: AtomicU64,
}

impl WorkerHooks {
    pub(super) fn opened(&self) {
        self.opens.fetch_add(1, Ordering::SeqCst);
    }

    pub(super) fn handled(&self, service: &HubService, notice: Option<&HeadNotice>) {
        self.afresh.store(service.afresh(), Ordering::SeqCst);
        if notice.is_some() && self.armed.swap(false, Ordering::SeqCst) {
            let (seq, head) = service.hub().store().head();
            *self.accepted.lock().unwrap() = Some((seq, head.clone()));
            panic!("{INJECTED}");
        }
    }
}

/// Holds hive `hive`'s thread on the next request it takes, until released.
pub(super) struct Hold {
    hive: String,
    /// Whether the thread is held, and whether it has been released.
    state: Mutex<(bool, bool)>,
    changed: std::sync::Condvar,
}

impl Hold {
    fn new(hive: &str) -> Self {
        Self {
            hive: hive.to_owned(),
            state: Mutex::new((false, false)),
            changed: std::sync::Condvar::new(),
        }
    }

    pub(super) fn wait(&self, hive: &HiveId) {
        if hive.as_str() != self.hive {
            return;
        }
        let mut state = self.state.lock().unwrap();
        state.0 = true;
        self.changed.notify_all();
        while !state.1 {
            state = self.changed.wait(state).unwrap();
        }
    }

    async fn held(self: &Arc<Self>) {
        let hold = self.clone();
        tokio::task::spawn_blocking(move || {
            let state = hold.state.lock().unwrap();
            drop(hold.changed.wait_while(state, |state| !state.0).unwrap());
        })
        .await
        .unwrap();
    }

    fn release(&self) {
        self.state.lock().unwrap().1 = true;
        self.changed.notify_all();
    }
}

struct RunningWorker {
    worker: Worker,
    forward: tokio::task::JoinHandle<()>,
}

impl RunningWorker {
    async fn start(
        server: &HubServer,
        network: &MemoryNetwork,
        hive: &str,
        recovery: Option<Arc<WorkerHooks>>,
    ) -> Self {
        let transport: Arc<dyn Transport> = Arc::new(network.connect());
        let mut incoming = transport.subscribe(&rpc_subject(hive)).await.unwrap();
        let id = HiveId::from(hive.to_owned());
        let dir = server.lock().hive_dir(&id).unwrap().to_owned();
        let worker = spawn_worker(
            id,
            dir,
            server.hubs.clone(),
            server.activity.clone(),
            transport,
            recovery,
            None,
        );
        let requests = worker.requests.clone();
        // Route to this worker alone: HubServer's fallback cannot hide a stopped thread.
        let forward = tokio::spawn(async move {
            while let Some(message) = incoming.next().await {
                if requests.send(message).is_err() {
                    break;
                }
            }
        });
        Self { worker, forward }
    }

    async fn stop(self) {
        self.forward.abort();
        drop(self.forward.await);
        drop(self.worker.requests);
        tokio::task::spawn_blocking(move || self.worker.thread.join().unwrap())
            .await
            .unwrap();
    }
}

async fn create_hive(server: &HubServer, repo: &TestRepo) -> String {
    let node = NodeRepo::open(&repo.repo_path(), &repo.settings()).unwrap();
    let summary = node.join_summary().unwrap();
    let request = HubWideRequest::Join(JoinRequest {
        backend: summary.backend,
        clone_config: Default::default(),
        remote_bindings: std::collections::BTreeMap::new(),
        remotes: vec![],
        dir_name: repo.machine().to_owned(),
        roots: summary.roots.iter().map(|id| id.hex()).collect(),
        remote_targets: vec![],
        machine: node.machine().key().to_owned(),
        choice: JoinChoice::Create(Some(repo.machine().to_owned())),
    });
    match server.handle_hub_wide(&Envelope::encode(request).unwrap(), 1024 * 1024) {
        HubWideReply::Joined(joined) => joined.hive.id.into_string(),
        other => panic!("expected a new hive, got {other:?}"),
    }
}

fn driver(repo: &TestRepo, transport: Arc<dyn Transport>, hive: &str) -> NodeDriver {
    let mut node = NodeRepo::open(&repo.repo_path(), &repo.settings())
        .unwrap()
        .with_repo_config(Some(repo.repo_config_path()));
    node.create_join_operation("musubi: join").unwrap();
    let remote = RemoteHub::new(
        transport,
        rpc_subject(hive),
        &repo.repo_path().join("musubi/blobs"),
        TIMEOUT,
    )
    .unwrap();
    NodeDriver::new(node, remote).unwrap()
}

/// Recording a newly configured timeout is one maintenance pass and one push.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn sync_counts_maintenance_and_its_push() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    alpha.jj(&["commit", "-m", "first"]);
    let dir = env.root().join("hub");
    std::fs::create_dir(&dir).unwrap();
    let server = HubServer::open(&dir).unwrap();
    let hive = create_hive(&server, &alpha).await;
    let network = MemoryNetwork::new(1, 1024 * 1024);
    let worker = RunningWorker::start(&server, &network, &hive, None).await;
    let mut node = driver(&alpha, Arc::new(network.connect()), &hive);
    node.sync().await.unwrap();
    let seq = node.known().seq;
    alpha.jj(&["config", "set", "--repo", "musubi.forget-after", "1h"]);
    assert_eq!(node.sync().await.unwrap(), 2);
    assert_eq!(node.known().seq, seq + 1);
    assert_eq!(node.sync().await.unwrap(), 0);
    worker.stop().await;
}

/// A node's link to a hub that takes longer than the node's timeout to work out the answer
/// to any protocol request, as to a fetch or a push of a large history: the reply to each it
/// works out comes too late.
struct SlowHub {
    inner: Arc<dyn Transport>,
    hooks: Arc<WorkerHooks>,
    late: AtomicUsize,
    /// Of those, requests too large to send whole.
    late_uploaded: AtomicUsize,
}

#[async_trait::async_trait]
impl Transport for SlowHub {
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
        // The node sends one request at a time, and the hub answers one at a time.
        let before = self.hooks.afresh.load(Ordering::SeqCst);
        let uploaded = matches!(
            Envelope::<HubRequest>::decode(&payload),
            Ok(HubRequest::Indirect { .. })
        );
        let reply = self.inner.request(subject, payload, timeout).await?;
        if self.hooks.afresh.load(Ordering::SeqCst) > before {
            self.late.fetch_add(1, Ordering::SeqCst);
            if uploaded {
                self.late_uploaded.fetch_add(1, Ordering::SeqCst);
            }
            return Err(TransportError::Timeout);
        }
        Ok(reply)
    }
}

/// A hub that takes longer than a node's timeout to answer a push or a fetch, as for a large
/// history, still gets the node synced: the node asks again, and the hub answers the repeat
/// with the reply it worked out, rather than working it out again and missing the timeout
/// every time (issue 124). Without either, the first sync fails. Messages are small, so that
/// requests, replies and what they carry travel as blobs, and the node must upload them again.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_hub_slower_than_the_timeout_still_syncs() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    alpha.write_file("work", "a large history\n");
    alpha.jj(&["commit", "-m", "a large history"]);
    let dir = env.root().join("hub");
    std::fs::create_dir(&dir).unwrap();
    let server = HubServer::open(&dir).unwrap();
    let hive = create_hive(&server, &alpha).await;
    let network = MemoryNetwork::new(1, 256);
    let hooks = Arc::new(WorkerHooks::default());
    let worker = RunningWorker::start(&server, &network, &hive, Some(hooks.clone())).await;
    let link = Arc::new(SlowHub {
        inner: Arc::new(network.connect()),
        hooks,
        late: AtomicUsize::new(0),
        late_uploaded: AtomicUsize::new(0),
    });

    // alpha's sync pushes, beta's fetches what it pushed and pushes its own, and alpha's
    // fetches that.
    let mut alpha_driver = driver(&alpha, link.clone(), &hive);
    alpha_driver.sync().await.unwrap();
    let beta = env.init_repo("beta");
    let mut beta_driver = driver(&beta, link.clone(), &hive);
    beta_driver.sync().await.unwrap();
    alpha_driver.sync().await.unwrap();
    assert_eq!(alpha_driver.known(), beta_driver.known());
    assert_eq!(
        beta.jj(&[
            "file",
            "show",
            "work",
            "-r",
            "description(substring:'large')"
        ]),
        "a large history\n"
    );
    assert!(link.late.load(Ordering::SeqCst) >= 3);
    assert!(link.late_uploaded.load(Ordering::SeqCst) >= 1);

    worker.stop().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_worker_reopens_its_service_after_a_panic() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    alpha.write_file("work", "before the panic\n");
    alpha.jj(&["commit", "-m", "before the panic"]);
    let gamma = env.init_repo("gamma");
    gamma.write_file("other", "another hive\n");
    gamma.jj(&["commit", "-m", "another hive"]);
    let dir = env.root().join("hub");
    std::fs::create_dir(&dir).unwrap();
    let server = HubServer::open(&dir).unwrap();
    let hive = create_hive(&server, &alpha).await;
    let other_hive = create_hive(&server, &gamma).await;
    let hive_dir = server
        .lock()
        .hive_dir(&HiveId::from(hive.clone()))
        .unwrap()
        .to_owned();
    let network = MemoryNetwork::new(1, 1024 * 1024);
    let recovery = Arc::new(WorkerHooks::default());
    recovery.armed.store(true, Ordering::SeqCst);
    let worker = RunningWorker::start(&server, &network, &hive, Some(recovery.clone())).await;
    let other_worker = RunningWorker::start(&server, &network, &other_hive, None).await;
    let client: Arc<dyn Transport> = Arc::new(network.connect());
    let mut notices = client.subscribe(&head_subject(&hive)).await.unwrap();
    let mut alpha_driver = driver(&alpha, client.clone(), &hive);

    let empty = HiveIndex::load(&hive_dir).unwrap();
    // The real push imports objects and operations and appends a head before the hook fires.
    let err = alpha_driver.sync().await.unwrap_err();
    assert!(format!("{err:#}").contains(INJECTED), "{err:#}");
    assert_eq!(recovery.opens.load(Ordering::SeqCst), 1);
    assert!(!worker.worker.thread.is_finished());
    let accepted = recovery.accepted.lock().unwrap().clone().unwrap();
    assert!(accepted.0 > 0);
    let store = HubStore::open(&hive_dir).unwrap();
    assert_eq!(store.head(), (accepted.0, &accepted.1));
    assert!(
        store
            .check_closure(&accepted.1)
            .unwrap()
            .missing()
            .is_empty()
    );

    // A hub restarting here finds a readable index still at the root. A second restart
    // after losing that acceptance leaves the upload on disk, as a rejected push would.
    let restart = env.root().join("restart");
    let copy = restart.join(&hive);
    musubi_testutil::copy_tree(&hive_dir, &copy);
    assert_eq!(HiveIndex::load(&copy).unwrap(), empty);
    let rebuilt = HiveIndex::rebuild(&store).unwrap();
    assert!(!rebuilt.roots.is_empty());
    HubDir::open(&restart).unwrap();
    assert_eq!(HiveIndex::load(&copy).unwrap(), rebuilt);
    // Remaking a damaged hive keeps its discovery hints, but no machine is
    // present at the root. Roll back a separate copy below without a remake.
    let damaged = env.root().join("damaged");
    let remade = damaged.join(&hive);
    musubi_testutil::copy_tree(&copy, &remade);
    std::fs::remove_file(remade.join("heads")).unwrap();
    HubDir::open(&damaged).unwrap();
    let index = HiveIndex::load(&remade).unwrap();
    assert!(index.machines.is_empty());
    assert_eq!(index.roots, rebuilt.roots);

    let heads = copy.join("heads");
    let log = std::fs::read_to_string(&heads).unwrap();
    std::fs::write(&heads, log.split_inclusive('\n').next().unwrap()).unwrap();
    HubDir::open(&restart).unwrap();
    assert_eq!(HiveIndex::load(&copy).unwrap(), empty);

    // An error reply must not promise rollback: fetch the accepted head on the SAME worker.
    let fetch = HubRequest::Protocol(Request::Fetch {
        base: vec![0; 64],
        haves: WireAttachment::Haves(vec![]),
    });
    let reply = client
        .request(
            &rpc_subject(&hive),
            Bytes::from(Envelope::encode(fetch).unwrap()),
            TIMEOUT,
        )
        .await
        .unwrap();
    match Envelope::<HubReply>::decode(&reply).unwrap() {
        HubReply::Protocol(Reply::Fetched { seq, head, .. }) => {
            assert_eq!((seq, head), (accepted.0, accepted.1.to_bytes()));
        }
        other => panic!("expected the reopened head, got {other:?}"),
    }
    // A healthy retained service could answer too; count the actual construction to prove
    // the catch path discarded it. Removing `let_go` must fail this assertion.
    assert_eq!(recovery.opens.load(Ordering::SeqCst), 2);
    assert!(notices.next().now_or_never().is_none());
    // Reopening just the worker also catches up, even with no new push.
    assert_eq!(HiveIndex::load(&hive_dir).unwrap(), rebuilt);

    let mut gamma_driver = driver(&gamma, client.clone(), &other_hive);
    gamma_driver.sync().await.unwrap();
    alpha_driver.restart();
    alpha_driver.sync().await.unwrap();
    let beta = env.init_repo("beta");
    let mut beta_driver = driver(&beta, client.clone(), &hive);
    beta_driver.sync().await.unwrap();
    alpha.write_file("later", "after the panic\n");
    alpha.jj(&["commit", "-m", "after the panic"]);
    alpha_driver
        .reopen(NodeRepo::open(&alpha.repo_path(), &alpha.settings()).unwrap())
        .unwrap();
    alpha_driver.sync().await.unwrap();
    beta_driver.sync().await.unwrap();
    alpha_driver.sync().await.unwrap();
    assert_eq!(alpha_driver.known(), beta_driver.known());
    for (file, description) in [("work", "before the panic"), ("later", "after the panic")] {
        assert_eq!(
            beta.jj(&[
                "file",
                "show",
                file,
                "-r",
                &format!("description(substring:'{description}')")
            ]),
            format!("{description}\n")
        );
    }
    // The final fetch is a barrier: earlier pushes have sent their notices by now.
    let store = HubStore::open(&hive_dir).unwrap();
    let mut published = 0;
    let mut last = accepted;
    while let Some(Some(message)) = notices.next().now_or_never() {
        let notice = Envelope::<HeadNotice>::decode(&message.payload).unwrap();
        let head = OpId::new(notice.head);
        assert!(notice.seq > last.0);
        assert!(store.check_closure(&head).unwrap().missing().is_empty());
        assert!(
            store
                .canonical()
                .is_ancestor_of(&CanonicalOp(last.1.clone()), &CanonicalOp(head.clone()))
                .unwrap()
        );
        last = (notice.seq, head);
        published += 1;
    }
    assert!(published > 0);
    assert_eq!(store.head(), (last.0, &last.1));
    let known = alpha_driver.known();
    assert_eq!((known.seq, &known.head), (last.0, &last.1));
    assert_eq!(recovery.opens.load(Ordering::SeqCst), 2);
    assert!(!worker.worker.thread.is_finished());
    assert!(!other_worker.worker.thread.is_finished());
    assert!(!server.hubs.is_poisoned());
    assert!(!server.activity.is_poisoned());

    worker.stop().await;
    other_worker.stop().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn other_hives_are_served_while_a_busy_one_is_removed() {
    let dir = musubi_testutil::tempdir();
    let mut server = HubServer::open(dir.path()).unwrap();
    let busy = server.lock().create("busy", Backend::GIT).unwrap();
    let idle = server.lock().create("idle", Backend::GIT).unwrap();
    let hold = Arc::new(Hold::new(busy.as_str()));
    server.hold = Some(hold.clone());
    let watched = server.clone();
    let network = MemoryNetwork::new(1, 1024 * 1024);
    let (ready_tx, ready_rx) = tokio::sync::oneshot::channel();
    tokio::spawn(server.run(Arc::new(network.connect()), move || {
        ready_tx.send(()).ok();
    }));
    ready_rx.await.unwrap();
    let client: Arc<dyn Transport> = Arc::new(network.connect());
    // Not a request a hive answers, but its thread answers it all the same.
    let ask = |hive: &str| {
        let (client, subject) = (client.clone(), rpc_subject(hive));
        async move {
            let request = Envelope::encode(HubWideRequest::List { after: None }).unwrap();
            let reply = client.request(&subject, Bytes::from(request), TIMEOUT);
            Envelope::<HubReply>::decode(&reply.await.unwrap()).unwrap()
        }
    };
    let hub_wide = |request: HubWideRequest| {
        let (client, subject) = (client.clone(), rpc_subject(HUB_TOKEN));
        async move {
            let request = Bytes::from(Envelope::encode(request).unwrap());
            let reply = client.request(&subject, request, TIMEOUT);
            Envelope::<HubWideReply>::decode(&reply.await.unwrap()).unwrap()
        }
    };

    // The busy hive's thread is in the middle of a request when the hive is removed, which
    // waits for it.
    let held = tokio::spawn(ask(busy.as_str()));
    hold.held().await;
    let removal = tokio::spawn(hub_wide(HubWideRequest::Remove {
        name: "busy".to_owned(),
        immediately: true,
    }));
    let deadline = Instant::now() + TIMEOUT;
    while !watched.workers().removing.contains(&busy) {
        assert!(Instant::now() < deadline, "the removal never started");
        tokio::time::sleep(Duration::from_millis(10)).await;
    }

    // Meanwhile, the hub answers everything else: the other hive's requests, requests about
    // the hub, and, for now with an error, the busy hive's.
    let reply = ask(idle.as_str()).await;
    assert!(
        matches!(&reply, HubReply::Error(m) if !m.contains("being removed")),
        "{reply:?}"
    );
    let HubWideReply::Hives { hives, more: false } =
        hub_wide(HubWideRequest::List { after: None }).await
    else {
        panic!("expected the hives");
    };
    assert_eq!(hives.len(), 2);
    assert!(
        matches!(ask(busy.as_str()).await, HubReply::Error(m) if m.contains("being removed")),
        "the busy hive was served while being removed"
    );
    let again = hub_wide(HubWideRequest::Remove {
        name: "busy".to_owned(),
        immediately: true,
    })
    .await;
    assert!(
        matches!(&again, HubWideReply::Error(m) if m.contains("already being removed")),
        "{again:?}"
    );
    assert!(!removal.is_finished());

    hold.release();
    let reply = removal.await.unwrap();
    assert!(
        matches!(&reply, HubWideReply::Changed(Some(name)) if name == "busy"),
        "{reply:?}"
    );
    assert!(matches!(held.await.unwrap(), HubReply::Error(_)));
    assert_eq!(ask(busy.as_str()).await, HubReply::Removed);
    assert!(!watched.workers().removing.contains(&busy));
}

/// A request that waits for a busy hive's thread past its sender's deadline goes unanswered,
/// as if lost: its sender has asked again, or given up, and working it out anyway, as a fetch
/// that takes long to prepare, would hold up the repeat and other machines' requests. One
/// whose sender still waits is answered, however long it waited, and a chunk of an upload is
/// taken whether its sender waits or not, since its bytes have crossed the link already.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn requests_their_senders_gave_up_on_go_unanswered() {
    let dir = musubi_testutil::tempdir();
    let mut server = HubServer::open(dir.path()).unwrap();
    let busy = server.lock().create("busy", Backend::GIT).unwrap();
    let hold = Arc::new(Hold::new(busy.as_str()));
    server.hold = Some(hold.clone());
    let network = MemoryNetwork::new(1, 1024 * 1024);
    let (ready_tx, ready_rx) = tokio::sync::oneshot::channel();
    tokio::spawn(server.run(Arc::new(network.connect()), move || {
        ready_tx.send(()).ok();
    }));
    ready_rx.await.unwrap();
    let client: Arc<dyn Transport> = Arc::new(network.connect());
    let send = |request: Bytes, within: Duration| {
        let (client, subject) = (client.clone(), rpc_subject(busy.as_str()));
        async move { client.request(&subject, request, within).await }
    };
    // Not a request a hive answers, but its thread works it out all the same, and counts it
    // as failed.
    let ask = |within: Duration| {
        send(
            Bytes::from(encode(HubWideRequest::List { after: None })),
            within,
        )
    };
    let bytes = b"a chunk that took long to cross".to_vec();
    let blob = crate::blobs::BlobId::of_bytes(&bytes);
    let total = bytes.len() as u64;
    let put = |offset, data| {
        let chunk = HubRequest::PutChunk {
            blob,
            total,
            offset,
            data,
        };
        Bytes::from(encode(chunk))
    };

    let held = tokio::spawn(ask(TIMEOUT));
    hold.held().await;
    let gone = Duration::from_millis(20);
    for given_up in [send(put(0, bytes.clone()), gone).await, ask(gone).await] {
        assert!(
            matches!(given_up, Err(TransportError::Timeout)),
            "{given_up:?}"
        );
    }
    hold.release();
    held.await.unwrap().unwrap();
    ask(TIMEOUT).await.unwrap();

    let reply = send(put(total, vec![]), TIMEOUT).await.unwrap();
    assert_eq!(
        Envelope::<HubReply>::decode(&reply).unwrap(),
        HubReply::ChunkAck {
            received: total,
            complete: true
        },
        "the hive's thread let go of a chunk that had come"
    );
    let subject = rpc_subject(HUB_TOKEN);
    let request = Bytes::from(encode(HubWideRequest::Activity));
    let reply = client.request(&subject, request, TIMEOUT).await.unwrap();
    let HubWideReply::Activity(activity) = Envelope::decode(&reply).unwrap() else {
        panic!("expected the hub's activity");
    };
    let hive = activity.hives.iter().find(|hive| hive.id == busy);
    assert_eq!(
        hive.unwrap().traffic.failures,
        2,
        "the hive's thread worked out a request nobody waited for"
    );
}

/// `request`, encoded.
fn encode(request: impl serde::Serialize) -> Vec<u8> {
    Envelope::encode(request).unwrap()
}

/// The hub-wide clone request reaches its production decoder with a nonempty binding map.
/// Truncations and trailing bytes reserve nothing; a complete request reserves its names.
#[test]
fn hub_survives_malformed_clone_preflights() {
    let dir = musubi_testutil::tempdir();
    let server = HubServer::open(dir.path()).unwrap();
    let id = server
        .lock()
        .create("clone-preflight", Backend::GIT)
        .unwrap();
    let bindings = [(
        "origin".to_owned(),
        musubi_jj::remote_url::RemoteBinding {
            fetch: Some("example.com/repo".to_owned()),
            push: ["example.com/repo".to_owned()].into(),
        },
    )]
    .into();
    let request = HubWideRequest::PrepareClone {
        hive: id.clone(),
        backend: Backend::GIT,
        remote_bindings: bindings,
    };
    let bytes = Envelope::encode(request).unwrap();
    let path = dir.path().join(id.as_str()).join("hive.toml");
    let before = std::fs::read(&path).unwrap();
    for end in 0..bytes.len() {
        assert!(matches!(
            server.handle_hub_wide(&bytes[..end], 4096),
            HubWideReply::Error(_)
        ));
    }
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(matches!(
        server.handle_hub_wide(&trailing, 4096),
        HubWideReply::Error(_)
    ));
    assert_eq!(std::fs::read(path).unwrap(), before);
    assert!(matches!(
        server.handle_hub_wide(&bytes, 4096),
        HubWideReply::Hive(_)
    ));
}

/// A remove request missing its deletion flag, or with trailing bytes, leaves the hive
/// and its store alone.
#[test]
fn hub_refuses_malformed_removals() {
    let dir = musubi_testutil::tempdir();
    let server = HubServer::open(dir.path()).unwrap();
    let id = server.lock().create("project", Backend::GIT).unwrap();
    let bytes = encode(HubWideRequest::Remove {
        name: "project".to_owned(),
        immediately: true,
    });
    let mut trailing = bytes.clone();
    trailing.push(0);
    for request in [&bytes[..bytes.len() - 1], &trailing] {
        assert!(matches!(
            server.handle_hub_wide(request, 4096),
            HubWideReply::Error(_)
        ));
        assert!(server.lock().info(&id).is_some());
        assert!(dir.path().join(id.as_str()).join("hive.toml").is_file());
    }
}
