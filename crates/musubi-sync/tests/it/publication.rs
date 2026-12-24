//! A publication hold stops objects before the hub sees them, while receiving continues.

#![allow(clippy::unwrap_used)]

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Stdio;
use std::sync::Arc;

use futures::FutureExt as _;
use jj_lib::backend::CommitId;
use jj_lib::config::ConfigLayer;
use jj_lib::config::ConfigSource;
use musubi_jj::node::NodeRepo;
use musubi_jj::node::PublicationCache;
use musubi_jj::node::PublicationHeld;
use musubi_jj::node::approve_publication;
use musubi_jj::objects::Backend;
use musubi_jj::objects::bundle;
use musubi_jj::objects::bundle::Record;
use musubi_sync::driver::NodeDriver;
use musubi_sync::hive::Hive;
use musubi_sync::hub::HubAdapter;
use musubi_sync::remote::REQUEST_TIMEOUT;
use musubi_sync::remote::RemoteHub;
use musubi_sync::service::HubService;
use musubi_sync::wire::Envelope;
use musubi_sync::wire::HubReply;
use musubi_sync::wire::HubRequest;
use musubi_sync::wire::WireAttachment;
use musubi_sync::wire::WireRequest;
use musubi_testutil::TestEnv;
use musubi_testutil::TestRepo;
use musubi_transport::MemoryNetwork;
use musubi_transport::MemoryTransport;
use musubi_transport::Subscription;
use musubi_transport::Transport as _;

fn open(repo: &TestRepo, files: u64, bytes: u64) -> NodeRepo {
    let mut settings = repo.settings();
    let mut config = settings.config().clone();
    config.add_layer(
        ConfigLayer::parse(
            ConfigSource::CommandArg,
            &format!(
                "musubi.publication.max-files = {files}\nmusubi.publication.max-bytes = {bytes}\n"
            ),
        )
        .unwrap(),
    );
    settings = settings.with_new_config(config).unwrap();
    NodeRepo::open(&repo.repo_path(), &settings).unwrap()
}

fn add(hive: &mut Hive, repo: &TestRepo, files: u64, bytes: u64) -> usize {
    let mut node = open(repo, files, bytes);
    node.create_join_operation(&format!("musubi: {} joins", repo.machine()))
        .unwrap();
    hive.add(node).unwrap()
}

fn current(repo: &TestRepo) -> CommitId {
    let id = repo.jj(&[
        "--ignore-working-copy",
        "log",
        "--no-graph",
        "-r",
        "@",
        "-T",
        "commit_id",
    ]);
    CommitId::try_from_hex(id.trim()).unwrap()
}

fn held(error: &anyhow::Error) -> bool {
    error.chain().any(|cause| cause.is::<PublicationHeld>())
}

#[test]
fn held_snapshots_receive_other_work_and_cleanup_never_uploads_the_accident() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = add(&mut hive, &alpha, 0, 32);
    let b = add(&mut hive, &beta, 10, 32);
    hive.sync_all().unwrap();
    alpha.write_file("README.txt", "README");
    alpha.write_file("AGENTS.md", "keep");
    alpha.write_file("accident", &"x".repeat(64));
    alpha.jj(&["status"]);
    let accidental = current(&alpha);
    alpha.jj(&["commit", "README.txt", "-m", "Keep README"]);
    let readme = alpha.jj(&[
        "--ignore-working-copy",
        "log",
        "--no-graph",
        "-r",
        "@-",
        "-T",
        "commit_id",
    ]);
    std::fs::remove_file(alpha.path().join("accident")).unwrap();
    alpha.jj(&["status"]);
    let before = hive.members[a].uploaded;
    assert!(held(&hive.sync(a).unwrap_err()));
    assert_eq!(hive.members[a].uploaded, before);
    assert_eq!(
        hive.hub
            .store()
            .object_store()
            .missing(std::slice::from_ref(&accidental))
            .unwrap(),
        std::slice::from_ref(&accidental)
    );

    beta.write_file("incoming", "from beta");
    beta.jj(&["commit", "-m", "Incoming from beta"]);
    hive.sync(b).unwrap();
    assert!(held(&hive.sync(a).unwrap_err()));
    assert!(
        alpha
            .jj(&[
                "--ignore-working-copy",
                "log",
                "--no-graph",
                "-r",
                "all()",
                "-T",
                "description"
            ])
            .contains("Incoming from beta")
    );
    assert_eq!(hive.members[a].uploaded, before);
    let node = hive.members[a].adapter.repo_mut();
    let mut cache = PublicationCache::default();
    let outgoing = node.outgoing_publication(&mut cache).unwrap();
    let selected: Vec<_> = outgoing
        .operations
        .iter()
        .map(|operation| operation.id.clone())
        .collect();
    let cleanup = node
        .preview_publication_cleanup(&selected, &mut cache)
        .unwrap();
    assert!(!cleanup.after.held());
    node.apply_publication_cleanup(&selected, &cleanup.token, &mut cache)
        .unwrap();
    hive.sync(a).unwrap();
    hive.sync(b).unwrap();
    assert_eq!(
        hive.hub
            .store()
            .object_store()
            .missing(std::slice::from_ref(&accidental))
            .unwrap(),
        [accidental]
    );
    assert_eq!(
        alpha.jj(&[
            "--ignore-working-copy",
            "log",
            "--no-graph",
            "-r",
            "@-",
            "-T",
            "commit_id"
        ]),
        readme
    );
    assert_eq!(
        std::fs::read_to_string(alpha.path().join("AGENTS.md")).unwrap(),
        "keep"
    );
    assert!(
        beta.jj(&[
            "--ignore-working-copy",
            "log",
            "--no-graph",
            "-r",
            "all()",
            "-T",
            "description"
        ])
        .contains("Keep README")
    );
}

#[test]
fn an_exact_override_sends_held_content_but_does_not_approve_later_snapshots() {
    let env = TestEnv::new();
    let repo = env.init_repo("alpha");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    let a = add(&mut hive, &repo, 1, 0);
    hive.sync(a).unwrap();
    repo.write_file("first", "x");
    repo.write_file("second", "y");
    repo.jj(&["status"]);
    let first = current(&repo);
    assert!(held(&hive.sync(a).unwrap_err()));
    let outgoing = hive.members[a]
        .adapter
        .repo_mut()
        .outgoing_publication(&mut PublicationCache::default())
        .unwrap();
    assert!(approve_publication(&repo.repo_path(), &outgoing, &outgoing.token).unwrap());
    hive.sync(a).unwrap();
    assert!(
        hive.hub
            .store()
            .object_store()
            .missing(&[first])
            .unwrap()
            .is_empty()
    );
    repo.write_file("third", "z");
    repo.write_file("fourth", "w");
    repo.jj(&["status"]);
    let second = current(&repo);
    assert!(held(&hive.sync(a).unwrap_err()));
    assert_eq!(
        hive.hub
            .store()
            .object_store()
            .missing(std::slice::from_ref(&second))
            .unwrap(),
        [second]
    );
    // An explicit commit makes those files intentional history and needs no override.
    repo.jj(&["commit", "-m", "Keep the files"]);
    hive.sync(a).unwrap();
}

#[test]
fn a_first_join_hold_does_not_turn_unoffered_history_into_legacy_history() {
    let env = TestEnv::new();
    let alpha = env.init_repo("alpha");
    let beta = env.init_repo("beta");
    let mut hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
    alpha.write_file("base", "base");
    alpha.jj(&["commit", "-m", "base"]);
    let a = add(&mut hive, &alpha, 0, 32);
    hive.sync(a).unwrap();
    beta.write_file("junk", &"x".repeat(64));
    beta.jj(&["status"]);
    let b = add(&mut hive, &beta, 10, 32);
    assert!(held(&hive.sync(b).unwrap_err()));
    std::fs::remove_file(beta.path().join("junk")).unwrap();
    beta.jj(&["status"]);
    let node = hive.members[b].adapter.repo_mut();
    let mut cache = PublicationCache::default();
    let outgoing = node.outgoing_publication(&mut cache).unwrap();
    let selected: Vec<_> = outgoing.operations.iter().map(|op| op.id.clone()).collect();
    let cleanup = node
        .preview_publication_cleanup(&selected, &mut cache)
        .unwrap();
    assert_eq!(cleanup.after.bytes, 0);
    node.apply_publication_cleanup(&selected, &cleanup.token, &mut cache)
        .unwrap();
    hive.sync(b).unwrap();
}

struct Wire<'a> {
    repo: &'a TestRepo,
    observed: &'a Path,
    hub: HubService,
    server: MemoryTransport,
    requests: Subscription,
}

const REPLACEMENT: &str = "private replacement private replacement";

enum Attempt {
    Accept,
    Hold(u64),
    RejectPush,
    InterruptUpload,
}

impl Wire<'_> {
    // Feed Git every pack in either attachment, including packs the hub never imports.
    // The separate bare repository starts empty and has no refs or source objects.
    fn capture(&self, bytes: &[u8]) -> anyhow::Result<()> {
        let path = self.observed.join("bundle");
        std::fs::write(&path, bytes)?;
        bundle::read(&path, |record| {
            match record {
                Record::Object { .. } => panic!("unexpected simple-backend object in a Git upload"),
                Record::Pack(pack) => {
                    let mut git = self
                        .repo
                        .program(Path::new("git"))
                        .current_dir(self.observed)
                        .args(["unpack-objects", "-q"])
                        .stdin(Stdio::piped())
                        .spawn()?;
                    std::io::copy(&mut pack.reader()?, &mut git.stdin.take().unwrap())?;
                    assert!(git.wait()?.success());
                }
                Record::View { .. }
                | Record::ViewDelta { .. }
                | Record::Operation { .. }
                | Record::Extras { .. } => {}
            }
            Ok(())
        })
    }

    fn check_blobs(&self, permitted: &[&str]) {
        let objects = self.repo.checker_git(
            self.observed,
            &[
                "cat-file",
                "--batch-all-objects",
                "--batch-check=%(objecttype) %(objectname)",
            ],
        );
        let blobs: BTreeSet<_> = objects
            .lines()
            .filter_map(|s| s.strip_prefix("blob "))
            .collect();
        assert_eq!(blobs, permitted.iter().copied().collect());
    }

    // This fixture fits inline until the last file, whose object bundle alone spans
    // several windows. On hold, only a fetch advertising commit IDs may go out.
    async fn sync(&mut self, driver: &mut NodeDriver, attempt: Attempt) -> anyhow::Result<()> {
        let before = self.hub.hub().store().head().0;
        let mut upload = Vec::new();
        let sync = driver.sync();
        tokio::pin!(sync);
        let result = loop {
            let message = tokio::select! {
                result = &mut sync => break result,
                message = self.requests.next() => message.unwrap(),
            };
            let reject = match Envelope::decode(&message.payload)? {
                HubRequest::Protocol(WireRequest::Fetch {
                    haves: WireAttachment::Haves(_),
                    ..
                }) => false,
                HubRequest::Protocol(WireRequest::Push {
                    ops_attachment: WireAttachment::Inline(ops),
                    objects: WireAttachment::Inline(objects),
                    ..
                }) => {
                    assert!(matches!(attempt, Attempt::Accept | Attempt::RejectPush));
                    self.capture(&ops)?;
                    self.capture(&objects)?;
                    matches!(attempt, Attempt::RejectPush)
                }
                HubRequest::PutChunk {
                    total,
                    offset,
                    data,
                    ..
                } => {
                    assert!(matches!(attempt, Attempt::InterruptUpload));
                    assert_eq!(offset, upload.len() as u64);
                    if offset == 0 {
                        // A jj command can still replace the approved file during the upload.
                        assert!(total > data.len() as u64);
                        self.repo.write_file("large", REPLACEMENT);
                        self.repo.jj(&["status"]);
                    }
                    upload.extend(data);
                    let last = upload.len() as u64 == total;
                    if last {
                        self.capture(&upload)?;
                    }
                    last
                }
                other => panic!("unexpected request: {other:?}"),
            };
            let reply = if reject {
                Envelope::encode(HubReply::Error("injected refusal".into()))?
            } else {
                self.hub
                    .handle_bytes(&message.payload, self.server.max_payload())?
                    .0
            };
            self.server
                .publish(&message.reply.unwrap(), reply.into())
                .await?;
        };
        assert!(
            self.requests.next().now_or_never().is_none(),
            "unexamined request"
        );
        match attempt {
            Attempt::Accept => {
                result?;
                assert!(self.hub.hub().store().head().0 > before);
            }
            Attempt::Hold(bytes) => {
                let error = result.unwrap_err();
                let hold = error
                    .chain()
                    .find_map(|cause| cause.downcast_ref::<PublicationHeld>())
                    .unwrap_or_else(|| panic!("wanted a publication hold, got {error:#}"));
                assert_eq!((hold.files, hold.bytes), (1, bytes));
            }
            Attempt::RejectPush | Attempt::InterruptUpload => {
                assert!(result.unwrap_err().to_string().contains("injected refusal"));
            }
        }
        Ok(())
    }
}

#[tokio::test(start_paused = true)]
async fn only_permitted_blobs_cross_the_wire() -> anyhow::Result<()> {
    let env = TestEnv::new();
    let repo = env.init_repo("alpha");
    let network = MemoryNetwork::new(5, 16 * 1024);
    let server = network.connect();
    let dir = env.root().join("hub");
    let observed = env.root().join("observed");
    std::fs::create_dir(&observed)?;
    repo.checker_git(&observed, &["init", "--bare", "--object-format=sha1", "-q"]);
    let mut wire = Wire {
        repo: &repo,
        observed: &observed,
        hub: HubService::new(HubAdapter::init(&dir, Backend::GIT)?, &dir)?,
        requests: server.subscribe("rpc").await?,
        server,
    };
    let new_driver = |node| {
        let remote = RemoteHub::new(
            Arc::new(network.connect()),
            "rpc".into(),
            &repo.repo_path().join("musubi/blobs"),
            REQUEST_TIMEOUT,
        )?;
        NodeDriver::new(node, remote)
    };
    let mut node = open(&repo, 0, 32);
    node.create_join_operation("musubi: alpha joins")?;
    let mut driver = new_driver(node)?;
    wire.sync(&mut driver, Attempt::Accept).await?;

    // Cleanup must remove the historical version, even from a rejected push.
    let draft = "private draft ".repeat(8);
    repo.write_file("note", &draft);
    repo.jj(&["status"]);
    let public = "public version";
    repo.write_file("note", public);
    repo.jj(&["status"]);
    let note = repo.git(&["hash-object", "note"]);
    wire.sync(
        &mut driver,
        Attempt::Hold((draft.len() + public.len()) as u64),
    )
    .await?;
    wire.check_blobs(&[]);
    let mut node = open(&repo, 0, 32);
    let mut cache = PublicationCache::default();
    let outgoing = node.outgoing_publication(&mut cache)?;
    let selected: Vec<_> = outgoing.operations.iter().map(|op| op.id.clone()).collect();
    let cleanup = node.preview_publication_cleanup(&selected, &mut cache)?;
    node.apply_publication_cleanup(&selected, &cleanup.token, &mut cache)?;
    wire.sync(&mut driver, Attempt::RejectPush).await?;
    wire.check_blobs(&[note.trim()]);
    wire.sync(&mut driver, Attempt::Accept).await?;

    // Only the approved version may leave. Use incompressible content so the
    // transfer spans multiple windows. Refuse the last chunk before any Push.
    let mut data = vec![0; 256 * 1024];
    blake3::Hasher::new().finalize_xof().fill(&mut data);
    let approved_bytes = data.len() as u64;
    std::fs::write(repo.path().join("large"), data)?;
    repo.jj(&["status"]);
    let approved_commit = current(&repo);
    let large = repo.git(&["hash-object", "large"]);
    wire.sync(&mut driver, Attempt::Hold(approved_bytes))
        .await?;
    wire.check_blobs(&[note.trim()]);
    let report = open(&repo, 0, 32).outgoing_publication(&mut cache)?;
    assert!(approve_publication(
        &repo.repo_path(),
        &report,
        &report.token
    )?);
    wire.sync(&mut driver, Attempt::InterruptUpload).await?;
    assert_ne!(current(&repo), approved_commit);
    wire.check_blobs(&[note.trim(), large.trim()]);
    drop(driver);
    let mut restarted = new_driver(open(&repo, 0, 32))?;
    // Losing approval for the first version alone would also have caused a hold.
    wire.sync(
        &mut restarted,
        Attempt::Hold(approved_bytes + REPLACEMENT.len() as u64),
    )
    .await?;
    Ok(())
}
