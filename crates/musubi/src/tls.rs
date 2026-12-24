//! Direct TLS connections. Anonymous peers have only a short, bounded enrollment exchange;
//! sync streams require both proof of a client key and current, persisted authorization.

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, RwLock};
use std::time::Duration;

use anyhow::{Context as _, ensure};
use async_trait::async_trait;
use base64::Engine as _;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use musubi_transport::stream::{BoundedRelay, Connector, Reader, Writer};
use notify::Watcher as _;
use rcgen::{CertificateParams, CertificateSigningRequestParams, IsCa, KeyPair};
use ring::digest::{SHA256, digest};
use ring::rand::{SecureRandom as _, SystemRandom};
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::pki_types::{
    CertificateDer, CertificateSigningRequestDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName,
    UnixTime,
};
use rustls::server::danger::{ClientCertVerified, ClientCertVerifier};
use rustls::{DigitallySignedStruct, DistinguishedName, RootCertStore, SignatureScheme};
use serde::{Deserialize, Serialize};
use tokio::io::{AsyncRead, AsyncReadExt as _, AsyncWrite, AsyncWriteExt as _};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{OwnedSemaphorePermit, Semaphore, watch};
use tokio::task::JoinSet;
use tokio::time::{timeout, timeout_at};
use tokio_rustls::{TlsAcceptor, TlsConnector};

mod codec;
#[cfg(windows)]
mod windows;

#[cfg(not(windows))]
use crate::config::write_private;
#[cfg(not(windows))]
use std::fs::read as read_private;
#[cfg(windows)]
use windows::{read_private, write_private};

use codec::{
    Enrollment, EnrollmentReply, InvitationKey, MAX_EXCHANGE, csr_label, decode_enrollment,
    decode_key, decode_reply, encode_key, invitation_id, sanitize_label,
};

pub fn key_block(key: &str) -> String {
    let words: Vec<_> = key.split_ascii_whitespace().collect();
    words
        .chunks(6)
        .map(|line| format!("  {}", line.join(" ")))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Require hybrid key exchange for both enrollment and sync. A preference alone
/// would still let a peer negotiate a classical group.
fn provider() -> Arc<rustls::crypto::CryptoProvider> {
    let mut provider = rustls::crypto::aws_lc_rs::default_provider();
    provider.kx_groups = vec![rustls::crypto::aws_lc_rs::kx_group::X25519MLKEM768];
    Arc::new(provider)
}

const DEADLINE: Duration = Duration::from_secs(10);
const POLL: Duration = Duration::from_secs(1);
// Room for a full-size frame in each direction on about a hundred busy streams.
// Shared across the listener, including messages already passed to hub workers.
const RELAY_BYTES: usize = 256 * 1024 * 1024;
const MAX_AUTHENTICATED_SESSIONS: usize = 128;
const MAX_HANDSHAKES: usize = 32;
const MAX_UNAUTHENTICATED_SESSIONS: usize = 16;
const ENROLL: &[u8; 8] = b"MSBENR01";
const SYNC: &[u8; 8] = b"MSBSYN01";

fn authorization_event_relevant(event: &notify::Result<notify::Event>) -> bool {
    match event {
        Ok(event) => {
            !matches!(event.kind, notify::EventKind::Access(_))
                && (event.paths.is_empty()
                    || event.paths.iter().any(|path| {
                        path.file_name()
                            .is_some_and(|name| name == "authorization.json")
                    }))
        }
        Err(_) => true,
    }
}

async fn accept_with_retry<T, F, Fut>(mut accept: F) -> T
where
    F: FnMut() -> Fut,
    Fut: Future<Output = io::Result<T>>,
{
    let mut backoff =
        crate::backoff::Backoff::new(Duration::from_millis(10), Duration::from_millis(100));
    loop {
        match accept().await {
            Ok(accepted) => return accepted,
            Err(err) => {
                let pause = backoff.next();
                tracing::warn!("cannot accept a TLS connection; retrying in {pause:?}: {err}");
                tokio::time::sleep(pause).await;
            }
        }
    }
}

#[derive(Clone, Copy)]
struct SessionLimits {
    handshakes: usize,
    unauthenticated: usize,
    authenticated: usize,
    authentication_deadline: Duration,
}

impl Default for SessionLimits {
    fn default() -> Self {
        Self {
            handshakes: MAX_HANDSHAKES,
            unauthenticated: MAX_UNAUTHENTICATED_SESSIONS,
            authenticated: MAX_AUTHENTICATED_SESSIONS,
            authentication_deadline: DEADLINE,
        }
    }
}

struct ConnectionAdmission {
    handshake: OwnedSemaphorePermit,
    unauthenticated: Arc<Semaphore>,
    authenticated: Arc<Semaphore>,
    deadline: tokio::time::Instant,
}

pub fn is_tls(hub: &str) -> bool {
    hub.starts_with("musubi://")
}

/// Only an authority is accepted: no credentials, path, query or implicit port.
pub fn validate_endpoint(hub: &str) -> anyhow::Result<()> {
    endpoint(hub).map(|_| ())
}

fn endpoint(hub: &str) -> anyhow::Result<(String, String)> {
    let authority = hub
        .strip_prefix("musubi://")
        .context("a TLS hub must be musubi://host:port")?;
    ensure!(
        !authority.is_empty()
            && !authority
                .chars()
                .any(|c| c.is_whitespace() || "/?#@\\".contains(c)),
        "a TLS hub must contain only a host and explicit port"
    );
    let (host, port) = if let Some(rest) = authority.strip_prefix('[') {
        let (ip, port) = rest
            .split_once("]:")
            .context("an IPv6 TLS hub must be musubi://[address]:port")?;
        ip.parse::<std::net::Ipv6Addr>()
            .context("invalid IPv6 TLS hub address")?;
        (ip, port)
    } else {
        let (host, port) = authority
            .rsplit_once(':')
            .context("a TLS hub needs an explicit port")?;
        ensure!(
            !host.contains([':', '[', ']']),
            "bracket an IPv6 TLS hub address"
        );
        (host, port)
    };
    ensure!(!host.is_empty(), "a TLS hub needs a host");
    let port: u16 = port.parse().context("invalid TLS hub port")?;
    ensure!(port != 0, "a TLS hub port must not be zero");
    ServerName::try_from(host.to_owned()).context("invalid TLS hub host")?;
    let address = if host.contains(':') {
        format!("[{host}]:{port}")
    } else {
        format!("{}:{port}", host.to_ascii_lowercase())
    };
    Ok((host.to_ascii_lowercase(), address))
}

fn hash(bytes: &[u8]) -> String {
    URL_SAFE_NO_PAD.encode(digest(&SHA256, bytes).as_ref())
}

fn secret_tag(secret: &str) -> String {
    let key = ring::hmac::Key::new(ring::hmac::HMAC_SHA256, b"musubi enrollment secret v1");
    URL_SAFE_NO_PAD.encode(ring::hmac::sign(&key, secret.as_bytes()).as_ref())
}

fn verify_secret(secret: &str, tag: &str) -> bool {
    let key = ring::hmac::Key::new(ring::hmac::HMAC_SHA256, b"musubi enrollment secret v1");
    URL_SAFE_NO_PAD
        .decode(tag)
        .is_ok_and(|tag| ring::hmac::verify(&key, secret.as_bytes(), &tag).is_ok())
}

fn random() -> anyhow::Result<String> {
    let mut bytes = [0; 32];
    SystemRandom::new()
        .fill(&mut bytes)
        .map_err(|_| anyhow::anyhow!("cryptographic random source failed"))?;
    Ok(URL_SAFE_NO_PAD.encode(bytes))
}

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Invite {
    secret_hash: String,
    single_use: bool,
    // Compatibility until 2027-03-23: read raw secrets written by the earlier TLS branch;
    // new single-use invitations do not store them. Remove this field and its validation then.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    secret: Option<String>,
}

#[derive(Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Authorization {
    invitations: BTreeMap<String, Invite>,
    // IDs are the SHA256 fingerprint of the issued certificate.
    clients: BTreeMap<String, String>,
}

// Session diagnostics use fixed descriptions. A parser error, transport error or task
// panic can contain arbitrary peer input, including the secret being exchanged.
enum SessionFailure {
    Peer(&'static str),
    Hub(&'static str),
    Capacity(&'static str),
}

#[derive(Default)]
struct SessionLog {
    last_capacity_warning: Option<tokio::time::Instant>,
}

impl SessionLog {
    fn full(&mut self, stage: &'static str) {
        // A full listener can reject thousands of sockets per second before any handshake.
        let now = tokio::time::Instant::now();
        if self
            .last_capacity_warning
            .is_none_or(|last| now - last >= Duration::from_secs(30))
        {
            self.last_capacity_warning = Some(now);
            tracing::warn!("TLS {stage} capacity full, refusing connections");
        } else {
            tracing::debug!("TLS {stage} capacity full, refusing connection");
        }
    }

    fn finished(&mut self, result: Result<Result<(), SessionFailure>, tokio::task::JoinError>) {
        match result {
            Ok(Ok(())) => {}
            Ok(Err(SessionFailure::Peer(reason))) => tracing::debug!("TLS session ended: {reason}"),
            Ok(Err(SessionFailure::Hub(reason))) => tracing::warn!("TLS session failed: {reason}"),
            Ok(Err(SessionFailure::Capacity(stage))) => self.full(stage),
            Err(err) if err.is_panic() => tracing::warn!("TLS session task panicked"),
            // The listener cancels all sessions when it loses authorization state.
            Err(_) => tracing::debug!("TLS session cancelled"),
        }
    }
}

#[derive(Debug)]
struct Refusal(&'static str);

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

fn enrollment_reply(result: anyhow::Result<Vec<u8>>) -> EnrollmentReply {
    let certificate = result
        .map_err(|err| {
            if let Some(reason) = err.downcast_ref::<Refusal>() {
                tracing::debug!("TLS enrollment refused: {reason}");
            } else if let Some(io) = err.downcast_ref::<io::Error>() {
                tracing::warn!(kind = ?io.kind(), "TLS enrollment failed accessing hub state");
            } else {
                tracing::warn!(
                    "TLS enrollment failed; check hub authorization and signing identity"
                );
            }
        })
        .ok();
    EnrollmentReply { certificate }
}

fn enrollment_in_time(deadline: Option<tokio::time::Instant>) -> anyhow::Result<()> {
    ensure!(
        deadline.is_none_or(|deadline| tokio::time::Instant::now() < deadline),
        Refusal("TLS enrollment timed out")
    );
    Ok(())
}

fn valid_invitation<'a>(
    state: &'a Authorization,
    id: &str,
    secret: &str,
) -> anyhow::Result<&'a Invite> {
    let invite = state
        .invitations
        .get(id)
        .context(Refusal("unknown or consumed invitation"))?;
    ensure!(
        verify_secret(secret, &invite.secret_hash),
        Refusal("enrollment refused")
    );
    Ok(invite)
}

#[derive(Serialize, Deserialize)]
struct Identity {
    server_cert: Vec<u8>,
    server_key: Vec<u8>,
    ca_cert_pem: String,
    ca_key_pem: String,
}

impl Identity {
    fn generate() -> anyhow::Result<Self> {
        let server_key = KeyPair::generate()?;
        let server = CertificateParams::new(vec!["musubi".to_owned()])?.self_signed(&server_key)?;
        let ca_key = KeyPair::generate()?;
        let mut params = CertificateParams::new(Vec::<String>::new())?;
        params.is_ca = IsCa::Ca(rcgen::BasicConstraints::Unconstrained);
        params.key_usages = vec![rcgen::KeyUsagePurpose::KeyCertSign];
        let ca = params.self_signed(&ca_key)?;
        Ok(Self {
            server_cert: server.der().to_vec(),
            server_key: server_key.serialize_der(),
            ca_cert_pem: ca.pem(),
            ca_key_pem: ca_key.serialize_pem(),
        })
    }

    fn issue(&self, csr: &[u8]) -> anyhow::Result<(Vec<u8>, String)> {
        // Verify the CSR's signature explicitly, before taking or consuming any invitation.
        let label = csr_label(csr).context(Refusal("invalid certificate request"))?;
        let key = KeyPair::from_pem(&self.ca_key_pem)?;
        let ca = CertificateParams::from_ca_cert_pem(&self.ca_cert_pem)?.self_signed(&key)?;
        let mut request =
            CertificateSigningRequestParams::from_der(&CertificateSigningRequestDer::from(csr))
                .context(Refusal("invalid certificate request"))?;
        // The peer chooses its public key and display label, never certificate permissions
        // or authorization identity. Only the certificate fingerprint authorizes a client.
        request.params = CertificateParams::new(Vec::<String>::new())?;
        request.params.distinguished_name = rcgen::DistinguishedName::new();
        request
            .params
            .distinguished_name
            .push(rcgen::DnType::CommonName, label.clone());
        request.params.extended_key_usages = vec![rcgen::ExtendedKeyUsagePurpose::ClientAuth];
        request.params.key_usages = vec![rcgen::KeyUsagePurpose::DigitalSignature];
        Ok((request.signed_by(&ca, &key)?.der().to_vec(), label))
    }
}

// Still private to the issuer until the locked authorization update succeeds.
struct SignedEnrollment {
    request: Enrollment,
    certificate: Vec<u8>,
    label: String,
    deadline: Option<tokio::time::Instant>,
}

/// Check the installed service against this hub's identity on the local bind address.
pub async fn check_listener(dir: &Path, mut listen: std::net::SocketAddr) -> anyhow::Result<()> {
    use std::net::{Ipv4Addr, Ipv6Addr};
    if listen.ip().is_unspecified() {
        listen.set_ip(if listen.is_ipv4() {
            Ipv4Addr::LOCALHOST.into()
        } else {
            Ipv6Addr::LOCALHOST.into()
        });
    }
    let bytes = read_private(dir.join("tls/identity.json"))?;
    let identity: Identity =
        serde_json::from_slice(&bytes).map_err(|_| anyhow::anyhow!("invalid TLS hub identity"))?;
    let config = client_config(hash(&identity.server_cert), None)?;
    let address = format!("musubi://{listen}");
    ensure!(
        matches!(
            timeout(Duration::from_secs(5), dial(&address, config)).await,
            Ok(Ok(_))
        ),
        "the listener did not complete the expected TLS handshake"
    );
    Ok(())
}

pub struct Listener {
    socket: std::net::TcpListener,
    hub: Arc<Hub>,
    acceptor: TlsAcceptor,
}

impl Listener {
    pub fn bind(dir: &Path, listen: std::net::SocketAddr) -> anyhow::Result<Self> {
        let dir = dir.join("tls");
        let lock =
            crate::lock::try_lock(&dir.join("state.lock"))?.context("TLS hub state is busy")?;
        let hub = Arc::new(Hub::open_locked(dir, lock)?);
        let acceptor = hub.acceptor()?;
        let socket = std::net::TcpListener::bind(listen).context("binding the TLS hub listener")?;
        socket.set_nonblocking(true)?;
        Ok(Self {
            socket,
            hub,
            acceptor,
        })
    }

    pub async fn serve(self, transport: musubi_transport::MemoryTransport) -> anyhow::Result<()> {
        self.hub
            .serve_with_limits(
                TcpListener::from_std(self.socket)?,
                self.acceptor,
                transport,
                SessionLimits::default(),
            )
            .await
    }
}

pub struct Hub {
    dir: PathBuf,
    identity: Identity,
    authorized: RwLock<Authorization>,
    // A local update wakes sessions without waiting for the cross-process poll.
    changed: watch::Sender<u64>,
}

impl Hub {
    pub fn open(dir: &Path) -> anyhow::Result<Self> {
        let dir = dir.join("tls");
        let lock = crate::lock::lock(&dir.join("state.lock"))?;
        let hub = Self::open_locked(dir, lock)?;
        hub.refresh()?;
        Ok(hub)
    }

    /// The listener checks authorization before admission. A bad authorization file
    /// mustn't prevent the local socket and ssh service starting after a restart.
    fn open_locked(dir: PathBuf, _lock: crate::lock::Lock) -> anyhow::Result<Self> {
        let identity_path = dir.join("identity.json");
        let identity = match read_private(&identity_path) {
            Ok(bytes) => serde_json::from_slice(&bytes)
                .map_err(|_| anyhow::anyhow!("invalid TLS hub identity in {identity_path:?}"))?,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                let identity = Identity::generate()?;
                write_private(&identity_path, &serde_json::to_vec(&identity)?)?;
                identity
            }
            Err(e) => return Err(e).context("reading TLS hub identity"),
        };
        let state_path = dir.join("authorization.json");
        if !state_path.exists() {
            write_private(&state_path, &serde_json::to_vec(&Authorization::default())?)?;
        }
        let (changed, _) = watch::channel(0);
        Ok(Self {
            dir,
            identity,
            authorized: RwLock::new(Authorization::default()),
            changed,
        })
    }

    fn update<T>(
        &self,
        change: impl FnOnce(&mut Authorization) -> anyhow::Result<T>,
    ) -> anyhow::Result<T> {
        let _lock = crate::lock::lock(&self.dir.join("state.lock"))?;
        let path = self.dir.join("authorization.json");
        let mut state = read_authorization(&path)?;
        let before = state.clone();
        let result = change(&mut state)?;
        if state != before {
            write_private(&path, &serde_json::to_vec(&state)?)?;
        }
        self.publish(state)?;
        Ok(result)
    }

    fn refresh(&self) -> anyhow::Result<()> {
        let path = self.dir.join("authorization.json");
        // State changes replace the file atomically. The lock also serializes simultaneous
        // refreshes with CLI updates. Timestamps aren't evidence of unchanged authorization:
        // filesystems can give separate updates the same timestamp. The hub reloads once per
        // timer/notification and at connection admission, never on a sync-message path.
        let _lock = crate::lock::lock(&self.dir.join("state.lock"))?;
        self.publish(read_authorization(&path)?)
    }

    fn publish(&self, state: Authorization) -> anyhow::Result<()> {
        let mut cached = self
            .authorized
            .write()
            .map_err(|_| anyhow::anyhow!("TLS authorization lock poisoned"))?;
        if *cached != state {
            *cached = state;
            self.changed
                .send_modify(|epoch| *epoch = epoch.wrapping_add(1));
        }
        Ok(())
    }

    async fn reload_authorization(self: &Arc<Self>) -> anyhow::Result<()> {
        // Cancelling a blocking lock wait leaves its thread behind. Try the lock once
        // per task so a stalled writer can't build up a queue of abandoned reloads.
        let mut backoff =
            crate::backoff::Backoff::new(Duration::from_millis(1), Duration::from_millis(100));
        loop {
            let hub = self.clone();
            let loaded = tokio::task::spawn_blocking(move || {
                let Some(_lock) = crate::lock::try_lock(&hub.dir.join("state.lock"))? else {
                    return anyhow::Ok(false);
                };
                hub.publish(read_authorization(&hub.dir.join("authorization.json"))?)?;
                Ok(true)
            })
            .await
            .context("TLS authorization reload task stopped")??;
            if loaded {
                return Ok(());
            }
            tokio::time::sleep(backoff.next()).await;
        }
    }

    pub fn invite(&self, single_use: bool) -> anyhow::Result<(String, String)> {
        let secret = random()?;
        let id = invitation_id(&secret)?;
        self.update(|state| {
            ensure!(
                !state.invitations.contains_key(&id),
                "cannot generate a fresh TLS invitation ID"
            );
            state.invitations.insert(
                id.clone(),
                Invite {
                    secret_hash: secret_tag(&secret),
                    single_use,
                    secret: None,
                },
            );
            Ok(())
        })?;
        let key = InvitationKey {
            version: 1,
            id: id.clone(),
            pin: hash(&self.identity.server_cert),
            secret,
        };
        Ok((id, encode_key(&key)?))
    }

    pub fn revoke_invite(&self, id: &str) -> anyhow::Result<()> {
        self.update(|state| {
            ensure!(
                state.invitations.remove(id).is_some(),
                "unknown TLS invitation ID"
            );
            Ok(())
        })
    }

    pub fn clients(&self) -> anyhow::Result<Vec<(String, String)>> {
        self.refresh()?;
        let cached = self
            .authorized
            .read()
            .map_err(|_| anyhow::anyhow!("TLS authorization lock poisoned"))?;
        cached
            .clients
            .iter()
            .map(|(id, label)| Ok((id.clone(), sanitize_label(label)?)))
            .collect()
    }

    pub fn invitations(&self) -> anyhow::Result<Vec<(String, bool)>> {
        self.refresh()?;
        Ok(self
            .authorized
            .read()
            .map_err(|_| anyhow::anyhow!("TLS authorization lock poisoned"))?
            .invitations
            .iter()
            .map(|(id, invite)| (id.clone(), invite.single_use))
            .collect())
    }

    pub fn revoke_client(&self, id: &str) -> anyhow::Result<()> {
        self.update(|state| {
            ensure!(state.clients.remove(id).is_some(), "unknown TLS client ID");
            Ok(())
        })
    }

    #[cfg(test)]
    fn enroll(&self, request: Enrollment) -> anyhow::Result<Vec<u8>> {
        self.enroll_with_deadline(request, None)
    }

    fn enroll_before(
        &self,
        request: Enrollment,
        deadline: tokio::time::Instant,
    ) -> anyhow::Result<Vec<u8>> {
        self.enroll_with_deadline(request, Some(deadline))
    }

    fn enroll_with_deadline(
        &self,
        request: Enrollment,
        deadline: Option<tokio::time::Instant>,
    ) -> anyhow::Result<Vec<u8>> {
        self.commit_enrollment(self.sign_enrollment(request, deadline)?)
    }

    fn sign_enrollment(
        &self,
        request: Enrollment,
        deadline: Option<tokio::time::Instant>,
    ) -> anyhow::Result<SignedEnrollment> {
        // Refuse an invalid secret before parsing or signing the untrusted CSR. Recheck below
        // while committing, since concurrent requests can pass this first check together.
        enrollment_in_time(deadline)?;
        self.update(|state| valid_invitation(state, &request.id, &request.secret).map(drop))?;
        enrollment_in_time(deadline)?;
        let (certificate, label) = self.identity.issue(&request.csr)?;
        Ok(SignedEnrollment {
            request,
            certificate,
            label,
            deadline,
        })
    }

    fn commit_enrollment(&self, signed: SignedEnrollment) -> anyhow::Result<Vec<u8>> {
        let SignedEnrollment {
            request,
            certificate,
            label,
            deadline,
        } = signed;
        self.update(|state| {
            enrollment_in_time(deadline)?;
            let single_use = valid_invitation(state, &request.id, &request.secret)?.single_use;
            if single_use {
                state.invitations.remove(&request.id);
            }
            state.clients.insert(hash(&certificate), label);
            Ok(())
        })?;
        Ok(certificate)
    }

    fn authorized(&self, id: &str) -> bool {
        self.authorized
            .read()
            .is_ok_and(|state| state.clients.contains_key(id))
    }

    fn watch_client(&self, id: &str) -> anyhow::Result<watch::Receiver<u64>> {
        self.watch_if(|| self.authorized(id))
    }

    fn watch_if(&self, check: impl FnOnce() -> bool) -> anyhow::Result<watch::Receiver<u64>> {
        // Subscribe before checking. Otherwise a revocation between the two could leave
        // the session asleep forever, even with regular reloads of the same file.
        let changed = self.changed.subscribe();
        ensure!(check(), "TLS client was revoked");
        Ok(changed)
    }

    async fn recheck_client(
        &self,
        id: &str,
        changed: &mut watch::Receiver<u64>,
    ) -> anyhow::Result<()> {
        changed.changed().await?;
        ensure!(self.authorized(id), "TLS client was revoked");
        Ok(())
    }

    fn server_config(self: &Arc<Self>) -> anyhow::Result<rustls::ServerConfig> {
        let ca_key = KeyPair::from_pem(&self.identity.ca_key_pem)?;
        let ca = CertificateParams::from_ca_cert_pem(&self.identity.ca_cert_pem)?
            .self_signed(&ca_key)?;
        let mut roots = RootCertStore::empty();
        roots.add(ca.der().clone())?;
        let verifier = rustls::server::WebPkiClientVerifier::builder_with_provider(
            Arc::new(roots),
            provider(),
        )
        .allow_unauthenticated()
        .build()?;
        let verifier = AuthorizedVerifier {
            inner: verifier,
            hub: self.clone(),
        };
        let mut config = rustls::ServerConfig::builder_with_provider(provider())
            .with_protocol_versions(&[&rustls::version::TLS13])?
            .with_client_cert_verifier(Arc::new(verifier))
            .with_single_cert(
                vec![CertificateDer::from(self.identity.server_cert.clone())],
                PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(self.identity.server_key.clone())),
            )?;
        config.session_storage = Arc::new(rustls::server::NoServerSessionStorage {});
        config.send_tls13_tickets = 0;
        Ok(config)
    }

    pub fn acceptor(self: &Arc<Self>) -> anyhow::Result<TlsAcceptor> {
        let config = self.server_config().map_err(|_| {
            anyhow::anyhow!(
                "invalid TLS hub identity in {:?}",
                self.dir.join("identity.json")
            )
        })?;
        Ok(TlsAcceptor::from(Arc::new(config)))
    }

    async fn serve_with_limits(
        self: Arc<Self>,
        listener: TcpListener,
        acceptor: TlsAcceptor,
        transport: musubi_transport::MemoryTransport,
        limits: SessionLimits,
    ) -> anyhow::Result<()> {
        let relay = BoundedRelay::new(transport, RELAY_BYTES);
        let handshakes = Arc::new(Semaphore::new(limits.handshakes));
        let unauthenticated = Arc::new(Semaphore::new(limits.unauthenticated));
        let authenticated = Arc::new(Semaphore::new(limits.authenticated));
        let mut sessions = JoinSet::new();
        let mut log = SessionLog::default();
        // A notification normally ends revoked sessions immediately. Poll as well while
        // sessions are open, since events can be lost or watching can be unavailable.
        let mut poll = tokio::time::interval(POLL);
        poll.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
        let (changes, mut changed) = tokio::sync::mpsc::channel(1);
        let _watcher = notify::recommended_watcher(move |event: notify::Result<notify::Event>| {
            if authorization_event_relevant(&event) {
                let _sent = changes.try_send(());
            }
        })
        .and_then(|mut watcher| {
            watcher.watch(&self.dir, notify::RecursiveMode::NonRecursive)?;
            Ok(watcher)
        })
        .map_err(|err| tracing::warn!("polling TLS authorization: {err}"));
        let mut authorization_available = true;
        loop {
            let incoming = tokio::select! {
                Some(()) = changed.recv() => None,
                _ = poll.tick(), if !authorization_available || !sessions.is_empty() => None,
                Some(result) = sessions.join_next(), if !sessions.is_empty() => {
                    log.finished(result);
                    continue;
                }
                (socket, _) = accept_with_retry(|| listener.accept()), if authorization_available => {
                    let Ok(handshake) = handshakes.clone().try_acquire_owned() else {
                        log.full("handshake");
                        continue;
                    };
                    Some((socket, handshake))
                }
            };

            // A separate administration process may have revoked a client just before
            // accept. Read the file off the async worker before admitting a certificate.
            let deadline = tokio::time::Instant::now() + limits.authentication_deadline;
            let reload = timeout_at(deadline, self.reload_authorization()).await;
            if let Err(err) = reload
                .context("TLS authorization reload timed out")
                .and_then(|r| r)
            {
                if authorization_available {
                    tracing::warn!("TLS authorization is unavailable: {err}");
                }
                sessions.abort_all();
                authorization_available = false;
                continue;
            }
            authorization_available = true;
            if let Some((socket, handshake)) = incoming {
                let hub = self.clone();
                let acceptor = acceptor.clone();
                let relay = relay.clone();
                let admission = ConnectionAdmission {
                    handshake,
                    unauthenticated: unauthenticated.clone(),
                    authenticated: authenticated.clone(),
                    deadline,
                };
                sessions
                    .spawn(async move { hub.connection(socket, acceptor, relay, admission).await });
            }
        }
    }

    async fn connection(
        self: Arc<Self>,
        socket: TcpStream,
        acceptor: TlsAcceptor,
        relay: BoundedRelay,
        admission: ConnectionAdmission,
    ) -> Result<(), SessionFailure> {
        use SessionFailure::{Capacity, Hub, Peer};
        let ConnectionAdmission {
            handshake,
            unauthenticated,
            authenticated,
            deadline,
        } = admission;
        configure_socket(&socket).map_err(|_| Hub("configuring TCP socket"))?;
        let admitted = timeout_at(deadline, async {
            let mut stream = acceptor
                .accept(socket)
                .await
                .map_err(|_| Peer("handshake failed"))?;
            let id = stream
                .get_ref()
                .1
                .peer_certificates()
                .and_then(|certs| certs.first())
                .map(|cert| hash(cert.as_ref()));
            let mut mode = [0; 8];
            stream
                .read_exact(&mut mode)
                .await
                .map_err(|_| Peer("reading stream mode"))?;
            if &mode == ENROLL && id.is_none() {
                let permit = unauthenticated
                    .try_acquire_owned()
                    .map_err(|_| Capacity("enrollment"))?;
                drop(handshake);
                let bytes = read_exchange(&mut stream)
                    .await
                    .map_err(|_| Peer("reading enrollment"))?;
                let response = match decode_enrollment(&bytes) {
                    Ok(request) => {
                        let hub = self.clone();
                        tokio::task::spawn_blocking(move || {
                            let _permit = permit;
                            enrollment_reply(hub.enroll_before(request, deadline))
                        })
                        .await
                        .map_err(|_| Hub("enrollment task stopped"))?
                    }
                    Err(err) => enrollment_reply(Err(err.context(Refusal("invalid request")))),
                };
                let reply =
                    serde_json::to_vec(&response).map_err(|_| Hub("encoding enrollment reply"))?;
                write_exchange(&mut stream, &reply)
                    .await
                    .map_err(|_| Peer("writing enrollment reply"))?;
                stream
                    .shutdown()
                    .await
                    .map_err(|_| Peer("closing enrollment stream"))?;
                return Ok(None);
            }
            if &mode != SYNC {
                return Err(Peer("invalid stream mode"));
            }
            let id = id.ok_or(Peer("sync requires a client certificate"))?;
            let changed = self.watch_client(&id).map_err(|_| Peer("client revoked"))?;
            let permit = authenticated
                .try_acquire_owned()
                .map_err(|_| Capacity("sync"))?;
            drop(handshake);
            Ok(Some((stream, id, changed, permit)))
        })
        .await
        .map_err(|_| Peer("authentication timed out"))??;
        let Some((stream, id, mut changed, _permit)) = admitted else {
            return Ok(());
        };
        let (reader, writer) = tokio::io::split(stream);
        let serve = relay.serve(reader, writer);
        tokio::pin!(serve);
        loop {
            tokio::select! {
                result = &mut serve => return result.map_err(|error| {
                    if error.kind() == io::ErrorKind::OutOfMemory {
                        Capacity("sync buffer")
                    } else {
                        Peer("sync stream failed")
                    }
                }),
                result = self.recheck_client(&id, &mut changed) => result.map_err(|_| Peer("client revoked"))?,
            }
        }
    }
}

fn read_authorization(path: &Path) -> anyhow::Result<Authorization> {
    let mut state: Authorization = serde_json::from_slice(&read_private(path)?)
        .map_err(|_| anyhow::anyhow!("invalid TLS hub authorization state"))?;
    for (id, invite) in &state.invitations {
        ensure!(
            codec::valid_token(id) && codec::valid_token(&invite.secret_hash),
            "invalid stored TLS invitation"
        );
        ensure!(
            invite.single_use || invite.secret.is_none(),
            "invalid stored TLS invitation secret"
        );
        if let Some(secret) = &invite.secret {
            ensure!(
                invitation_id(secret)? == *id && verify_secret(secret, &invite.secret_hash),
                "invalid stored single-use TLS invitation"
            );
        }
    }
    for (id, label) in &state.clients {
        ensure!(
            codec::valid_token(id) && sanitize_label(label)? == *label,
            "invalid stored TLS client"
        );
    }
    // Compatibility until 2027-03-23: discard old plaintext only after validating the
    // whole file. All callers hold state.lock, including the listener's reload.
    if state
        .invitations
        .values()
        .any(|invite| invite.secret.is_some())
    {
        for invite in state.invitations.values_mut() {
            invite.secret = None;
        }
        write_private(path, &serde_json::to_vec(&state)?)?;
    }
    Ok(state)
}

struct AuthorizedVerifier {
    inner: Arc<dyn ClientCertVerifier>,
    hub: Arc<Hub>,
}

impl std::fmt::Debug for AuthorizedVerifier {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("AuthorizedVerifier")
    }
}

impl ClientCertVerifier for AuthorizedVerifier {
    fn client_auth_mandatory(&self) -> bool {
        false
    }
    fn root_hint_subjects(&self) -> &[DistinguishedName] {
        self.inner.root_hint_subjects()
    }
    fn verify_client_cert(
        &self,
        end: &CertificateDer<'_>,
        intermediates: &[CertificateDer<'_>],
        now: UnixTime,
    ) -> Result<ClientCertVerified, rustls::Error> {
        self.inner.verify_client_cert(end, intermediates, now)?;
        if !self.hub.authorized(&hash(end.as_ref())) {
            return Err(rustls::Error::InvalidCertificate(
                rustls::CertificateError::ApplicationVerificationFailure,
            ));
        }
        Ok(ClientCertVerified::assertion())
    }
    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        self.inner.verify_tls12_signature(message, cert, dss)
    }
    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        self.inner.verify_tls13_signature(message, cert, dss)
    }
    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.inner.supported_verify_schemes()
    }
}

#[derive(Clone, Copy, Debug)]
enum PinSource {
    Invitation,
    SavedCredentials,
}

#[derive(Debug)]
struct PinMismatch(PinSource);

impl std::fmt::Display for PinMismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            PinSource::Invitation => f.write_str("TLS hub identity does not match the invitation"),
            PinSource::SavedCredentials => {
                f.write_str("TLS hub identity does not match this machine's saved hub identity")
            }
        }
    }
}

impl std::error::Error for PinMismatch {}

#[derive(Debug)]
struct PinnedVerifier {
    pin: String,
    source: PinSource,
    algorithms: rustls::crypto::WebPkiSupportedAlgorithms,
}

impl ServerCertVerifier for PinnedVerifier {
    fn verify_server_cert(
        &self,
        end: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        _name: &ServerName<'_>,
        _ocsp: &[u8],
        _now: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        if hash(end.as_ref()) != self.pin {
            return Err(rustls::Error::Other(rustls::OtherError(Arc::new(
                PinMismatch(self.source),
            ))));
        }
        Ok(ServerCertVerified::assertion())
    }
    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls12_signature(message, cert, dss, &self.algorithms)
    }
    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls13_signature(message, cert, dss, &self.algorithms)
    }
    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.algorithms.supported_schemes()
    }
}

async fn read_exchange(stream: &mut (impl AsyncRead + Unpin)) -> anyhow::Result<Vec<u8>> {
    let len = usize::try_from(stream.read_u32().await?)?;
    ensure!(len <= MAX_EXCHANGE, "TLS enrollment message too large");
    let mut bytes = vec![0; len];
    stream.read_exact(&mut bytes).await?;
    Ok(bytes)
}

async fn write_exchange(
    stream: &mut (impl AsyncWrite + Unpin),
    bytes: &[u8],
) -> anyhow::Result<()> {
    ensure!(
        bytes.len() <= MAX_EXCHANGE,
        "TLS enrollment message too large"
    );
    stream.write_u32(u32::try_from(bytes.len())?).await?;
    stream.write_all(bytes).await?;
    stream.flush().await?;
    Ok(())
}

#[derive(Clone, Serialize, Deserialize)]
struct Credentials {
    pin: String,
    certificate: Vec<u8>,
    private_key: Vec<u8>,
}

fn credential_path(hub: &str) -> anyhow::Result<PathBuf> {
    let (_, address) = endpoint(hub)?;
    Ok(crate::config::state_dir()?
        .join("tls")
        .join(format!("{}.json", hash(address.as_bytes()))))
}

pub fn has_credentials(hub: &str) -> anyhow::Result<bool> {
    Ok(read_credentials(hub)?.is_some())
}

fn read_credentials(hub: &str) -> anyhow::Result<Option<Credentials>> {
    match read_private(credential_path(hub)?) {
        Ok(bytes) => serde_json::from_slice(&bytes)
            .map(Some)
            .context("invalid TLS client credentials")
            .map_err(|err| reenroll(err, hub)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e).context("reading TLS client credentials"),
    }
}

fn reenroll(err: anyhow::Error, hub: &str) -> anyhow::Error {
    crate::ui::with_hint(
        err,
        format!(
            "Run `musubi enroll --hub {}` with a fresh invitation to re-enroll",
            crate::ui::shell_word(hub)
        ),
    )
}

fn client_config(
    pin: String,
    credentials: Option<Credentials>,
) -> anyhow::Result<rustls::ClientConfig> {
    let source = if credentials.is_some() {
        PinSource::SavedCredentials
    } else {
        PinSource::Invitation
    };
    let builder = rustls::ClientConfig::builder_with_provider(provider())
        .with_protocol_versions(&[&rustls::version::TLS13])?;
    let verifier = PinnedVerifier {
        pin,
        source,
        algorithms: builder.crypto_provider().signature_verification_algorithms,
    };
    let builder = builder
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(verifier));
    let mut config = match credentials {
        Some(credentials) => builder.with_client_auth_cert(
            vec![CertificateDer::from(credentials.certificate)],
            PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(credentials.private_key)),
        )?,
        None => builder.with_no_client_auth(),
    };
    // Each connection proves both keys afresh; a resumed session must not skip authorization.
    config.resumption = rustls::client::Resumption::disabled();
    Ok(config)
}

fn tls_requires_reenrollment(error: &io::Error) -> bool {
    let Some(error) = error
        .get_ref()
        .and_then(|error| error.downcast_ref::<rustls::Error>())
    else {
        return false;
    };
    match error {
        rustls::Error::AlertReceived(rustls::AlertDescription::AccessDenied) => true,
        rustls::Error::Other(other) => other.0.downcast_ref::<PinMismatch>().is_some(),
        _ => false,
    }
}

/// Idle subscribers need to notice a dead peer even if nobody sends an update.
/// Probe on both ends so the hub also frees the client's session slot.
fn configure_socket(socket: &TcpStream) -> io::Result<()> {
    socket.set_nodelay(true)?;
    let probes = socket2::TcpKeepalive::new()
        .with_time(Duration::from_secs(30))
        .with_interval(Duration::from_secs(5));
    socket2::SockRef::from(socket).set_tcp_keepalive(&probes)
}

async fn dial(
    hub: &str,
    config: rustls::ClientConfig,
) -> anyhow::Result<tokio_rustls::client::TlsStream<TcpStream>> {
    let (host, address) = endpoint(hub)?;
    let socket = TcpStream::connect(&address).await.with_context(|| {
        format!("cannot reach TLS hub at {hub}; check the address and that the hub is running")
    })?;
    configure_socket(&socket)?;
    match TlsConnector::from(Arc::new(config))
        .connect(ServerName::try_from(host)?, socket)
        .await
    {
        Ok(stream) => Ok(stream),
        Err(error) if tls_requires_reenrollment(&error) => Err(reenroll(
            anyhow::Error::new(error).context("TLS hub authentication failed"),
            hub,
        )),
        Err(error) => Err(anyhow::Error::new(error)
            .context("TLS hub authentication failed; check the hub address")),
    }
}

/// Explicit enrollment replaces old credentials only after a successful, pinned exchange.
pub async fn prepare(hub: &str, key: &str, label: &str) -> anyhow::Result<()> {
    let path = credential_path(hub)?;
    crate::config::create_state_dir()?;
    prepare_at(hub, key, label, &path).await
}

async fn prepare_at(hub: &str, key: &str, label: &str, path: &Path) -> anyhow::Result<()> {
    use std::io::Write as _;

    let dir = path.parent().context("invalid TLS credential path")?;
    crate::socket::create_private_dir(dir)?;
    // Discover an inaccessible file or a volume that can't protect the new key before
    // spending a single-use invitation. Never hold the state lock across a network call.
    let existing = || match read_private(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e).with_context(|| format!("reading TLS client credentials at {path:?}")),
    };
    existing()?;
    #[cfg(windows)]
    let (_staging, mut tmp) = windows::private_tempfile(dir)?;
    #[cfg(not(windows))]
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;

    let credentials = remote_credentials(hub, key, label).await?;
    let bytes = serde_json::to_vec(&credentials)?;
    let _lock = crate::lock::lock(&path.with_extension("lock"))?;
    if existing()?.as_ref() != Some(&bytes) {
        tmp.write_all(&bytes)?;
        tmp.into_temp_path()
            .persist(path)
            .with_context(|| format!("writing {path:?}"))?;
    }
    Ok(())
}

async fn remote_credentials(hub: &str, key: &str, label: &str) -> anyhow::Result<Credentials> {
    validate_endpoint(hub)?;
    let label = sanitize_label(label)?;
    let invitation = decode_key(key)?;
    let private = KeyPair::generate()?;
    let mut params = CertificateParams::new(Vec::<String>::new())?;
    params.distinguished_name = rcgen::DistinguishedName::new();
    params
        .distinguished_name
        .push(rcgen::DnType::CommonName, label);
    let csr = params.serialize_request(&private)?;
    let request = Enrollment {
        version: 1,
        id: invitation.id,
        secret: invitation.secret,
        csr: csr.der().to_vec(),
    };
    let exchange = async {
        // The complete TLS handshake, including its cryptographic signatures, precedes
        // the first write of the secret. No early data or session resumption is enabled.
        let mut stream = dial(hub, client_config(invitation.pin.clone(), None)?).await?;
        stream.write_all(ENROLL).await?;
        write_exchange(&mut stream, &serde_json::to_vec(&request)?).await?;
        let response = decode_reply(&read_exchange(&mut stream).await?)?;
        let certificate = response.certificate.context(
            "TLS enrollment refused; run `musubi hub invite --single-use` on the hub's machine \
                 for a new invitation",
        )?;
        let credentials = Credentials {
            pin: invitation.pin,
            certificate,
            private_key: private.serialize_der(),
        };
        // Check that the hub certified the key this client generated, before persisting it.
        client_config(credentials.pin.clone(), Some(credentials.clone()))?;
        Ok::<_, anyhow::Error>(credentials)
    };
    timeout(DEADLINE, exchange)
        .await
        .context("TLS enrollment timed out")?
}

fn sync_start_error(error: io::Error, hub: &str) -> anyhow::Error {
    if tls_requires_reenrollment(&error) {
        return reenroll(
            anyhow::Error::new(error).context("TLS client is not authorized by the hub"),
            hub,
        );
    }
    anyhow::Error::new(error).context(
        "TLS hub closed the connection before sync started; retry or check the hub address",
    )
}

#[derive(Clone)]
pub struct Link {
    hub: String,
    health: Arc<Mutex<Health>>,
}

#[derive(Default)]
struct Health {
    connected_once: bool,
    problem: Option<String>,
}

impl Link {
    pub fn new(hub: &str) -> anyhow::Result<Self> {
        validate_endpoint(hub)?;
        Ok(Self {
            hub: hub.to_owned(),
            health: Arc::default(),
        })
    }
    pub fn problem(&self) -> Option<String> {
        self.health.lock().ok().and_then(|h| h.problem.clone())
    }
}

#[async_trait]
impl Connector for Link {
    async fn connect(&self) -> io::Result<(Reader, Writer)> {
        let connect = async {
            let credentials = read_credentials(&self.hub)?
                .context("no TLS client credentials")
                .map_err(|err| reenroll(err, &self.hub))?;
            let config = client_config(credentials.pin.clone(), Some(credentials))
                .map_err(|err| reenroll(err, &self.hub))?;
            let mut stream = dial(&self.hub, config).await?;
            stream.write_all(SYNC).await?;
            stream.flush().await?;
            // Read one greeting byte so TLS alerts (including revoked clients) are observed
            // here, rather than being mistaken for a successfully connected sync stream.
            let mut first = [0; 1];
            stream
                .read_exact(&mut first)
                .await
                .map_err(|error| sync_start_error(error, &self.hub))?;
            let (reader, writer) = tokio::io::split(stream);
            let reader = io::Cursor::new(first).chain(reader);
            Ok::<(Reader, Writer), anyhow::Error>((Box::new(reader), Box::new(writer)))
        };
        let result = match timeout(DEADLINE, connect).await {
            Ok(result) => result,
            Err(_) => Err(anyhow::anyhow!(
                "TLS connection timed out; check the hub address"
            )),
        };
        let mut health = self
            .health
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        match result {
            Ok(stream) => {
                health.connected_once = true;
                health.problem = None;
                Ok(stream)
            }
            Err(err) => {
                let message = crate::ui::message_with_hints(&err);
                health.problem = Some(message.clone());
                // On first contact surface credential failures immediately. An established
                // daemon link keeps retrying so replacement credentials take effect.
                let kind = if !health.connected_once && crate::ui::has_hint(&err) {
                    io::ErrorKind::InvalidData
                } else {
                    io::ErrorKind::Other
                };
                Err(io::Error::new(kind, message))
            }
        }
    }

    fn not_hub(&self, why: &io::Error) {
        if let Ok(mut health) = self.health.lock() {
            health.problem = Some(format!("TLS hub did not speak the sync protocol: {why}"));
        }
    }
}

/// Pure, bounded decoders for the enrollment fuzz target; never writes state or opens sockets.
#[cfg(any(fuzzing, test))]
pub fn fuzz_enrollment(bytes: &[u8]) {
    codec::fuzz(bytes);
}

#[cfg(test)]
mod conformance;

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;
    use bytes::Bytes;
    use musubi_transport::{MemoryNetwork, MemoryTransport, StreamTransport, Transport as _};

    struct Server {
        dir: tempfile::TempDir,
        hub: Arc<Hub>,
        address: String,
        network: MemoryTransport,
        task: tokio::task::JoinHandle<anyhow::Result<()>>,
    }

    impl Drop for Server {
        fn drop(&mut self) {
            self.task.abort();
        }
    }

    impl Server {
        async fn start() -> anyhow::Result<Self> {
            Self::start_with_limits(SessionLimits::default()).await
        }

        async fn start_with_limits(limits: SessionLimits) -> anyhow::Result<Self> {
            let dir = musubi_testutil::tempdir();
            let hub = Arc::new(Hub::open(dir.path())?);
            let listener = TcpListener::bind("127.0.0.1:0").await?;
            let address = format!("musubi://{}", listener.local_addr()?);
            let network = MemoryNetwork::new(1, 1024 * 1024).connect();
            let task = tokio::spawn(hub.clone().serve_with_limits(
                listener,
                hub.acceptor()?,
                network.clone(),
                limits,
            ));
            Ok(Self {
                dir,
                hub,
                address,
                network,
                task,
            })
        }
    }

    pub(super) fn enrollment_request(key: &str) -> anyhow::Result<Enrollment> {
        let invitation = decode_key(key)?;
        let private = KeyPair::generate()?;
        let csr = CertificateParams::new(Vec::<String>::new())?.serialize_request(&private)?;
        Ok(Enrollment {
            version: 1,
            id: invitation.id,
            secret: invitation.secret,
            csr: csr.der().to_vec(),
        })
    }

    async fn sync_stream(
        address: &str,
        credentials: Credentials,
    ) -> anyhow::Result<tokio_rustls::client::TlsStream<TcpStream>> {
        let mut stream = dial(
            address,
            client_config(credentials.pin.clone(), Some(credentials))?,
        )
        .await?;
        assert_eq!(
            stream
                .get_ref()
                .1
                .negotiated_key_exchange_group()
                .map(|group| group.name()),
            Some(rustls::NamedGroup::X25519MLKEM768)
        );
        stream.write_all(SYNC).await?;
        let mut greeting = vec![0; musubi_transport::stream::GREETING.len()];
        timeout(Duration::from_secs(2), stream.read_exact(&mut greeting)).await??;
        ensure!(
            greeting == musubi_transport::stream::GREETING,
            "incorrect greeting"
        );
        let _limit = stream.read_u32().await?;
        Ok(stream)
    }

    struct TestConnector {
        address: String,
        credentials: Credentials,
    }

    #[async_trait]
    impl Connector for TestConnector {
        async fn connect(&self) -> io::Result<(Reader, Writer)> {
            let config =
                client_config(self.credentials.pin.clone(), Some(self.credentials.clone()))
                    .map_err(io::Error::other)?;
            let mut stream = dial(&self.address, config)
                .await
                .map_err(io::Error::other)?;
            stream.write_all(SYNC).await?;
            let (reader, writer) = tokio::io::split(stream);
            Ok((Box::new(reader), Box::new(writer)))
        }
    }

    #[test]
    fn mnemonic_invitations_preserve_credentials_and_reject_typing_errors() -> anyhow::Result<()> {
        let key = InvitationKey {
            version: 1,
            id: invitation_id(&URL_SAFE_NO_PAD.encode([0; 32]))?,
            pin: URL_SAFE_NO_PAD.encode([255; 32]),
            secret: URL_SAFE_NO_PAD.encode([0; 32]),
        };
        let zero = format!("{}art", "abandon ".repeat(23));
        let ones = format!("{}vote", "zoo ".repeat(23));
        let short = InvitationKey {
            version: 1,
            id: invitation_id(&key.secret)?,
            pin: key.pin.clone(),
            secret: key.secret.clone(),
        };
        assert_eq!(short.id, "4_ND4NFNj4Qn0DiTFcf9s2dQ141uez5bRSDWQhQpcKg");
        let short_text = format!("{ones} {zero}");
        assert_eq!(encode_key(&short)?, short_text);
        for text in [
            short_text.clone(),
            short_text.to_ascii_uppercase().replace(' ', "\n  "),
        ] {
            let decoded = decode_key(&text)?;
            assert_eq!(decoded.id, short.id);
            assert_eq!(decoded.pin, short.pin);
            assert_eq!(decoded.secret, short.secret);
        }
        for invalid in [
            short_text.replacen("vote", "zoo", 1),
            short_text.replacen("art", "abandon", 1),
            format!("not-a-word {short_text}"),
            format!("{short_text} abandon"),
        ] {
            assert!(decode_key(&invalid).is_err());
        }
        fuzz_enrollment(short_text.as_bytes());
        let expected = format!("{zero} {ones} {zero}");
        assert!(decode_key(&expected).is_err());
        fuzz_enrollment(expected.as_bytes());
        let distinct = InvitationKey {
            version: 1,
            id: invitation_id(&URL_SAFE_NO_PAD.encode([3; 32]))?,
            pin: URL_SAFE_NO_PAD.encode([2; 32]),
            secret: URL_SAFE_NO_PAD.encode([3; 32]),
        };
        let decoded = decode_key(&encode_key(&distinct)?)?;
        assert_eq!(decoded.id, distinct.id);
        assert_eq!(decoded.pin, distinct.pin);
        assert_eq!(decoded.secret, distinct.secret);
        for invalid in [
            expected.replacen("abandon", "notaword", 1),
            expected.replacen("art", "abandon", 1),
            expected.split_once(' ').unwrap().1.to_owned(),
            format!("{expected} abandon"),
            " ".repeat(1025),
        ] {
            assert!(decode_key(&invalid).is_err());
        }
        let err = decode_key("not an invitation")
            .err()
            .context("malformed invitation accepted")?;
        assert!(err.to_string().contains("48-word invitation"));
        assert!(err.to_string().contains("musubi hub invite --single-use"));
        Ok(())
    }

    #[test]
    fn endpoints_and_bounded_decoders() -> anyhow::Result<()> {
        for valid in [
            "musubi://example.test:443",
            "musubi://127.0.0.1:123",
            "musubi://[::1]:443",
        ] {
            validate_endpoint(valid)?;
        }
        for invalid in [
            "musubi://host",
            "musubi://host:0",
            "musubi://host:65536",
            "musubi://a@host:123",
            "musubi://host:123/path",
            "musubi://host:123?query",
            "musubi://host:123#fragment",
            "musubi://::1:123",
            "musubi://[bad]:123",
        ] {
            assert!(validate_endpoint(invalid).is_err(), "{invalid}");
        }
        assert!(decode_key(&"A".repeat(1025)).is_err());
        assert!(decode_enrollment(&vec![0; MAX_EXCHANGE + 1]).is_err());
        assert!(decode_reply(&vec![0; MAX_EXCHANGE + 1]).is_err());
        for bytes in [b"".as_slice(), b"{}", b"{\"version\":1}", b"\xff", ENROLL] {
            fuzz_enrollment(bytes);
        }
        Ok(())
    }

    #[test]
    fn pathless_watcher_events_refresh_authorization() {
        let rescan = notify::Event::new(notify::EventKind::Other);
        assert!(authorization_event_relevant(&Ok(rescan)));
        let access = notify::Event::new(notify::EventKind::Access(notify::event::AccessKind::Any));
        assert!(!authorization_event_relevant(&Ok(access)));
        let unrelated =
            notify::Event::new(notify::EventKind::Modify(notify::event::ModifyKind::Any))
                .add_path(PathBuf::from("unrelated"));
        assert!(!authorization_event_relevant(&Ok(unrelated)));
    }

    #[tokio::test(start_paused = true)]
    async fn transient_accept_errors_are_retried() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        let attempts = Arc::new(AtomicUsize::new(0));
        let counted = attempts.clone();
        let accepting = tokio::spawn(accept_with_retry(move || {
            let attempt = counted.fetch_add(1, Ordering::Relaxed);
            std::future::ready(match attempt {
                0 => Err(io::Error::from(io::ErrorKind::ConnectionAborted)),
                1 => Err(io::Error::other("too many open files")),
                _ => Ok("accepted"),
            })
        }));
        tokio::task::yield_now().await;
        assert_eq!(attempts.load(Ordering::Relaxed), 1);
        tokio::time::advance(Duration::from_millis(9)).await;
        assert_eq!(attempts.load(Ordering::Relaxed), 1);
        tokio::time::advance(Duration::from_millis(1)).await;
        tokio::task::yield_now().await;
        assert_eq!(attempts.load(Ordering::Relaxed), 2);
        tokio::time::advance(Duration::from_millis(19)).await;
        assert_eq!(attempts.load(Ordering::Relaxed), 2);
        tokio::time::advance(Duration::from_millis(1)).await;
        assert_eq!(accepting.await.unwrap(), "accepted");
        assert_eq!(attempts.load(Ordering::Relaxed), 3);
    }

    #[tokio::test]
    async fn installed_listener_must_answer_as_this_hub() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let mut listen: std::net::SocketAddr =
            server.address.trim_start_matches("musubi://").parse()?;
        listen.set_ip(std::net::Ipv4Addr::UNSPECIFIED.into());
        check_listener(server.dir.path(), listen).await?;
        let dir = musubi_testutil::tempdir();
        Hub::open(dir.path())?;
        assert!(check_listener(dir.path(), listen).await.is_err());
        Ok(())
    }

    #[test]
    fn session_diagnostics_keep_error_payloads_private() -> anyhow::Result<()> {
        let kept = crate::tests::Kept::default();
        let writer = kept.clone();
        let subscriber = tracing_subscriber::fmt()
            .with_max_level(tracing::Level::DEBUG)
            .with_writer(move || writer.clone())
            .with_ansi(false)
            .finish();
        tracing::subscriber::with_default(subscriber, || {
            let refused = anyhow::anyhow!("private request").context(Refusal("invalid request"));
            let storage = io::Error::new(io::ErrorKind::PermissionDenied, "private file");
            let peer = enrollment_reply(Err(refused));
            let hub = enrollment_reply(Err(storage.into()));
            assert!(peer.certificate.is_none());
            assert!(hub.certificate.is_none());
            let mut log = SessionLog::default();
            log.finished(Ok(Err(SessionFailure::Peer("handshake failed"))));
            log.finished(Ok(Err(SessionFailure::Hub("enrollment task stopped"))));
            log.finished(Ok(Err(SessionFailure::Capacity("sync"))));
            log.full("handshake");
        });
        let log = String::from_utf8(kept.0.lock().unwrap().clone())?;
        assert!(!log.contains("private"), "{log}");
        for (level, message) in [
            ("DEBUG", "TLS enrollment refused: invalid request"),
            ("WARN", "TLS enrollment failed accessing hub state"),
            ("DEBUG", "TLS session ended: handshake failed"),
            ("WARN", "TLS session failed: enrollment task stopped"),
            ("WARN", "TLS sync capacity full"),
            ("DEBUG", "TLS handshake capacity full"),
        ] {
            assert!(
                log.lines()
                    .any(|line| line.contains(level) && line.contains(message)),
                "{log}"
            );
        }
        Ok(())
    }

    #[test]
    fn invalid_secret_or_csr_does_not_consume_single_use_invitation() -> anyhow::Result<()> {
        let dir = musubi_testutil::tempdir();
        let hub = Hub::open(dir.path())?;
        let (id, text) = hub.invite(true)?;
        let invitation = decode_key(&text)?;
        let key = KeyPair::generate()?;
        let csr = CertificateParams::new(Vec::<String>::new())?.serialize_request(&key)?;
        let request = |secret, csr| Enrollment {
            version: 1,
            id: id.clone(),
            secret,
            csr,
        };
        let hostile = request(random()?, vec![0]);
        let hostile = decode_enrollment(&serde_json::to_vec(&hostile)?)?;
        let err = hub.enroll(hostile).unwrap_err();
        assert_eq!(err.to_string(), "enrollment refused");
        assert!(hub.enroll(request(random()?, csr.der().to_vec())).is_err());
        assert!(
            hub.enroll(request(invitation.secret.clone(), vec![0]))
                .is_err()
        );
        // A structurally valid CSR with a forged signature must also be refused.
        let mut forged = csr.der().to_vec();
        if let Some(last) = forged.last_mut() {
            *last ^= 1;
        }
        assert!(
            hub.enroll(request(invitation.secret.clone(), forged))
                .is_err()
        );
        assert_eq!(hub.invitations()?, vec![(id.clone(), true)]);
        assert!(hub.clients()?.is_empty());
        let certificate = hub.enroll(request(invitation.secret, csr.der().to_vec()))?;
        assert_eq!(
            hub.clients()?,
            vec![(hash(&certificate), csr_label(csr.der())?)]
        );
        assert!(hub.invitations()?.is_empty());
        assert!(hub.enroll(enrollment_request(&text)?).is_err());
        Ok(())
    }

    #[test]
    fn expired_enrollment_does_not_consume_its_invitation() -> anyhow::Result<()> {
        let dir = musubi_testutil::tempdir();
        let hub = Hub::open(dir.path())?;
        let (id, text) = hub.invite(true)?;
        let err = hub
            .enroll_before(enrollment_request(&text)?, tokio::time::Instant::now())
            .unwrap_err();
        assert_eq!(err.to_string(), "TLS enrollment timed out");
        assert_eq!(hub.invitations()?, vec![(id, true)]);
        assert!(hub.clients()?.is_empty());
        Ok(())
    }

    #[tokio::test]
    async fn invalid_invitation_leaves_no_staged_credentials() -> anyhow::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("client.json");
        let err = prepare_at("musubi://127.0.0.1:123", "invalid", "alpha", &path)
            .await
            .unwrap_err();
        assert!(err.to_string().contains("48-word invitation"), "{err}");
        assert_eq!(fs::read_dir(dir.path())?.count(), 0);
        Ok(())
    }

    #[tokio::test]
    async fn an_unusable_credential_file_leaves_the_invitation_unspent() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let (id, key) = server.hub.invite(true)?;
        let path = server.dir.path().join("client.json");
        #[cfg(windows)]
        {
            write_private(&path, b"old")?;
            fs::hard_link(&path, server.dir.path().join("alias"))?;
        }
        #[cfg(not(windows))]
        fs::create_dir(&path)?;
        let err = prepare_at(&server.address, &key, "alpha", &path)
            .await
            .unwrap_err();
        assert!(err.to_string().contains("client.json"), "{err}");
        assert_eq!(server.hub.invitations()?, vec![(id, true)]);
        assert!(server.hub.clients()?.is_empty());
        Ok(())
    }

    #[tokio::test]
    async fn enrollment_after_listener_start_needs_no_hub_restart() -> anyhow::Result<()> {
        let server = Server::start().await?;
        // Complete a handshake before creating the invitation, so the listener is already
        // running rather than merely spawned and waiting to be polled.
        let pin = hash(&server.hub.identity.server_cert);
        let readiness = dial(&server.address, client_config(pin, None)?).await?;
        drop(readiness);
        // A separate CLI process creates invitations through its own Hub handle. The serving
        // handle must reload the new invitation without restarting its listener.
        let manager = Hub::open(server.dir.path())?;
        let (_, invitation) = manager.invite(false)?;
        let credentials = remote_credentials(&server.address, &invitation, "alpha").await?;
        let _stream = sync_stream(&server.address, credentials).await?;
        assert!(
            !server.task.is_finished(),
            "the TLS hub stopped while enrolling"
        );
        Ok(())
    }

    #[tokio::test]
    async fn enrollment_and_mtls_relay_survive_invitation_revocation() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let (id, text) = server.hub.invite(false)?;
        let credentials = remote_credentials(&server.address, &text, "alpha").await?;
        let second = remote_credentials(&server.address, &text, "beta").await?;
        assert_ne!(hash(&credentials.certificate), hash(&second.certificate));
        assert_eq!(server.hub.clients()?.len(), 2);
        server.hub.revoke_invite(&id)?;
        assert!(
            remote_credentials(&server.address, &text, "alpha")
                .await
                .is_err()
        );
        let mut inbox = server.network.subscribe("tls.echo").await?;
        let peer = StreamTransport::connect(Arc::new(TestConnector {
            address: server.address.clone(),
            credentials,
        }))
        .await?;
        let request = peer.request(
            "tls.echo",
            Bytes::from_static(b"authenticated"),
            Duration::from_secs(2),
        );
        let answer = async {
            let message = inbox
                .next()
                .await
                .context("missing authenticated request")?;
            server
                .network
                .publish(
                    message.reply.as_deref().context("missing reply subject")?,
                    message.payload,
                )
                .await?;
            Ok::<_, anyhow::Error>(())
        };
        let (response, answered) = tokio::join!(request, answer);
        answered?;
        assert_eq!(response?, Bytes::from_static(b"authenticated"));
        let second = sync_stream(&server.address, second).await?;
        assert!(socket2::SockRef::from(second.get_ref().0).keepalive()?);
        Ok(())
    }

    #[tokio::test]
    async fn anonymous_enrollments_do_not_take_authenticated_capacity() -> anyhow::Result<()> {
        let server = Server::start_with_limits(SessionLimits {
            handshakes: 2,
            unauthenticated: 1,
            authenticated: 2,
            authentication_deadline: DEADLINE,
        })
        .await?;
        let (_, text) = server.hub.invite(false)?;
        let alpha = remote_credentials(&server.address, &text, "alpha").await?;
        let beta = remote_credentials(&server.address, &text, "beta").await?;
        let mut inbox = server.network.subscribe("tls.capacity").await?;
        let peer = StreamTransport::connect(Arc::new(TestConnector {
            address: server.address.clone(),
            credentials: alpha,
        }))
        .await?;

        let pin = hash(&server.hub.identity.server_cert);
        let mut stalled = dial(&server.address, client_config(pin.clone(), None)?).await?;
        stalled.write_all(ENROLL).await?;
        stalled.write_u32(1).await?;
        stalled.flush().await?;
        tokio::task::yield_now().await;

        let mut refused = dial(&server.address, client_config(pin, None)?).await?;
        refused.write_all(ENROLL).await?;
        refused.write_u32(1).await?;
        refused.flush().await?;
        let mut byte = [0; 1];
        let read = timeout(Duration::from_secs(2), refused.read(&mut byte)).await?;
        assert!(
            read.is_err() || read? == 0,
            "second anonymous peer stayed open"
        );

        let _beta_stream = sync_stream(&server.address, beta).await?;
        let request = peer.request(
            "tls.capacity",
            Bytes::from_static(b"authenticated"),
            Duration::from_secs(2),
        );
        let answer = async {
            let message = inbox
                .next()
                .await
                .context("missing authenticated request")?;
            server
                .network
                .publish(
                    message.reply.as_deref().context("missing reply subject")?,
                    message.payload,
                )
                .await?;
            Ok::<_, anyhow::Error>(())
        };
        let (response, answered) = tokio::join!(request, answer);
        answered?;
        assert_eq!(response?, Bytes::from_static(b"authenticated"));
        Ok(())
    }

    #[tokio::test]
    async fn authentication_uses_one_overall_deadline() -> anyhow::Result<()> {
        let server = Server::start_with_limits(SessionLimits {
            handshakes: 1,
            unauthenticated: 1,
            authenticated: 1,
            authentication_deadline: DEADLINE,
        })
        .await?;
        let (_, text) = server.hub.invite(false)?;
        let credentials = remote_credentials(&server.address, &text, "alpha").await?;
        let pin = hash(&server.hub.identity.server_cert);
        let mut stalled = dial(&server.address, client_config(pin, None)?).await?;
        // The handshake proves the server has started the deadline. Advance its clock
        // before selecting enrollment, leaving ample wall time for socket I/O.
        tokio::time::pause();
        tokio::time::advance(DEADLINE - Duration::from_secs(1)).await;
        tokio::time::resume();
        stalled.write_all(ENROLL).await?;
        stalled.write_u32(1).await?;
        stalled.flush().await?;
        let mut byte = [0; 1];
        let read = timeout(Duration::from_secs(4), stalled.read(&mut byte)).await;
        assert!(
            matches!(read, Ok(Ok(0) | Err(_))),
            "authentication deadline restarted"
        );
        let _stream = sync_stream(&server.address, credentials).await?;
        Ok(())
    }

    #[tokio::test]
    async fn enrollment_and_sync_require_hybrid_key_exchange() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let pin = hash(&server.hub.identity.server_cert);
        let (_, invitation) = server.hub.invite(true)?;
        let credentials = remote_credentials(&server.address, &invitation, "alpha").await?;
        for auth in [None, Some(credentials)] {
            let client = client_config(pin.clone(), auth)?;
            let stream = dial(&server.address, client).await?;
            assert_eq!(
                stream
                    .get_ref()
                    .1
                    .negotiated_key_exchange_group()
                    .map(|group| group.name()),
                Some(rustls::NamedGroup::X25519MLKEM768)
            );
        }

        // Offer just classical X25519, with the right pin. The hub must refuse before
        // reading any enrollment data. Check the reverse pairing as well.
        let mut classical = rustls::crypto::aws_lc_rs::default_provider();
        classical.kx_groups = vec![rustls::crypto::aws_lc_rs::kx_group::X25519];
        let classical = Arc::new(classical);
        let verifier = PinnedVerifier {
            pin: pin.clone(),
            source: PinSource::Invitation,
            algorithms: classical.signature_verification_algorithms,
        };
        let client = rustls::ClientConfig::builder_with_provider(classical.clone())
            .with_protocol_versions(&[&rustls::version::TLS13])?
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(verifier))
            .with_no_client_auth();
        assert!(dial(&server.address, client).await.is_err());

        let identity = &server.hub.identity;
        let config = rustls::ServerConfig::builder_with_provider(classical)
            .with_protocol_versions(&[&rustls::version::TLS13])?
            .with_no_client_auth()
            .with_single_cert(
                vec![CertificateDer::from(identity.server_cert.clone())],
                PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(identity.server_key.clone())),
            )?;
        let listener = TcpListener::bind("127.0.0.1:0").await?;
        let address = format!("musubi://{}", listener.local_addr()?);
        let accept = async {
            let (socket, _) = listener.accept().await?;
            TlsAcceptor::from(Arc::new(config)).accept(socket).await
        };
        let (accepted, connected) = tokio::join!(accept, dial(&address, client_config(pin, None)?));
        assert!(accepted.is_err() && connected.is_err());
        Ok(())
    }

    #[tokio::test]
    async fn anonymous_sync_and_unlisted_certificates_are_refused() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let pin = hash(&server.hub.identity.server_cert);
        let mut anonymous = dial(&server.address, client_config(pin.clone(), None)?).await?;
        anonymous.write_all(SYNC).await?;
        let mut first = [0; 1];
        let read = timeout(Duration::from_secs(2), anonymous.read(&mut first)).await?;
        assert!(
            read.is_err() || read? == 0,
            "anonymous peer received sync bytes"
        );
        let key = KeyPair::generate()?;
        let csr = CertificateParams::new(Vec::<String>::new())?.serialize_request(&key)?;
        let credentials = Credentials {
            pin,
            certificate: server.hub.identity.issue(csr.der())?.0,
            private_key: key.serialize_der(),
        };
        assert!(sync_stream(&server.address, credentials).await.is_err());
        assert!(server.hub.clients()?.is_empty());
        Ok(())
    }

    #[tokio::test]
    async fn pinned_identity_is_checked_before_secret_disclosure() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let (_, text) = server.hub.invite(false)?;
        let mut key = decode_key(&text)?;
        key.pin = random()?;
        let wrong_pin = encode_key(&key)?;
        let Err(error) = remote_credentials(&server.address, &wrong_pin, "alpha").await else {
            anyhow::bail!("wrong TLS pin was accepted");
        };
        let message = format!("{error:#}");
        assert!(
            message.contains("TLS hub identity does not match the invitation"),
            "{message}"
        );
        assert!(server.hub.clients()?.is_empty());
        assert_eq!(server.hub.invitations()?.len(), 1);
        Ok(())
    }

    #[test]
    fn a_closed_sync_stream_does_not_claim_the_client_was_revoked() {
        let error = sync_start_error(
            io::Error::from(io::ErrorKind::UnexpectedEof),
            "musubi://hub:49655",
        );
        let message = crate::ui::message_with_hints(&error);
        assert!(
            message.contains("TLS hub closed the connection before sync started"),
            "{message}"
        );
        assert!(!message.contains("enroll"), "{message}");
        assert!(!message.contains("authorized"), "{message}");
    }

    #[test]
    fn an_authorization_alert_at_sync_start_recommends_reenrollment() {
        let error = io::Error::new(
            io::ErrorKind::InvalidData,
            rustls::Error::AlertReceived(rustls::AlertDescription::AccessDenied),
        );
        let error = sync_start_error(error, "musubi://hub:49655");
        let message = crate::ui::message_with_hints(&error);
        assert!(
            message.contains("TLS client is not authorized by the hub"),
            "{message}"
        );
        assert!(
            message.contains(
                "Hint: Run `musubi enroll --hub musubi://hub:49655` with a fresh invitation to re-enroll"
            ),
            "{message}"
        );
    }

    #[tokio::test]
    async fn an_unreachable_tls_endpoint_names_the_address_without_reenrollment()
    -> anyhow::Result<()> {
        let reservation = TcpListener::bind("127.0.0.1:0").await?;
        let address = format!("musubi://{}", reservation.local_addr()?);
        drop(reservation);
        let Err(error) = dial(&address, client_config(random()?, None)?).await else {
            anyhow::bail!("missing TLS endpoint accepted a connection");
        };
        let message = crate::ui::message_with_hints(&error);
        assert!(
            message.contains(&format!("cannot reach TLS hub at {address}")),
            "{message}"
        );
        assert!(message.contains("check the address"), "{message}");
        assert!(!message.contains("enroll"), "{message}");
        Ok(())
    }

    #[tokio::test]
    async fn a_reachable_non_tls_endpoint_does_not_recommend_reenrollment() -> anyhow::Result<()> {
        let listener = TcpListener::bind("127.0.0.1:0").await?;
        let address = format!("musubi://{}", listener.local_addr()?);
        let closing = tokio::spawn(async move {
            let (socket, _) = listener.accept().await.unwrap();
            drop(socket);
        });
        let Err(error) = dial(&address, client_config(random()?, None)?).await else {
            anyhow::bail!("non-TLS endpoint completed a TLS handshake");
        };
        closing.await?;
        let message = crate::ui::message_with_hints(&error);
        assert!(
            message.contains("TLS hub authentication failed"),
            "{message}"
        );
        assert!(message.contains("check the hub address"), "{message}");
        assert!(!message.contains("enroll"), "{message}");
        Ok(())
    }

    #[derive(Debug)]
    struct ForgedResolver(Arc<rustls::sign::CertifiedKey>);

    impl rustls::server::ResolvesServerCert for ForgedResolver {
        fn resolve(
            &self,
            _hello: rustls::server::ClientHello<'_>,
        ) -> Option<Arc<rustls::sign::CertifiedKey>> {
            Some(self.0.clone())
        }
    }

    #[tokio::test]
    async fn pinned_certificate_still_requires_a_valid_handshake_signature() -> anyhow::Result<()> {
        let identity = Identity::generate()?;
        let attacker = KeyPair::generate()?;
        let signing_key = rustls::crypto::aws_lc_rs::sign::any_supported_type(
            &PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(attacker.serialize_der())),
        )?;
        let resolver = ForgedResolver(Arc::new(rustls::sign::CertifiedKey::new(
            vec![CertificateDer::from(identity.server_cert.clone())],
            signing_key,
        )));
        let config = rustls::ServerConfig::builder_with_provider(provider())
            .with_protocol_versions(&[&rustls::version::TLS13])?
            .with_no_client_auth()
            .with_cert_resolver(Arc::new(resolver));
        let listener = TcpListener::bind("127.0.0.1:0").await?;
        let address = format!("musubi://{}", listener.local_addr()?);
        let secret = random()?;
        let invitation = InvitationKey {
            version: 1,
            id: invitation_id(&secret)?,
            secret,
            pin: hash(&identity.server_cert),
        };
        let text = encode_key(&invitation)?;
        let attacker_task = async {
            let (socket, _) = listener.accept().await?;
            let result = TlsAcceptor::from(Arc::new(config)).accept(socket).await;
            ensure!(result.is_err(), "forged signature admitted plaintext");
            Ok::<_, anyhow::Error>(())
        };
        let client = remote_credentials(&address, &text, "alpha");
        let (attacker_result, client_result) = timeout(Duration::from_secs(2), async {
            tokio::join!(attacker_task, client)
        })
        .await?;
        attacker_result?;
        assert!(client_result.is_err());
        Ok(())
    }

    #[tokio::test]
    async fn single_use_invitation_admits_exactly_one_concurrent_enrollment() -> anyhow::Result<()>
    {
        let server = Server::start().await?;
        let (_, text) = server.hub.invite(true)?;
        let (a, b) = tokio::join!(
            remote_credentials(&server.address, &text, "alpha"),
            remote_credentials(&server.address, &text, "beta"),
        );
        assert_eq!(usize::from(a.is_ok()) + usize::from(b.is_ok()), 1);
        let ((Ok(first), Err(_)) | (Err(_), Ok(first))) = (a, b) else {
            return Err(anyhow::anyhow!(
                "single-use enrollment did not have exactly one winner"
            ));
        };
        assert_eq!(server.hub.clients()?.len(), 1);
        assert!(server.hub.invitations()?.is_empty());
        assert!(
            remote_credentials(&server.address, &text, "rejected")
                .await
                .is_err()
        );
        let _first_stream = sync_stream(&server.address, first).await?;
        Ok(())
    }

    #[test]
    fn independent_hub_handles_serialize_single_use_enrollment() -> anyhow::Result<()> {
        let dir = musubi_testutil::tempdir();
        let a = Hub::open(dir.path())?;
        let b = Hub::open(dir.path())?;
        let (_, text) = a.invite(true)?;
        let invitation = decode_key(&text)?;
        let request = || -> anyhow::Result<Enrollment> {
            let key = KeyPair::generate()?;
            let csr = CertificateParams::new(Vec::<String>::new())?.serialize_request(&key)?;
            Ok(Enrollment {
                version: 1,
                id: invitation.id.clone(),
                secret: invitation.secret.clone(),
                csr: csr.der().to_vec(),
            })
        };
        let (ra, rb) = (request()?, request()?);
        let barrier = std::sync::Barrier::new(2);
        let count = std::thread::scope(|scope| -> anyhow::Result<usize> {
            let ta = scope.spawn(|| {
                barrier.wait();
                a.enroll(ra).is_ok()
            });
            let tb = scope.spawn(|| {
                barrier.wait();
                b.enroll(rb).is_ok()
            });
            let aa = ta
                .join()
                .map_err(|_| anyhow::anyhow!("first enrollment panicked"))?;
            let bb = tb
                .join()
                .map_err(|_| anyhow::anyhow!("second enrollment panicked"))?;
            Ok(usize::from(aa) + usize::from(bb))
        })?;
        assert_eq!(count, 1);
        assert_eq!(a.clients()?.len(), 1);
        assert_eq!(b.clients()?.len(), 1);
        assert!(a.enroll(enrollment_request(&text)?).is_err());
        assert!(b.enroll(enrollment_request(&text)?).is_err());
        assert!(a.invitations()?.is_empty());
        assert!(b.invitations()?.is_empty());
        Ok(())
    }

    #[test]
    fn single_use_invitation_state_omits_new_secrets_and_reads_old_ones() -> anyhow::Result<()> {
        let dir = musubi_testutil::tempdir();
        let hub = Hub::open(dir.path())?;
        let (reusable_id, reusable) = hub.invite(false)?;
        let (single_id, single) = hub.invite(true)?;
        let reusable_secret = decode_key(&reusable)?.secret;
        let single_secret = decode_key(&single)?.secret;
        let path = hub.dir.join("authorization.json");
        let authorization = fs::read_to_string(&path)?;
        assert!(!authorization.contains(&reusable_secret));
        assert!(!authorization.contains(&single_secret));

        // Compatibility until 2027-03-23: accept state written while single-use invitations
        // retained their raw secret, and remove it on the first valid read.
        let mut old: serde_json::Value = serde_json::from_str(&authorization)?;
        old["invitations"][single_id.as_str()]["secret"] = single_secret.into();
        write_private(&path, &serde_json::to_vec(&old)?)?;
        let old_hub = Hub::open(dir.path())?;
        assert!(!fs::read_to_string(&path)?.contains("\"secret\""));
        let _certificate = old_hub.enroll(enrollment_request(&single)?)?;
        assert_eq!(old_hub.invitations()?, vec![(reusable_id, false)]);
        assert!(!fs::read_to_string(&path)?.contains("\"secret\""));
        Ok(())
    }

    #[test]
    fn invalid_invitation_state_is_rejected_without_rewriting_it() -> anyhow::Result<()> {
        let dir = musubi_testutil::tempdir();
        let hub = Hub::open(dir.path())?;
        let (id, key) = hub.invite(true)?;
        let secret = decode_key(&key)?.secret;
        let path = hub.dir.join("authorization.json");
        let valid = fs::read(&path)?;
        let original: serde_json::Value = serde_json::from_slice(&valid)?;
        for case in [
            "invalid-secret",
            "mismatched-secret",
            "invalid-client",
            "invalid-hash",
            "invalid-id",
            "unknown",
            "reusable-secret",
        ] {
            let mut state = original.clone();
            match case {
                "invalid-secret" => state["invitations"][id.as_str()]["secret"] = "invalid".into(),
                "mismatched-secret" => {
                    state["invitations"][id.as_str()]["secret"] = random()?.into();
                }
                "invalid-client" => state["clients"]["invalid"] = "alpha".into(),
                "invalid-hash" => {
                    state["invitations"][id.as_str()]["secret_hash"] = "invalid".into();
                }
                "invalid-id" => {
                    let entry = state["invitations"]
                        .as_object_mut()
                        .unwrap()
                        .remove(&id)
                        .unwrap();
                    state["invitations"]["not a token!"] = entry;
                }
                "unknown" => state["invitations"][id.as_str()]["unsupported"] = true.into(),
                "reusable-secret" => {
                    let invite = &mut state["invitations"][id.as_str()];
                    invite["single_use"] = false.into();
                    invite["secret"] = secret.clone().into();
                }
                _ => unreachable!(),
            }
            let bytes = serde_json::to_vec(&state)?;
            write_private(&path, &bytes)?;
            let mtime = fs::metadata(&path)?.modified()?;
            assert!(Hub::open(dir.path()).is_err(), "{case}");
            assert!(hub.enroll(enrollment_request(&key)?).is_err(), "{case}");
            assert_eq!(fs::read(&path)?, bytes, "{case}");
            assert_eq!(fs::metadata(&path)?.modified()?, mtime, "{case}");
        }
        write_private(&path, &valid)?;
        assert_eq!(Hub::open(dir.path())?.invitations()?, vec![(id, true)]);
        Ok(())
    }

    #[tokio::test(flavor = "current_thread")]
    async fn authorization_reload_does_not_block_the_async_runtime() -> anyhow::Result<()> {
        let dir = musubi_testutil::tempdir();
        let hub = Arc::new(Hub::open(dir.path())?);
        let lock_path = hub.dir.join("state.lock");
        let lock = crate::lock::lock(&lock_path)?;
        let reloading = tokio::spawn({
            let hub = hub.clone();
            async move { hub.reload_authorization().await }
        });
        tokio::task::yield_now().await;
        assert!(!reloading.is_finished());
        drop(lock);
        reloading.await??;
        Ok(())
    }

    #[test]
    fn authorization_refresh_does_not_trust_an_unchanged_timestamp() -> anyhow::Result<()> {
        let dir = musubi_testutil::tempdir();
        let hub = Hub::open(dir.path())?;
        let (_, text) = hub.invite(false)?;
        let invitation = decode_key(&text)?;
        let key = KeyPair::generate()?;
        let csr = CertificateParams::new(Vec::<String>::new())?.serialize_request(&key)?;
        let certificate = hub.enroll(Enrollment {
            version: 1,
            id: invitation.id,
            secret: invitation.secret,
            csr: csr.der().to_vec(),
        })?;
        let id = hash(&certificate);
        let path = hub.dir.join("authorization.json");
        let previous_mtime = fs::metadata(&path)?.modified()?;
        let manager = Hub::open(dir.path())?;
        manager.revoke_client(&id)?;
        fs::OpenOptions::new()
            .write(true)
            .open(&path)?
            .set_times(fs::FileTimes::new().set_modified(previous_mtime))?;
        assert_eq!(fs::metadata(&path)?.modified()?, previous_mtime);
        assert!(
            hub.authorized(&id),
            "the independent handle must still have its old cache"
        );
        // The notification and periodic paths both use this unconditional reload.
        hub.refresh()?;
        assert!(!hub.authorized(&id));
        assert!(hub.clients()?.is_empty());
        Ok(())
    }

    #[test]
    fn hostile_csr_labels_are_bounded_and_safely_persisted() -> anyhow::Result<()> {
        let dir = musubi_testutil::tempdir();
        let hub = Hub::open(dir.path())?;
        let (id, text) = hub.invite(true)?;
        let invitation = decode_key(&text)?;
        let request = |label: &str| -> anyhow::Result<Enrollment> {
            let key = KeyPair::generate()?;
            let mut params = CertificateParams::new(Vec::<String>::new())?;
            params.distinguished_name = rcgen::DistinguishedName::new();
            params
                .distinguished_name
                .push(rcgen::DnType::CommonName, label);
            let csr = params.serialize_request(&key)?;
            Ok(Enrollment {
                version: 1,
                id: id.clone(),
                secret: invitation.secret.clone(),
                csr: csr.der().to_vec(),
            })
        };
        assert!(hub.enroll(request("")?).is_err());
        assert!(hub.enroll(request(&"x".repeat(256))?).is_err());
        assert_eq!(hub.invitations()?, vec![(id.clone(), true)]);
        let certificate = hub.enroll(request(" beta\x1b[2J\r\n\u{202e} ")?)?;
        let clients = Hub::open(dir.path())?.clients()?;
        assert_eq!(
            clients,
            vec![(hash(&certificate), "beta?[2J???".to_owned())]
        );
        assert!(hub.invitations()?.is_empty());
        assert!(hub.enroll(enrollment_request(&text)?).is_err());
        Ok(())
    }

    #[tokio::test]
    async fn labels_select_only_the_revoked_certificate() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let (_, text) = server.hub.invite(false)?;
        let alpha = remote_credentials(&server.address, &text, "alpha").await?;
        let alpha_id = hash(&alpha.certificate);
        let beta = remote_credentials(&server.address, &text, "beta").await?;
        let manager = Hub::open(server.dir.path())?;
        let clients = manager.clients()?;
        assert_eq!(clients.len(), 2);
        let (id, _) = clients
            .iter()
            .find(|(_, label)| label == "beta")
            .context("beta's descriptive label was not persisted")?;
        assert_eq!(id, &hash(&beta.certificate));
        let _beta_stream = sync_stream(&server.address, beta.clone()).await?;
        manager.revoke_client(id)?;
        assert!(sync_stream(&server.address, beta).await.is_err());
        let _alpha_stream = sync_stream(&server.address, alpha).await?;
        assert_eq!(manager.clients()?, vec![(alpha_id, "alpha".to_owned())]);
        Ok(())
    }

    #[tokio::test]
    async fn duplicate_labels_do_not_merge_client_authorizations() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let (_, text) = server.hub.invite(false)?;
        let a = remote_credentials(&server.address, &text, "same-hostname").await?;
        let b = remote_credentials(&server.address, &text, "same-hostname").await?;
        assert_ne!(hash(&a.certificate), hash(&b.certificate));
        let clients = server.hub.clients()?;
        assert_eq!(clients.len(), 2);
        assert!(clients.iter().all(|(_, label)| label == "same-hostname"));
        server.hub.revoke_client(&hash(&a.certificate))?;
        assert!(sync_stream(&server.address, a).await.is_err());
        let _surviving_stream = sync_stream(&server.address, b).await?;
        Ok(())
    }

    #[tokio::test]
    async fn revocation_during_admission_wakes_the_new_stream() -> anyhow::Result<()> {
        use futures::FutureExt as _;
        let dir = musubi_testutil::tempdir();
        let admin = Hub::open(dir.path())?;
        let (_, text) = admin.invite(true)?;
        let id = hash(&admin.enroll(enrollment_request(&text)?)?);
        let listener = Hub::open(dir.path())?;
        let mut receiver = listener.watch_if(|| {
            let authorized = listener.authorized(&id);
            // Another worker publishes just after this worker reads the cache. Later
            // reloads see an unchanged file, so this is the only wake the stream gets.
            admin.revoke_client(&id).unwrap();
            listener.refresh().unwrap();
            authorized
        })?;
        assert!(receiver.has_changed()?);
        listener.refresh()?;
        let check = listener.recheck_client(&id, &mut receiver).now_or_never();
        assert!(matches!(check, Some(Err(_))));
        Ok(())
    }

    #[tokio::test]
    async fn revocation_closes_existing_stream_and_refuses_reconnect() -> anyhow::Result<()> {
        let server = Server::start().await?;
        let (_, text) = server.hub.invite(false)?;
        let credentials = remote_credentials(&server.address, &text, "alpha").await?;
        let mut inbox = server.network.subscribe("tls.pending").await?;
        let peer = StreamTransport::connect(Arc::new(TestConnector {
            address: server.address.clone(),
            credentials: credentials.clone(),
        }))
        .await?;
        // Revoke after dispatch, with the relay still waiting for the hub's reply.
        let mut call = peer.request("tls.pending", Bytes::from_static(b"work"), DEADLINE);
        let message = tokio::select! {
            result = &mut call => anyhow::bail!("request ended before revocation: {result:?}"),
            message = inbox.next() => message.context("missing request")?,
        };
        let reply = message.reply.context("missing reply subject")?;
        let gone = server.network.unsubscribed(&reply);
        tokio::pin!(gone);
        assert!(futures::poll!(&mut gone).is_pending());

        // A separate CLI process has its own Hub handle, not the serving instance's watcher.
        let manager = Hub::open(server.dir.path())?;
        manager.revoke_client(&hash(&credentials.certificate))?;
        let (result, ()) = timeout(Duration::from_secs(3), async { tokio::join!(call, gone) })
            .await
            .context("revoked stream or its reply subscription stayed open")?;
        assert!(matches!(
            result,
            Err(musubi_transport::TransportError::Disconnected)
        ));
        // The hub can still process the request it received before disconnection.
        assert_eq!(message.payload, Bytes::from_static(b"work"));
        server.network.publish(&reply, message.payload).await?;
        drop(peer);

        let config = client_config(credentials.pin.clone(), Some(credentials))?;
        let error = match dial(&server.address, config).await {
            Err(error) => error,
            Ok(mut stream) => {
                stream.write_all(SYNC).await?;
                let mut first = [0; 1];
                let Err(error) = stream.read_exact(&mut first).await else {
                    anyhow::bail!("revoked client reconnected");
                };
                sync_start_error(error, &server.address)
            }
        };
        let message = crate::ui::message_with_hints(&error);
        assert!(
            message.contains("TLS client is not authorized by the hub"),
            "{message}"
        );
        assert!(
            message.contains(&format!(
                "Hint: Run `musubi enroll --hub {}` with a fresh invitation to re-enroll",
                server.address
            )),
            "{message}"
        );
        assert_eq!(server.hub.invitations()?.len(), 1);
        let renewed = remote_credentials(&server.address, &text, "alpha").await?;
        let _stream = sync_stream(&server.address, renewed).await?;
        Ok(())
    }
}
