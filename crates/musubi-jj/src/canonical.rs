//! The canonical op store: replicated operations, written by this jj-lib.
//!
//! Canonical ids are ordinary jj operation and view ids, and the operations and views are
//! encoded as jj's simple op store encodes them, but they are kept in one log (see
//! `canonical/log.rs`): operations as encoded, and views as deltas. Operations and views
//! received from peers are verified by decoding and re-hashing before they enter the
//! store; this works because every canonical one was written by the same pinned jj-lib, so
//! decoding and re-hashing round-trips exactly.
//!
//! Opening, reading, and walking the store live here. `transfer` exchanges histories in
//! bundles; `validate` normalizes their bytes and checks their meaning against jj's decoding.

mod codec;
mod log;
pub(crate) mod namespace;
pub(crate) mod origin;
mod presence;
mod transfer;
mod validate;

use std::io;
use std::path::Path;
use std::path::PathBuf;
use std::sync::Arc;
#[cfg(test)]
use std::sync::Mutex;

use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::HashSet;

use async_trait::async_trait;
use jj_lib::backend::CommitId;
use jj_lib::content_hash::blake2b_hash;
use jj_lib::object_id::HexPrefix;
use jj_lib::object_id::ObjectId as _;
use jj_lib::object_id::PrefixResolution;
use jj_lib::op_store::OpStore;
use jj_lib::op_store::OpStoreError;
use jj_lib::op_store::OpStoreResult;
use jj_lib::op_store::Operation;
use jj_lib::op_store::OperationId;
use jj_lib::op_store::View;
use jj_lib::op_store::ViewId;
use pollster::FutureExt as _;
use thiserror::Error;

use self::codec::ViewCodec;
use self::log::Log;
pub use self::presence::PresenceMemo;
pub use self::presence::Work;
pub use self::presence::merge as merge_presence;
pub use self::transfer::Imported;
use self::validate::Admitted;
use self::validate::admit;
use self::validate::each_field;
use self::validate::encoded_op_commits;
use self::validate::encoded_view_commits;
use self::validate::encoded_view_id;
use self::validate::names_decoded_commits;
use self::validate::normal_view;
use self::validate::op_commit_ids;
use self::validate::view_commit_ids;
use crate::objects::ObjectError;
use crate::op_id::CanonicalOp;

#[derive(Debug, Error)]
pub enum CanonicalError {
    #[error(transparent)]
    Bundle(#[from] ObjectError),
    #[error(transparent)]
    OpStore(#[from] OpStoreError),
    #[error("I/O error on {path}")]
    Io { path: PathBuf, source: io::Error },
    #[error("received {kind} {expected} hashes to {actual}")]
    HashMismatch {
        kind: &'static str,
        expected: String,
        actual: String,
    },
    #[error("received view {view} as a delta against view {base}, which is not stored")]
    MissingDeltaBase { view: String, base: String },
    #[error("view {0} is malformed")]
    MalformedView(String),
    #[error("operation {0} is malformed")]
    MalformedOperation(String),
}

impl CanonicalError {
    /// Whether this error, reading a stored operation or view, says that it couldn't be
    /// read, as when the process is out of file descriptors, rather than that what was read
    /// is wrong: an I/O error other than the file being missing or short.
    pub fn unreadable(&self) -> bool {
        let mut source: Option<&(dyn std::error::Error + 'static)> = Some(self);
        while let Some(err) = source {
            if let Some(err) = err.downcast_ref::<io::Error>() {
                return !matches!(
                    err.kind(),
                    io::ErrorKind::NotFound
                        | io::ErrorKind::UnexpectedEof
                        | io::ErrorKind::InvalidData
                );
            }
            source = err.source();
        }
        false
    }
}

fn io_err(path: &Path) -> impl FnOnce(io::Error) -> CanonicalError + '_ {
    move |source| CanonicalError::Io {
        path: path.to_owned(),
        source,
    }
}

pub struct CanonicalStore {
    shared: Arc<Shared>,
    /// In tests, what another process does during a walk or import.
    #[cfg(test)]
    meanwhile: Mutex<Option<Box<dyn FnOnce() + Send>>>,
}

/// Commit requirements of operations already decoded during a closure check. Defer
/// reading their views until the walk finds the boundary with accepted history.
#[derive(Default)]
pub struct Requirements {
    views: HashSet<ViewId>,
    named: HashSet<Vec<u8>>,
}

impl Requirements {
    fn insert(&mut self, id: &[u8]) {
        if !self.named.contains(id) {
            self.named.insert(id.to_vec());
        }
    }

    fn finish(mut self, store: &CanonicalStore) -> BTreeSet<CommitId> {
        self.named.remove(store.shared.root_commit_id.as_bytes());
        self.named.into_iter().map(CommitId::new).collect()
    }
}

/// The store as jj's [`OpStore`], for jj's walks over operations.
#[derive(Debug)]
struct Shared {
    path: PathBuf,
    root_commit_id: CommitId,
    root_operation_id: CanonicalOp,
    root_view_id: ViewId,
    log: Log,
    views: ViewCodec,
}

impl Shared {
    fn log_err(&self) -> impl FnOnce(io::Error) -> CanonicalError + '_ {
        io_err(&self.path)
    }

    fn not_found(kind: &str, hex: String) -> OpStoreError {
        OpStoreError::ObjectNotFound {
            object_type: kind.to_owned(),
            hash: hex,
            source: None,
        }
    }

    fn read_error(
        kind: &str,
        hex: String,
        source: impl Into<Box<dyn std::error::Error + Send + Sync>>,
    ) -> OpStoreError {
        OpStoreError::ReadObject {
            object_type: kind.to_owned(),
            hash: hex,
            source: source.into(),
        }
    }

    fn operation_bytes(&self, id: &OperationId) -> Result<Vec<u8>, CanonicalError> {
        self.log
            .operation(id)
            .map_err(self.log_err())?
            .ok_or_else(|| Self::not_found("operation", id.hex()).into())
    }

    fn view_bytes(&self, id: &ViewId) -> Result<Arc<Vec<u8>>, CanonicalError> {
        self.log
            .view(id)
            .map_err(self.log_err())?
            .ok_or_else(|| Self::not_found("view", id.hex()).into())
    }

    fn read_operation(&self, id: &OperationId) -> Result<Operation, CanonicalError> {
        if *id == self.root_operation_id.0 {
            return Ok(Operation::make_root(self.root_view_id.clone()));
        }
        let bytes = self.operation_bytes(id)?;
        let op = codec::decode_operation(&bytes, &self.root_operation_id.0)
            .map_err(|err| Self::read_error("operation", id.hex(), err))?;
        // A stored operation was checked as it arrived; this checks the decoding, which is
        // musubi's rather than jj's.
        let actual = OperationId::new(blake2b_hash(&op).to_vec());
        if actual != *id {
            return Err(CanonicalError::HashMismatch {
                kind: "operation",
                expected: id.hex(),
                actual: actual.hex(),
            });
        }
        Ok(op)
    }

    /// An operation's parents, as jj decodes them, read from its encoding: a walk over the
    /// history needs only those, and decoding and hashing the whole operation at every step
    /// would take most of its time. Every stored operation was checked as it arrived.
    fn parents(&self, id: &OperationId) -> Result<Vec<OperationId>, CanonicalError> {
        if *id == self.root_operation_id.0 {
            return Ok(vec![]);
        }
        let bytes = self.operation_bytes(id)?;
        encoded_parents(&bytes).ok_or_else(|| CanonicalError::MalformedOperation(id.hex()))
    }

    fn read_view(&self, id: &ViewId) -> Result<View, CanonicalError> {
        if *id == self.root_view_id {
            return Ok(View::make_root(self.root_commit_id.clone()));
        }
        Ok(self.views.decode(id, &self.view_bytes(id)?)?)
    }

    fn write_operation(&self, op: &Operation) -> Result<OperationId, CanonicalError> {
        self.write_original(&origin::fresh(op))
    }

    /// Writes immutable content already prepared by fresh creation.
    fn write_original(&self, op: &Operation) -> Result<OperationId, CanonicalError> {
        let id = OperationId::new(blake2b_hash(op).to_vec());
        self.log
            .append_operation(&id, &codec::encode_operation(op))
            .map_err(self.log_err())?;
        Ok(id)
    }

    fn write_view(&self, view: &View) -> Result<ViewId, CanonicalError> {
        let (id, encoded) = self.views.encode(view)?;
        let normal =
            normal_view(&encoded).ok_or_else(|| CanonicalError::MalformedView(id.hex()))?;
        self.log.append_view(&id, &normal).map_err(self.log_err())?;
        Ok(id)
    }
}

/// An error from the store, as jj's [`OpStore`] reports one.
fn op_store_error(err: CanonicalError) -> OpStoreError {
    match err {
        CanonicalError::OpStore(err) => err,
        err => OpStoreError::Other(err.into()),
    }
}

#[async_trait]
impl OpStore for Shared {
    fn name(&self) -> &'static str {
        "musubi_canonical"
    }

    fn root_operation_id(&self) -> &OperationId {
        &self.root_operation_id.0
    }

    async fn read_view(&self, id: &ViewId) -> OpStoreResult<View> {
        Self::read_view(self, id).map_err(op_store_error)
    }

    async fn write_view(&self, contents: &View) -> OpStoreResult<ViewId> {
        Self::write_view(self, contents).map_err(op_store_error)
    }

    async fn read_operation(&self, id: &OperationId) -> OpStoreResult<Operation> {
        Self::read_operation(self, id).map_err(op_store_error)
    }

    async fn write_operation(&self, contents: &Operation) -> OpStoreResult<OperationId> {
        Self::write_operation(self, contents).map_err(op_store_error)
    }

    async fn resolve_operation_id_prefix(
        &self,
        prefix: &HexPrefix,
    ) -> OpStoreResult<PrefixResolution<OperationId>> {
        self.log
            .resolve_prefix(prefix, &self.root_operation_id.0)
            .map_err(|err| OpStoreError::Other(err.into()))
    }

    async fn gc(&self, _: &[OperationId], _: std::time::SystemTime) -> OpStoreResult<()> {
        Err(OpStoreError::Other(
            "the canonical store keeps every operation".into(),
        ))
    }
}

/// The parents of the operation whose encoding is `bytes`, as jj decodes them: the root
/// operation, whose id is all zeros, for one from before jj had a root operation. `None` if
/// the encoding is malformed.
fn encoded_parents(bytes: &[u8]) -> Option<Vec<OperationId>> {
    let mut parents = vec![];
    each_field(bytes, |number, payload| {
        if number == 2 {
            (payload.len() == log::ID_LEN).then_some(())?;
            parents.push(OperationId::from_bytes(payload));
        }
        Some(())
    })?;
    if parents.is_empty() {
        parents.push(OperationId::from_bytes(&[0; log::ID_LEN]));
    }
    Some(parents)
}

impl CanonicalStore {
    /// Opens the store at `path`, creating it if needed. `root_commit_id` is the backend's
    /// root commit, which the root view refers to.
    pub fn open(path: &Path, root_commit_id: CommitId) -> Result<Self, CanonicalError> {
        let log = Log::open(path).map_err(io_err(path))?;
        let views = ViewCodec::new(path, root_commit_id.clone()).map_err(io_err(path))?;
        let shared = Shared {
            path: path.join("log"),
            root_commit_id,
            root_operation_id: CanonicalOp(OperationId::from_bytes(&[0; log::ID_LEN])),
            root_view_id: ViewId::from_bytes(&[0; log::ID_LEN]),
            log,
            views,
        };
        Ok(Self {
            shared: Arc::new(shared),
            #[cfg(test)]
            meanwhile: Mutex::new(None),
        })
    }

    #[cfg(test)]
    fn interleave(&self) {
        if let Some(run) = self.meanwhile.lock().expect("test hook").take() {
            run();
        }
    }

    /// The closest common ancestors of two sets of stored operations, as jj computes them
    /// for merges.
    pub fn closest_common_ancestors(
        &self,
        left: &[CanonicalOp],
        right: &[CanonicalOp],
    ) -> Result<Vec<CanonicalOp>, CanonicalError> {
        let to_ops =
            |ids: &[CanonicalOp]| -> Result<Vec<jj_lib::operation::Operation>, CanonicalError> {
                ids.iter().map(|id| self.load_operation(id)).collect()
            };
        let ancestors =
            jj_lib::op_walk::closest_common_ancestors(to_ops(left)?, to_ops(right)?).block_on()?;
        Ok(ancestors
            .into_iter()
            .map(|op| CanonicalOp(op.id().clone()))
            .collect())
    }

    pub fn root_operation_id(&self) -> &CanonicalOp {
        &self.shared.root_operation_id
    }

    pub fn read_operation(&self, id: &CanonicalOp) -> Result<Operation, CanonicalError> {
        self.shared.read_operation(&id.0)
    }

    /// The immutable identity, recomputed from original parent material.
    pub fn original_id(&self, id: &CanonicalOp) -> Result<OperationId, CanonicalError> {
        Ok(self.read_operation_and_original(id)?.1)
    }

    /// Read once when a caller needs both the operation and its original identity.
    pub fn read_operation_and_original(
        &self,
        id: &CanonicalOp,
    ) -> Result<(Operation, OperationId), CanonicalError> {
        let op = self.read_operation(id)?;
        if id == self.root_operation_id() {
            return Ok((op, id.0.clone()));
        }
        let original = origin::identity(&op)?;
        Ok((op, original))
    }

    /// A stored operation as jj's walks over operations take it.
    pub fn load_operation(
        &self,
        id: &CanonicalOp,
    ) -> Result<jj_lib::operation::Operation, CanonicalError> {
        let store: Arc<dyn OpStore> = self.shared.clone();
        Ok(jj_lib::operation::Operation::new(
            store,
            id.0.clone(),
            self.read_operation(id)?,
        ))
    }

    pub fn read_view(&self, id: &ViewId) -> Result<View, CanonicalError> {
        self.shared.read_view(id)
    }

    /// The parents of a stored operation, without reading the rest of it.
    pub fn parents(&self, id: &CanonicalOp) -> Result<Vec<CanonicalOp>, CanonicalError> {
        Ok(self
            .shared
            .parents(&id.0)?
            .into_iter()
            .map(CanonicalOp)
            .collect())
    }

    /// The view of the operation `id`.
    pub fn read_operation_view(&self, id: &CanonicalOp) -> Result<View, CanonicalError> {
        self.read_view(&self.read_operation(id)?.view_id)
    }

    pub fn write_operation(&self, op: &Operation) -> Result<CanonicalOp, CanonicalError> {
        Ok(CanonicalOp(self.shared.write_operation(op)?))
    }

    pub fn write_view(&self, view: &View) -> Result<ViewId, CanonicalError> {
        self.shared.write_view(view)
    }

    /// The id [`Self::write_operation`] gives `op`, without storing it.
    pub fn operation_id(op: &Operation) -> CanonicalOp {
        CanonicalOp(OperationId::new(blake2b_hash(&origin::fresh(op)).to_vec()))
    }

    /// The id [`Self::write_view`] gives `view`, without storing it.
    pub fn view_id(&self, view: &View) -> Result<ViewId, CanonicalError> {
        Ok(self.shared.views.encode(view)?.0)
    }

    /// Resolves a hex prefix of a canonical operation id.
    pub fn resolve_prefix(&self, prefix: &str) -> Result<Option<CanonicalOp>, CanonicalError> {
        let Some(prefix) = HexPrefix::try_from_hex(prefix) else {
            return Ok(None);
        };
        let resolved = self
            .shared
            .log
            .resolve_prefix(&prefix, &self.root_operation_id().0)
            .map_err(self.shared.log_err())?;
        match resolved {
            PrefixResolution::SingleMatch(id) => Ok(Some(CanonicalOp(id))),
            _ => Ok(None),
        }
    }

    /// Whether any operation but the root is stored.
    pub fn has_operations(&self) -> Result<bool, CanonicalError> {
        Ok(!self.operation_ids()?.is_empty())
    }

    /// Every stored operation except the root, in no particular order.
    pub fn operation_ids(&self) -> Result<Vec<CanonicalOp>, CanonicalError> {
        let ids = self
            .shared
            .log
            .operation_ids()
            .map_err(self.shared.log_err())?;
        Ok(ids.into_iter().map(CanonicalOp).collect())
    }

    /// What isn't what its id says it is, as a power cut can leave it: a stored operation
    /// or view that doesn't read back as what it hashes to, or a view not in normal form,
    /// and anything after the last whole record, which a scan doesn't read. Fails, rather
    /// than count something torn, if it can't be read for some other reason, as when the
    /// process is out of file descriptors.
    pub fn torn(&self) -> Result<Vec<String>, CanonicalError> {
        let mut torn = vec![];
        for id in self.operation_ids()? {
            let read = self.read_operation(&id).map(|op| blake2b_hash(&op));
            judge(&mut torn, "operation", &id.0.hex(), id.0.as_bytes(), read)?;
        }
        let views = self.shared.log.view_ids().map_err(self.shared.log_err())?;
        for id in views {
            let read = self.read_view(&id).map(|view| blake2b_hash(&view));
            judge(&mut torn, "view", &id.hex(), id.as_bytes(), read)?;
            // Deltas sent on, and those stored as they came, are against the normal form.
            if let Ok(bytes) = self.shared.view_bytes(&id)
                && normal_view(&bytes).is_none_or(|normal| normal != *bytes)
            {
                torn.push(format!("view {} isn't in normal form", id.hex()));
            }
        }
        let unread = self.shared.log.unread().map_err(self.shared.log_err())?;
        if unread > 0 {
            torn.push(format!("{unread} bytes after the last whole record"));
        }
        Ok(torn)
    }

    pub fn has_operation(&self, id: &CanonicalOp) -> bool {
        id == self.root_operation_id() || self.shared.log.has_operation(&id.0).unwrap_or(false)
    }

    pub fn has_view(&self, id: &ViewId) -> bool {
        is_root_view(id) || self.shared.log.has_view(id).unwrap_or(false)
    }

    /// The encoded operation, as sent to peers. Not defined for the root operation, which
    /// every store has implicitly.
    pub fn operation_bytes(&self, id: &CanonicalOp) -> Result<Vec<u8>, CanonicalError> {
        self.shared.operation_bytes(&id.0)
    }

    /// The encoded view, in normal form (see `normal_view`). Not defined for the root
    /// view, which every store has implicitly.
    pub fn view_bytes(&self, id: &ViewId) -> Result<Vec<u8>, CanonicalError> {
        Ok(self.shared.view_bytes(id)?.to_vec())
    }

    /// Every commit the stored operations `ops` require but the backend's root commit, which
    /// no store contains: those their views refer to, and the predecessors they record.
    ///
    /// They are read from the operations' and views' encodings (see `encoded_view_commits`),
    /// not from jj's [`View`]s, whose maps take far longer to build and free than the ids
    /// take to find: a fetch reads the view of every operation it sends, and a view names
    /// every bookmark and tag. An id of the wrong length, which jj would take for a commit
    /// that cannot exist, makes the operation or view malformed.
    pub fn required_commits(
        &self,
        ops: &[CanonicalOp],
    ) -> Result<BTreeSet<CommitId>, CanonicalError> {
        self.resolve(self.requirements(ops)?)
    }

    /// Include the predecessors of a decoded operation, even if it shares its view
    /// with an earlier operation.
    pub fn require(
        &self,
        wanted: &mut Requirements,
        id: &CanonicalOp,
        op: &Operation,
    ) -> Result<(), CanonicalError> {
        for commit in op_commit_ids(op) {
            if commit.as_bytes().len() != self.shared.root_commit_id.as_bytes().len() {
                return Err(CanonicalError::MalformedOperation(id.0.hex()));
            }
            wanted.insert(commit.as_bytes());
        }
        if !is_root_view(&op.view_id) {
            wanted.views.insert(op.view_id.clone());
        }
        Ok(())
    }

    /// Read each shared view once. Leave unrelated accepted views for the
    /// connectivity check, which runs only if all wanted commits are present.
    pub fn closure_commits(
        &self,
        wanted: Requirements,
        boundary: &[CanonicalOp],
    ) -> Result<(BTreeSet<CommitId>, Requirements), CanonicalError> {
        let mut known = self.requirements(boundary)?;
        let wanted = self.resolve_views(wanted, &mut known)?;
        Ok((wanted, known))
    }

    /// Finish collecting the commits named by these operations and their views.
    pub fn resolve(&self, required: Requirements) -> Result<BTreeSet<CommitId>, CanonicalError> {
        self.resolve_views(required, &mut Requirements::default())
    }

    fn resolve_views(
        &self,
        mut required: Requirements,
        pending: &mut Requirements,
    ) -> Result<BTreeSet<CommitId>, CanonicalError> {
        let requested = std::mem::take(&mut required.views);
        let bases = self.shared.log.bases(&requested, &pending.views);
        let mut views: Vec<_> = requested.iter().chain(&bases).collect();
        self.shared.log.order_views(&mut views);
        for view in views {
            let wanted = requested.contains(view);
            let known = pending.views.remove(view);
            self.view_commits(view, |id| {
                if wanted {
                    required.insert(id);
                }
                if known {
                    pending.insert(id);
                }
            })?;
        }
        Ok(required.finish(self))
    }

    fn requirements(&self, ops: &[CanonicalOp]) -> Result<Requirements, CanonicalError> {
        let len = self.shared.root_commit_id.as_bytes().len();
        let mut required = Requirements::default();
        for id in ops {
            if id == self.root_operation_id() {
                continue;
            }
            let op = self.operation_bytes(id)?;
            let malformed = || CanonicalError::MalformedOperation(id.0.hex());
            let view = ViewId::new(encoded_view_id(&op).ok_or_else(malformed)?.to_vec());
            encoded_op_commits(&op, &mut |id| {
                (id.len() == len).then(|| required.insert(id))
            })
            .ok_or_else(malformed)?;
            if !is_root_view(&view) {
                required.views.insert(view);
            }
        }
        Ok(required)
    }

    fn view_commits(
        &self,
        id: &ViewId,
        mut found: impl FnMut(&[u8]),
    ) -> Result<(), CanonicalError> {
        let view = self.shared.view_bytes(id)?;
        encoded_view_commits(&view, &mut |commit| {
            (commit.len() == self.shared.root_commit_id.as_bytes().len()).then(|| found(commit))
        })
        .ok_or_else(|| CanonicalError::MalformedView(id.hex()))
    }

    /// Verifies and stores an operation received from a peer. The operation's view must
    /// already be stored, so that a stored operation is always readable.
    pub fn import_operation(&self, id: &CanonicalOp, bytes: &[u8]) -> Result<(), CanonicalError> {
        self.import_operation_parents(&id.0, bytes)?;
        Ok(())
    }

    /// [`Self::import_operation`], returning the parents of an operation it stored, which
    /// verifying it decoded, or `None` if the operation was stored already.
    fn import_operation_parents(
        &self,
        id: &OperationId,
        bytes: &[u8],
    ) -> Result<Option<Vec<OperationId>>, CanonicalError> {
        if self.has_operation(&CanonicalOp(id.clone())) {
            return Ok(None);
        }
        let parents = self.verify_operation(id, bytes)?;
        self.shared
            .log
            .append_operation(id, bytes)
            .map_err(self.shared.log_err())?;
        Ok(Some(parents))
    }

    /// Checks an operation, decoded, against its id, and returns its parents.
    fn verify_operation(
        &self,
        id: &OperationId,
        bytes: &[u8],
    ) -> Result<Vec<OperationId>, CanonicalError> {
        let op = codec::decode_operation(bytes, &self.root_operation_id().0)
            .map_err(|err| Shared::read_error("operation", id.hex(), err))?;
        admit(Admitted {
            kind: "operation",
            malformed: CanonicalError::MalformedOperation,
            expected: id.hex(),
            actual: OperationId::new(blake2b_hash(&op).to_vec()).hex(),
            names_its_commits: names_decoded_commits(bytes, encoded_op_commits, op_commit_ids(&op)),
        })?;
        origin::identity(&op)?;
        presence::check_stamp(&op).map_err(|_| CanonicalError::MalformedOperation(id.hex()))?;
        namespace::Namespace::check(&op.metadata)?;
        crate::node::retained_publication_intent(&op)
            .map_err(|_| CanonicalError::MalformedOperation(id.hex()))?;
        Ok(op.parents)
    }

    /// Verifies and stores a view received from a peer, in normal form (see
    /// `normal_view`). It is the normal form that is decoded and checked, since that is
    /// what the store will hold.
    pub fn import_view(&self, id: &ViewId, bytes: &[u8]) -> Result<(), CanonicalError> {
        if self.has_view(id) {
            return Ok(());
        }
        let normal = normal_view(bytes).ok_or_else(|| CanonicalError::MalformedView(id.hex()))?;
        let view = self.shared.views.decode(id, &normal)?;
        admit(Admitted {
            kind: "view",
            malformed: CanonicalError::MalformedView,
            expected: id.hex(),
            actual: ViewId::new(blake2b_hash(&view).to_vec()).hex(),
            names_its_commits: names_decoded_commits(
                &normal,
                encoded_view_commits,
                view_commit_ids(&view),
            ),
        })?;
        self.shared
            .log
            .append_view(id, &normal)
            .map_err(self.shared.log_err())
    }

    /// Whether `ancestor` is in `anc*(heads)`.
    pub fn is_ancestor(
        &self,
        ancestor: &CanonicalOp,
        heads: &[CanonicalOp],
    ) -> Result<bool, CanonicalError> {
        let mut seen: HashSet<CanonicalOp> = HashSet::new();
        let mut stack = heads.to_vec();
        while let Some(id) = stack.pop() {
            if id == *ancestor {
                return Ok(true);
            }
            if id == *self.root_operation_id() || !seen.insert(id.clone()) {
                continue;
            }
            stack.extend(self.parents(&id)?);
        }
        Ok(false)
    }

    /// The root and missing operations have generation zero. Any other operation has
    /// one more than its largest parent's generation.
    pub fn generation(&self, id: &CanonicalOp) -> Result<u64, CanonicalError> {
        self.generations([id].into_iter())(id)
    }

    /// Share provisional generations within one walk. Another can see more parents.
    fn generations<'a>(
        &self,
        tips: impl Iterator<Item = &'a CanonicalOp> + Clone,
    ) -> impl FnMut(&CanonicalOp) -> Result<u64, CanonicalError> {
        let mut provisional = HashMap::new();
        move |id| {
            self.shared
                .log
                .generation(&id.0, tips.clone().map(|tip| &tip.0), &mut provisional)
        }
    }

    /// Whether `ancestor` is in `anc*(op)`, both stored. Operations whose generation is no
    /// higher than `ancestor`'s cannot lead to it, so the search never enters them.
    pub fn is_ancestor_of(
        &self,
        ancestor: &CanonicalOp,
        op: &CanonicalOp,
    ) -> Result<bool, CanonicalError> {
        tracing::trace!(name: "is_ancestor_of", target: "musubi::work", "is_ancestor_of");
        if ancestor == op {
            return Ok(true);
        }
        let mut generation = self.generations([ancestor, op].into_iter());
        let target = generation(ancestor)?;
        let mut seen = HashSet::new();
        let mut stack = vec![op.clone()];
        while let Some(id) = stack.pop() {
            if id == *ancestor {
                return Ok(true);
            }
            if !seen.insert(id.clone()) || generation(&id)? <= target {
                continue;
            }
            stack.extend(self.parents(&id)?);
        }
        Ok(false)
    }

    /// The operations in `anc*(heads)` that `stop` rejects, ancestors before descendants.
    /// The walk does not enter operations that `stop` accepts, nor the root, nor operations
    /// this store lacks.
    pub fn ancestors_until(
        &self,
        heads: &[CanonicalOp],
        stop: impl Fn(&CanonicalOp) -> bool,
    ) -> Result<Vec<CanonicalOp>, CanonicalError> {
        tracing::trace!(name: "ancestors_until", target: "musubi::work", "ancestors_until");
        let mut seen = HashSet::new();
        postorder(
            heads,
            |id| {
                if !seen.insert(id.clone())
                    || id == self.root_operation_id()
                    || stop(id)
                    || !self.has_operation(id)
                {
                    return Ok(None);
                }
                self.parents(id).map(Some)
            },
            |id, _| id,
        )
    }

    /// Operations that could descend from a changed tip, with their parents.
    /// No operation below the lowest changed generation can be affected.
    pub(crate) fn reparent_candidates<'a>(
        &self,
        tips: &[CanonicalOp],
        changed: impl Iterator<Item = &'a CanonicalOp>,
    ) -> Result<Vec<(CanonicalOp, Vec<CanonicalOp>)>, CanonicalError> {
        tracing::trace!(name: "reparent_candidates", target: "musubi::work", "reparent_candidates");
        let mut generation = self.generations(tips.iter());
        let mut floor = u64::MAX;
        for id in changed {
            let height = generation(id)?;
            if height > 0 {
                floor = floor.min(height);
            }
        }
        let mut seen = HashSet::new();
        postorder(
            tips,
            |id| {
                if !seen.insert(id.clone()) || generation(id)? < floor {
                    return Ok(None);
                }
                self.parents(id).map(Some)
            },
            |id, parents| (id, parents.to_vec()),
        )
    }

    /// The operations in `anc*(heads)` but not in `anc*(bases)`, as [`Self::ancestors_until`]
    /// lists them with `stop` accepting `anc*(bases)`: ancestors before descendants, without
    /// the root or operations this store lacks.
    ///
    /// It walks down from both sides at once, an operation at a time in order of generation,
    /// marking what each side reaches, and stops once nothing it has yet to visit is reached
    /// from `heads` alone. An operation is visited only after every descendant it has among
    /// those visited, so its marks are complete when it is. So it reads what it returns, and
    /// what either side reaches no lower than the parents of the lowest of those, rather than
    /// the whole history.
    pub fn ancestors_excluding(
        &self,
        heads: &[CanonicalOp],
        bases: &[CanonicalOp],
    ) -> Result<Vec<CanonicalOp>, CanonicalError> {
        tracing::trace!(name: "ancestors_excluding", target: "musubi::work", "ancestors_excluding");
        if heads.is_empty() || heads == bases {
            return Ok(vec![]);
        }
        if bases.is_empty() || bases == std::slice::from_ref(self.root_operation_id()) {
            return self.ancestors_until(heads, |_| false);
        }
        let mut generation = self.generations(heads.iter().chain(bases));
        let ([head], [base]) = (heads, bases) else {
            return self.walk_difference(heads, bases, generation);
        };
        let floor = generation(base)?;
        #[cfg(test)]
        self.interleave();

        // Every operation above the base's generation is ours to return. Peel off a
        // single-parent chain so a push adding just that chain needs no queue or set.
        let mut frontier = heads.to_vec();
        let mut chain = vec![];
        for _ in floor..generation(head)? {
            let [id] = frontier.as_slice() else { break };
            let parents = self.parents(id)?;
            // A merge above the floor belongs to the result too. Resume at
            // its parents so we never read the merge a second time.
            chain.append(&mut frontier);
            frontier = parents;
        }
        if frontier == bases {
            chain.reverse();
            return Ok(chain);
        }
        let mut order = self.walk_difference(&frontier, bases, generation)?;
        order.extend(chain.into_iter().rev());
        Ok(order)
    }

    fn walk_difference(
        &self,
        heads: &[CanonicalOp],
        bases: &[CanonicalOp],
        mut generation: impl FnMut(&CanonicalOp) -> Result<u64, CanonicalError>,
    ) -> Result<Vec<CanonicalOp>, CanonicalError> {
        const HEAD: u8 = 1;
        const BASE: u8 = 2;
        struct Walk {
            marks: HashMap<CanonicalOp, u8>,
            queue: std::collections::BinaryHeap<(u64, CanonicalOp)>,
            /// Queued operations reached from `heads` and not `bases`.
            open: usize,
        }
        let mut mark =
            |walk: &mut Walk, id: &CanonicalOp, mark: u8| -> Result<(), CanonicalError> {
                match walk.marks.get_mut(id) {
                    Some(marks) => {
                        if *marks == HEAD && mark & BASE != 0 {
                            walk.open -= 1;
                        }
                        *marks |= mark;
                    }
                    None => {
                        let height = generation(id)?;
                        if height == 0 {
                            return Ok(());
                        }
                        walk.marks.insert(id.clone(), mark);
                        walk.queue.push((height, id.clone()));
                        if mark == HEAD {
                            walk.open += 1;
                        }
                    }
                }
                Ok(())
            };
        let mut walk = Walk {
            marks: HashMap::new(),
            queue: std::collections::BinaryHeap::new(),
            open: 0,
        };
        for id in bases {
            mark(&mut walk, id, BASE)?;
        }
        for id in heads {
            mark(&mut walk, id, HEAD)?;
        }
        let mut found = HashMap::new();
        while walk.open > 0 {
            let Some((_, id)) = walk.queue.pop() else {
                break;
            };
            let marks = walk.marks[&id];
            let parents = self.parents(&id)?;
            for parent in &parents {
                mark(&mut walk, parent, marks)?;
            }
            if marks == HEAD {
                walk.open -= 1;
                found.insert(id, parents);
            }
        }
        // Generation order decided membership. Restore the caller's parent
        // order from those same edges, consuming each entry on its first visit.
        postorder(heads, |id| Ok(found.remove(id)), |id, _| id)
    }
}

/// Visit siblings last to first and emit each operation after its parents.
/// `take` returns None at the boundary and on every repeat visit.
fn postorder<T>(
    heads: &[CanonicalOp],
    mut take: impl FnMut(&CanonicalOp) -> Result<Option<Vec<CanonicalOp>>, CanonicalError>,
    save: impl Fn(CanonicalOp, &[CanonicalOp]) -> T,
) -> Result<Vec<T>, CanonicalError> {
    enum Step<T> {
        Visit(CanonicalOp),
        Emit(T),
    }
    let mut order = Vec::new();
    let mut stack: Vec<_> = heads.iter().cloned().map(Step::Visit).collect();
    while let Some(step) = stack.pop() {
        match step {
            Step::Emit(value) => order.push(value),
            Step::Visit(id) => {
                if let Some(parents) = take(&id)? {
                    stack.push(Step::Emit(save(id, &parents)));
                    stack.extend(parents.into_iter().map(Step::Visit));
                }
            }
        }
    }
    Ok(order)
}

/// Adds the stored `kind` named `name` to `torn` if `read`, its hash once read, isn't
/// `id`; fails if it couldn't be read at all.
fn judge<H: AsRef<[u8]>>(
    torn: &mut Vec<String>,
    kind: &str,
    name: &str,
    id: &[u8],
    read: Result<H, CanonicalError>,
) -> Result<(), CanonicalError> {
    match read {
        Ok(hash) if hash.as_ref() == id => {}
        Ok(_) => torn.push(format!("{kind} {name} is something else")),
        Err(err) if err.unreadable() => return Err(err),
        Err(err) => torn.push(format!("{kind} {name}: {err}")),
    }
    Ok(())
}

/// Whether `id` is the root view's, whose file every store has implicitly.
fn is_root_view(id: &ViewId) -> bool {
    id.as_bytes().iter().all(|&b| b == 0)
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use std::collections::BTreeMap;

    use std::fs;

    use hegel::TestCase;
    use hegel::generators as gs;
    use jj_lib::merge::Merge;
    use jj_lib::op_store::RefTarget;
    use jj_lib::op_store::RemoteRefState;
    use prost::Message as _;

    use jj_lib::op_store::RemoteRef;
    use jj_lib::op_store::RemoteView;

    use super::*;
    use crate::objects::bundle;
    use crate::objects::bundle::BundleWriter;

    /// What the walker must find: every commit that jj's decoding of an operation and its
    /// view refers to.
    fn referenced_commits(op: &Operation, view: &View) -> BTreeSet<CommitId> {
        view_commit_ids(view)
            .chain(op_commit_ids(op))
            .cloned()
            .collect()
    }

    fn commit(i: u8) -> CommitId {
        CommitId::from_bytes(&[i; 20])
    }

    /// Every field jj writes commits to.
    #[test]
    fn encoded_commits_are_referenced_commits() {
        let dir = tempfile::tempdir().unwrap();
        let root_commit = commit(0);
        let store = CanonicalStore::open(dir.path(), root_commit.clone()).unwrap();
        let conflict = |i: u8| Merge::from_vec(vec![Some(commit(i)), Some(commit(i + 1)), None]);
        let tracked = |target| RemoteRef {
            target,
            state: RemoteRefState::Tracked,
        };
        let mut view = View::make_root(root_commit.clone());
        view.head_ids.extend([commit(1), commit(2)]);
        view.local_bookmarks = BTreeMap::from([
            ("main".into(), RefTarget::normal(commit(3))),
            ("split".into(), conflict(4)),
        ]);
        view.local_tags = BTreeMap::from([("v1".into(), RefTarget::normal(commit(6)))]);
        view.remote_views = BTreeMap::from([(
            "origin".into(),
            RemoteView {
                bookmarks: BTreeMap::from([
                    ("main".into(), tracked(RefTarget::normal(commit(7)))),
                    ("split".into(), tracked(conflict(8))),
                ]),
                tags: BTreeMap::from([("v1".into(), tracked(RefTarget::normal(commit(10))))]),
            },
        )]);
        view.git_refs = BTreeMap::from([("refs/heads/main".into(), RefTarget::normal(commit(11)))]);
        // Not the default workspace's, which jj also writes to the legacy `git_head`.
        view.git_heads = BTreeMap::from([("other".into(), RefTarget::normal(commit(12)))]);
        view.wc_commit_ids =
            BTreeMap::from([("default".into(), commit(13)), ("other".into(), commit(14))]);
        let view_id = store.write_view(&view).unwrap();
        let mut op = operation(store.root_operation_id(), view_id);
        op.commit_predecessors = Some(BTreeMap::from([(commit(15), vec![commit(16), commit(17)])]));
        let op_id = store.write_operation(&op).unwrap();

        let mut expected = referenced_commits(&op, &view);
        assert_eq!(expected.len(), 18);
        expected.remove(&root_commit);
        assert_eq!(
            store
                .required_commits(std::slice::from_ref(&op_id))
                .unwrap(),
            expected
        );

        // A second operation can name more commits even if the view didn't change.
        let mut next = operation(&op_id, op.view_id.clone());
        next.commit_predecessors = Some(BTreeMap::from([(commit(18), vec![commit(19)])]));
        let next_id = store.write_operation(&next).unwrap();
        // The closure check already decoded the second operation. Only the view is
        // shared with the accepted boundary, not either operation's predecessors.
        let mut pending = Requirements::default();
        store.require(&mut pending, &next_id, &next).unwrap();
        let (wanted, known) = store
            .closure_commits(pending, std::slice::from_ref(&op_id))
            .unwrap();
        assert_eq!(store.resolve(known).unwrap(), expected);
        let mut next_required = referenced_commits(&next, &view);
        next_required.remove(&root_commit);
        assert_eq!(wanted, next_required);

        // The stored delta for a different view uses the accepted view as its
        // base. Rebuilding through it must not mix the two sets of commits.
        let distinct = View::make_root(commit(20));
        let child = operation(&op_id, store.write_view(&distinct).unwrap());
        let child_id = store.write_operation(&child).unwrap();
        let cold = CanonicalStore::open(dir.path(), root_commit.clone()).unwrap();
        let mut pending = Requirements::default();
        cold.require(&mut pending, &child_id, &child).unwrap();
        let (wanted, known) = cold
            .closure_commits(pending, std::slice::from_ref(&op_id))
            .unwrap();
        assert_eq!(wanted, BTreeSet::from([commit(20)]));
        assert_eq!(cold.resolve(known).unwrap(), expected);

        expected.extend([commit(18), commit(19)]);
        assert_eq!(store.required_commits(&[op_id, next_id]).unwrap(), expected);
    }

    /// What a power cut can leave in the store is torn: a record cut short, or garbled. A
    /// scan stops there, so what comes before it still reads, `torn` reports the rest, and
    /// the next write cuts it off.
    #[test]
    fn torn_records_are_found() {
        let dir = musubi_testutil::tempdir();
        let store = CanonicalStore::open(dir.path(), commit(0)).unwrap();
        let view_id = store.write_view(&view_with_heads(1)).unwrap();
        let op = operation(store.root_operation_id(), view_id.clone());
        let op_id = store.write_operation(&op).unwrap();
        assert_eq!(store.torn().unwrap(), Vec::<String>::new());
        let log = dir.path().join("log");
        let len = fs::metadata(&log).unwrap().len();
        fs::OpenOptions::new()
            .write(true)
            .open(&log)
            .unwrap()
            .set_len(len - 1)
            .unwrap();

        let store = CanonicalStore::open(dir.path(), commit(0)).unwrap();
        assert!(!store.has_operation(&op_id));
        assert_eq!(store.read_view(&view_id).unwrap(), view_with_heads(1));
        let torn = store.torn().unwrap();
        assert_eq!(torn.len(), 1, "{torn:?}");
        assert!(
            torn[0].ends_with("bytes after the last whole record"),
            "{torn:?}"
        );
        assert_eq!(store.write_operation(&op).unwrap(), op_id);
        assert_eq!(store.torn().unwrap(), Vec::<String>::new());
        assert_eq!(store.read_operation(&op_id).unwrap(), origin::fresh(&op));
    }

    /// Stores a view encoded by hand, as a peer could send it.
    fn import_encoded(
        store: &CanonicalStore,
        view: &crate::protobuf::simple_op_store::View,
    ) -> ViewId {
        let bytes = view.encode_to_vec();
        // A view's id hashes jj's decoding of it, which the store reports for a wrong one.
        let id = match store.import_view(&ViewId::new(vec![1; 64]), &bytes) {
            Err(CanonicalError::HashMismatch { actual, .. }) => {
                ViewId::try_from_hex(&actual).unwrap()
            }
            other => panic!("{other:?}"),
        };
        store.import_view(&id, &bytes).unwrap();
        id
    }

    /// The fields older jj-libs wrote commits to, which jj still reads, and those that
    /// jj-lib writes only along with another field holding the same commits.
    #[test]
    #[allow(deprecated)]
    fn encoded_commits_include_legacy_fields() {
        use crate::protobuf::simple_op_store as proto;

        let dir = tempfile::tempdir().unwrap();
        let store = CanonicalStore::open(dir.path(), commit(0)).unwrap();
        let id = |i: u8| vec![i; 20];
        let target = |i: u8| {
            Some(proto::RefTarget {
                value: Some(proto::ref_target::Value::CommitId(id(i))),
            })
        };
        let legacy = proto::View {
            head_ids: vec![id(1)],
            wc_commit_id: id(2),
            bookmarks: vec![proto::Bookmark {
                name: "main".into(),
                local_target: Some(proto::RefTarget {
                    value: Some(proto::ref_target::Value::ConflictLegacy(
                        proto::RefConflictLegacy {
                            removes: vec![id(3)],
                            adds: vec![id(4), id(5)],
                        },
                    )),
                }),
                remote_bookmarks: vec![proto::RemoteBookmark {
                    remote_name: "origin".into(),
                    target: target(6),
                    state: Some(proto::RemoteRefState::Tracked as i32),
                }],
            }],
            git_refs: vec![proto::GitRef {
                name: "refs/tags/v1".into(),
                commit_id: id(7),
                target: None,
            }],
            git_head_legacy: id(8),
            ..Default::default()
        };
        // Remote bookmarks only in `remote_views`, and the git head only in `git_head`.
        let alone = proto::View {
            head_ids: vec![id(1)],
            remote_views: vec![proto::RemoteView {
                name: "origin".into(),
                bookmarks: vec![proto::RemoteRef {
                    name: "main".into(),
                    target_terms: vec![proto::RefTargetTerm { value: Some(id(9)) }],
                    state: proto::RemoteRefState::Tracked as i32,
                }],
                tags: vec![],
            }],
            git_head: target(10),
            has_git_refs_migrated_to_remote_tags: true,
            ..Default::default()
        };
        for (view, commits) in [(legacy, 8), (alone, 3)] {
            let view_id = import_encoded(&store, &view);
            let op = operation(store.root_operation_id(), view_id.clone());
            let op_id = store.write_operation(&op).unwrap();
            let expected = referenced_commits(&op, &store.read_view(&view_id).unwrap());
            assert_eq!(expected.len(), commits);
            assert_eq!(store.required_commits(&[op_id]).unwrap(), expected);
        }
    }

    /// An id jj would take for a commit, but that no commit has, makes a view malformed:
    /// empty, as an absent one decodes to, or too short.
    #[test]
    fn impossible_commits_are_refused() {
        use crate::protobuf::simple_op_store as proto;

        let dir = tempfile::tempdir().unwrap();
        let store = CanonicalStore::open(dir.path(), commit(0)).unwrap();
        let views = [
            proto::View {
                head_ids: vec![vec![]],
                ..Default::default()
            },
            proto::View {
                head_ids: vec![vec![1; 4]],
                ..Default::default()
            },
            proto::View {
                head_ids: vec![vec![1; 20]],
                wc_commit_ids: [("default".to_owned(), vec![])].into(),
                ..Default::default()
            },
            #[allow(deprecated)]
            proto::View {
                head_ids: vec![vec![1; 20]],
                git_refs: vec![proto::GitRef {
                    name: "refs/heads/main".into(),
                    commit_id: vec![],
                    target: None,
                }],
                ..Default::default()
            },
        ];
        for view in &views {
            let view_id = import_encoded(&store, view);
            let op_id = store
                .write_operation(&operation(store.root_operation_id(), view_id.clone()))
                .unwrap();
            assert!(
                matches!(
                    store.required_commits(&[op_id]),
                    Err(CanonicalError::MalformedView(ref hex)) if *hex == view_id.hex()
                ),
                "{view:?}"
            );
        }
        // A predecessor without an id, which prost leaves out and jj decodes as empty.
        let view_id = store.write_view(&view_with_heads(1)).unwrap();
        let mut op = operation(store.root_operation_id(), view_id);
        op.commit_predecessors = Some(BTreeMap::from([(CommitId::new(vec![]), vec![])]));
        let op_id = store.write_operation(&op).unwrap();
        assert!(matches!(
            store.required_commits(std::slice::from_ref(&op_id)),
            Err(CanonicalError::MalformedOperation(ref hex)) if *hex == op_id.0.hex()
        ));
    }

    /// An encoding that names commits jj doesn't read from it is refused, though it decodes
    /// to the view or operation its id stands for.
    #[test]
    #[allow(deprecated)]
    fn encodings_jj_reads_differently_are_refused() {
        use crate::protobuf::simple_op_store as proto;

        let dir = tempfile::tempdir().unwrap();
        let store = CanonicalStore::open(dir.path(), commit(0)).unwrap();
        // jj reads `git_heads`, and ignores the legacy `git_head_legacy` beside it.
        let target = proto::RefTarget {
            value: Some(proto::ref_target::Value::CommitId(vec![1; 20])),
        };
        let view = proto::View {
            head_ids: vec![vec![1; 20]],
            git_heads: vec![proto::GitHead {
                name: "default".into(),
                target: Some(target),
            }],
            git_head_legacy: vec![2; 20],
            has_git_refs_migrated_to_remote_tags: true,
            ..Default::default()
        }
        .encode_to_vec();
        let view_id = match store.import_view(&ViewId::new(vec![1; 64]), &view) {
            Err(CanonicalError::HashMismatch { actual, .. }) => {
                ViewId::try_from_hex(&actual).unwrap()
            }
            other => panic!("{other:?}"),
        };
        assert!(matches!(
            store.import_view(&view_id, &view),
            Err(CanonicalError::MalformedView(_))
        ));
        assert!(!store.has_view(&view_id));

        // jj ignores predecessors unless the operation says it stores them.
        let view_id = store.write_view(&view_with_heads(1)).unwrap();
        let op = proto::Operation {
            view_id: view_id.to_bytes(),
            parents: vec![store.root_operation_id().0.to_bytes()],
            metadata: Some(Default::default()),
            commit_predecessors: vec![proto::CommitPredecessors {
                commit_id: vec![3; 20],
                predecessor_ids: vec![],
            }],
            stores_commit_predecessors: false,
        }
        .encode_to_vec();
        let op_id = match store.import_operation(&CanonicalOp(OperationId::new(vec![1; 64])), &op) {
            Err(CanonicalError::HashMismatch { actual, .. }) => {
                CanonicalOp(OperationId::try_from_hex(&actual).unwrap())
            }
            other => panic!("{other:?}"),
        };
        assert!(matches!(
            store.import_operation(&op_id, &op),
            Err(CanonicalError::MalformedOperation(_))
        ));
        assert!(!store.has_operation(&op_id));
    }

    /// Parents read from an operation's encoding are those jj decodes: a merge's in order,
    /// and the root for an operation that has none, as from before jj had a root operation.
    #[test]
    fn parents_are_read_as_jj_decodes_them() {
        use crate::protobuf::simple_op_store as proto;

        let dir = musubi_testutil::tempdir();
        let store = CanonicalStore::open(dir.path(), commit(0)).unwrap();
        let root = store.root_operation_id().clone();
        let view_id = store.write_view(&view_with_heads(1)).unwrap();
        let a = store
            .write_operation(&operation(&root, view_id.clone()))
            .unwrap();
        let b = store
            .write_operation(&operation(&a, view_id.clone()))
            .unwrap();
        let mut merge = operation(&b, view_id.clone());
        merge.parents.push(a.0.clone());
        let merge = store.write_operation(&merge).unwrap();
        let orphan = proto::Operation {
            view_id: view_id.to_bytes(),
            metadata: Some(proto::OperationMetadata {
                attributes: vec![(origin::ORIGINAL_PARENTS.to_owned(), root.0.hex())]
                    .into_iter()
                    .collect(),
                ..Default::default()
            }),
            ..Default::default()
        }
        .encode_to_vec();
        let orphan_id =
            match store.import_operation(&CanonicalOp(OperationId::new(vec![1; 64])), &orphan) {
                Err(CanonicalError::HashMismatch { actual, .. }) => {
                    CanonicalOp(OperationId::try_from_hex(&actual).unwrap())
                }
                other => panic!("{other:?}"),
            };
        store.import_operation(&orphan_id, &orphan).unwrap();
        for id in [&root, &a, &b, &merge, &orphan_id] {
            assert_eq!(
                store.parents(id).unwrap(),
                CanonicalOp::parents_of(&store.read_operation(id).unwrap())
            );
        }
        assert_eq!(store.parents(&merge).unwrap(), [b, a]);
        assert_eq!(store.parents(&orphan_id).unwrap(), [root]);
    }

    /// A small oracle over the generated edges. Visit siblings last to first, the order
    /// specified by the stack walk. Removing an entry visits it once and stops at gaps.
    fn take_ancestors(
        graph: &mut HashMap<CanonicalOp, Vec<CanonicalOp>>,
        heads: &[CanonicalOp],
        order: &mut Vec<CanonicalOp>,
    ) {
        for head in heads.iter().rev() {
            if let Some(parents) = graph.remove(head) {
                take_ancestors(graph, &parents, order);
                order.push(head.clone());
            }
        }
    }

    /// Walking down from both sides in order of generation finds what `ancestors_until`
    /// does when it stops at everything the bases reach, and in the same order, whatever
    /// order the log holds the operations in, and in a store that lacks some of them.
    #[hegel::test(test_cases = 300)]
    fn ancestors_excluding_is_what_heads_reach_and_bases_dont(tc: TestCase) {
        let dir = musubi_testutil::tempdir();
        let writer = CanonicalStore::open(&dir.path().join("writer"), commit(0)).unwrap();
        let root = writer.root_operation_id().clone();
        let view_id = writer.write_view(&view_with_heads(1)).unwrap();
        let count = tc.draw(gs::integers::<usize>().min_value(1).max_value(12));
        let mut ops: Vec<CanonicalOp> = vec![];
        let mut graph = HashMap::new();
        for i in 0..count {
            let mut op = operation(&root, view_id.clone());
            op.metadata.description = i.to_string();
            op.parents.clear();
            let parents = tc.draw(gs::integers::<usize>().min_value(1).max_value(3));
            for _ in 0..parents {
                let pick = tc.draw(gs::integers::<usize>().max_value(i));
                let parent = if pick == i { &root } else { &ops[pick] };
                if !op.parents.contains(&parent.0) {
                    op.parents.push(parent.0.clone());
                }
            }
            let id = writer.write_operation(&op).unwrap();
            graph.insert(
                id.clone(),
                op.parents
                    .iter()
                    .cloned()
                    .map(CanonicalOp)
                    .collect::<Vec<_>>(),
            );
            ops.push(id);
        }
        let pick = |what: &str| -> Vec<CanonicalOp> {
            let picks = tc.draw(gs::vecs(gs::integers::<usize>().max_value(count)).max_size(3));
            let picked = picks
                .into_iter()
                .map(|i| ops.get(i).unwrap_or(&root).clone())
                .collect();
            tc.note(&format!("{what}: {picked:?}"));
            picked
        };
        let heads = pick("heads");
        let bases = pick("bases");
        let check = |store: &CanonicalStore, edges: &HashMap<_, _>| {
            let mut remaining = edges.clone();
            let mut below = vec![];
            take_ancestors(&mut remaining, &bases, &mut below);
            let mut expected = vec![];
            take_ancestors(&mut remaining, &heads, &mut expected);
            assert_eq!(store.ancestors_until(&bases, |_| false).unwrap(), below);
            assert_eq!(
                store
                    .ancestors_until(&heads, |id| below.contains(id))
                    .unwrap(),
                expected
            );
            // Even with parents missing, finding the difference and putting it in order
            // together read each operation at most once.
            let walk = &store.shared.log.walk;
            *walk.lock().unwrap() = Some(log::Walk::default());
            assert_eq!(store.ancestors_excluding(&heads, &bases).unwrap(), expected);
            let work = walk.lock().unwrap().take().unwrap();
            for ids in [&work.reads, &work.expanded] {
                let unique: HashSet<_> = ids.iter().collect();
                assert_eq!(ids.len(), unique.len(), "{ids:?}");
            }
            assert!(expected.iter().all(|id| work.reads.contains(&id.0)));
            // Parents come first in ops, so calculate even provisional generations
            // independently of the order in which the reader saw them.
            let mut expected = HashMap::new();
            let mut provisional = HashMap::new();
            for id in &ops {
                let height = edges.get(id).map_or(0, |parents| {
                    1 + parents
                        .iter()
                        .filter_map(|p| expected.get(p))
                        .max()
                        .copied()
                        .unwrap_or(0)
                });
                expected.insert(id.clone(), height);
                assert_eq!(
                    store
                        .shared
                        .log
                        .generation(&id.0, ops.iter().map(|tip| &tip.0), &mut provisional)
                        .unwrap(),
                    height
                );
                if edges.len() == graph.len() {
                    assert_eq!(store.generation(id).unwrap(), height);
                    assert!(provisional.is_empty());
                }
            }
            // Reparenting needs every parent of a candidate, but never reads the
            // history below the lowest changed generation.
            let tips: Vec<_> = heads.iter().chain(&bases).cloned().collect();
            let floor = bases
                .iter()
                .filter_map(|id| expected.get(id))
                .copied()
                .filter(|height| *height > 0)
                .min()
                .unwrap_or(u64::MAX);
            let mut all = vec![];
            take_ancestors(&mut edges.clone(), &tips, &mut all);
            let candidates: Vec<_> = all
                .into_iter()
                .filter(|id| expected[id] >= floor)
                .map(|id| (id.clone(), edges[&id].clone()))
                .collect();
            *walk.lock().unwrap() = Some(log::Walk::default());
            assert_eq!(
                store.reparent_candidates(&tips, bases.iter()).unwrap(),
                candidates
            );
            assert_eq!(
                walk.lock().unwrap().take().unwrap().reads.len(),
                candidates.len()
            );
        };
        check(&writer, &graph);

        // The same operations, imported in another order. Stop once along the way, then
        // finish the import: an earlier walk's provisional generations mustn't persist.
        let path = dir.path().join("reader");
        let reader = CanonicalStore::open(&path, commit(0)).unwrap();
        reader
            .import_view(&view_id, &writer.view_bytes(&view_id).unwrap())
            .unwrap();
        let importer = CanonicalStore::open(&path, commit(0)).unwrap();
        let mut subset = HashMap::new();
        let mut remaining = ops.clone();
        let stop = tc.draw(gs::integers::<usize>().max_value(count - 1));
        for i in 0..count {
            if i == stop {
                check(&reader, &subset);
            }
            let next = tc.draw(gs::integers::<usize>().max_value(remaining.len() - 1));
            let id = remaining.remove(next);
            importer
                .import_operation(&id, &writer.operation_bytes(&id).unwrap())
                .unwrap();
            subset.insert(id.clone(), graph[&id].clone());
        }
        check(&reader, &graph);
        check(&CanonicalStore::open(&path, commit(0)).unwrap(), &graph);
    }

    /// If one walk gives the base its generation before its parent arrives but the
    /// head its generation after, a shared parent can look newer than the base.
    #[test]
    fn a_parent_arriving_during_a_walk_stays_shared() {
        for parent_is_base in [false, true] {
            let dir = musubi_testutil::tempdir();
            let store = CanonicalStore::open(dir.path(), commit(0)).unwrap();
            let other = CanonicalStore::open(dir.path(), commit(0)).unwrap();
            let view = store.write_view(&view_with_heads(1)).unwrap();
            let parent = operation(store.root_operation_id(), view.clone());
            let mut child = operation(&CanonicalStore::operation_id(&parent), view);
            let base = if parent_is_base {
                CanonicalStore::operation_id(&parent)
            } else {
                store.write_operation(&child).unwrap()
            };
            child.metadata.description = "other child".into();
            let head = store.write_operation(&child).unwrap();
            assert_eq!(store.generation(&head).unwrap(), 1);
            *store.meanwhile.lock().unwrap() = Some(Box::new(move || {
                other.write_operation(&parent).unwrap();
            }));
            let heads = [head];
            let bases = [base];
            assert_eq!(store.ancestors_excluding(&heads, &bases).unwrap(), heads);
            assert_eq!(store.generation(&heads[0]).unwrap(), 2);
            assert_eq!(store.ancestors_excluding(&heads, &bases).unwrap(), heads);
        }
    }

    /// A delta made against bytes of its base other than the store's normal form, which a
    /// peer can send, is stored anew rather than as it came: stored, it would rebuild from
    /// the normal form into something else, under an id it was checked against.
    #[test]
    fn a_delta_against_another_encoding_of_its_base_is_made_again() {
        let dir = musubi_testutil::tempdir();
        let root_commit = CommitId::from_bytes(&[0; 20]);
        let sender = CanonicalStore::open(&dir.path().join("sender"), root_commit.clone()).unwrap();
        let root = sender.root_operation_id().clone();
        let base_view = sender.write_view(&view_with_heads(30)).unwrap();
        let base = sender
            .write_operation(&operation(&root, base_view.clone()))
            .unwrap();
        let view = view_with_heads(31);
        let child_view = sender.write_view(&view).unwrap();
        let child = sender
            .write_operation(&operation(&base, child_view.clone()))
            .unwrap();

        // The base, its heads in the opposite order, and a delta against those bytes.
        let normal = sender.view_bytes(&base_view).unwrap();
        let mut proto = crate::protobuf::simple_op_store::View::decode(&*normal).unwrap();
        proto.head_ids.reverse();
        let reordered = proto.encode_to_vec();
        assert_ne!(reordered, normal);
        let delta =
            bundle::view_delta(&reordered, &sender.view_bytes(&child_view).unwrap()).unwrap();
        let bundle_file = tempfile::NamedTempFile::new_in(dir.path()).unwrap();
        let mut writer = BundleWriter::create(bundle_file.path()).unwrap();
        writer.view(base_view.as_bytes(), &reordered).unwrap();
        writer
            .operation(base.0.as_bytes(), &sender.operation_bytes(&base).unwrap())
            .unwrap();
        writer
            .view_delta_made(child_view.as_bytes(), base_view.as_bytes(), &delta)
            .unwrap();
        writer
            .operation(child.0.as_bytes(), &sender.operation_bytes(&child).unwrap())
            .unwrap();
        writer.finish().unwrap();

        let receiver_dir = dir.path().join("receiver");
        let receiver = CanonicalStore::open(&receiver_dir, root_commit.clone()).unwrap();
        receiver.import_operations(bundle_file.path()).unwrap();
        drop(receiver);
        // Opened again, with nothing rebuilt yet.
        let receiver = CanonicalStore::open(&receiver_dir, root_commit).unwrap();
        assert_eq!(receiver.read_view(&child_view).unwrap(), view);
        assert_eq!(receiver.torn().unwrap(), Vec::<String>::new());
    }

    /// Bundles a peer could send: each view in one of three encodings that decode to it (the
    /// sender's normal form; its heads reversed; and with an unknown field after them, which
    /// is in normal form but isn't the sender's), whole, or as a delta made against any encoding of any view before
    /// it; some sent twice; across bundles imported in turn by two stores sharing a log, as
    /// the daemon and a command do, with batches small enough to cross. Whatever an import
    /// makes of each, refusing it or not, everything stored reads back, from the log opened
    /// afresh, as what its id says. And a bundle as musubi makes one, in the sender's normal
    /// form with deltas against the view before, is taken whole.
    #[hegel::test(test_cases = 200)]
    fn imports_store_only_what_reads_back_as_its_id(tc: TestCase) {
        use crate::protobuf::simple_op_store as proto;

        let dir = musubi_testutil::tempdir();
        let root_commit = commit(0);
        let sender = CanonicalStore::open(&dir.path().join("sender"), root_commit.clone()).unwrap();
        let count = tc.draw(gs::integers::<usize>().min_value(1).max_value(10));
        // Each view's id and the sender's bytes for it, and the operation it is the view of.
        let mut views: Vec<(ViewId, Vec<u8>)> = vec![];
        let mut ops: Vec<CanonicalOp> = vec![];
        let mut parent = sender.root_operation_id().clone();
        for _ in 0..count {
            let heads = tc.draw(gs::integers::<u8>().min_value(1).max_value(12));
            let first = tc.draw(gs::integers::<u8>().min_value(1).max_value(8));
            let mut view = View::make_root(root_commit.clone());
            view.head_ids = (first..first + heads).map(commit).collect();
            let view_id = sender.write_view(&view).unwrap();
            let op = sender
                .write_operation(&operation(&parent, view_id.clone()))
                .unwrap();
            views.push((view_id.clone(), sender.view_bytes(&view_id).unwrap()));
            ops.push(op.clone());
            parent = op;
        }
        let encode = |jj: &[u8], how: u8| -> Vec<u8> {
            match how {
                0 => jj.to_vec(),
                1 => {
                    let mut view = proto::View::decode(jj).unwrap();
                    view.head_ids.reverse();
                    view.encode_to_vec()
                }
                // A length-delimited field 99, which jj's schema doesn't have.
                _ => [jj, &[0x9a, 0x06, 0x01, 0x00]].concat(),
            }
        };
        let honest = tc.draw(gs::booleans());
        let receiver_dir = dir.path().join("receiver");
        let receivers = [
            CanonicalStore::open(&receiver_dir, root_commit.clone()).unwrap(),
            CanonicalStore::open(&receiver_dir, root_commit.clone()).unwrap(),
        ];
        // The encoding each view went in first: a delta against it makes the view again, so
        // that the receiver takes it in, where a delta against another fails its check.
        let mut sent = vec![0; count];
        let mut next = 0;
        while next < count {
            let size = tc
                .draw(gs::integers::<usize>().min_value(1).max_value(count - next))
                .min(count - next);
            let path = dir.path().join(format!("bundle-{next}"));
            let mut writer = BundleWriter::create(&path).unwrap();
            for i in next..next + size {
                let (view_id, jj) = &views[i];
                let times = if honest {
                    1
                } else {
                    tc.draw(gs::integers::<u8>().min_value(1).max_value(2))
                };
                for time in 0..times {
                    let how = if honest {
                        0
                    } else {
                        tc.draw(gs::integers::<u8>().max_value(2))
                    };
                    if time == 0 {
                        sent[i] = how;
                    }
                    let contents = encode(jj, how);
                    // Honest: a delta against the view before, as an export makes one.
                    let base = match (i, tc.draw(gs::integers::<u8>().max_value(3))) {
                        (0, _) => None,
                        _ if honest => Some((i - 1, 0)),
                        // Mostly against the view before, as bundles are, in the encoding
                        // it went in, across batches and within them.
                        (_, 0) => Some((i - 1, sent[i - 1])),
                        (_, 1) => {
                            let at = tc.draw(gs::integers::<usize>().max_value(i - 1));
                            Some((at, sent[at]))
                        }
                        (_, 2) => Some((
                            tc.draw(gs::integers::<usize>().max_value(i - 1)),
                            tc.draw(gs::integers::<u8>().max_value(2)),
                        )),
                        _ => None,
                    };
                    match base {
                        Some((at, base_how)) if views[at].0 != *view_id => {
                            let (base_id, base_jj) = &views[at];
                            let delta =
                                bundle::view_delta(&encode(base_jj, base_how), &contents).unwrap();
                            writer
                                .view_delta_made(view_id.as_bytes(), base_id.as_bytes(), &delta)
                                .unwrap();
                        }
                        _ => writer.view(view_id.as_bytes(), &contents).unwrap(),
                    }
                }
                writer
                    .operation(
                        ops[i].0.as_bytes(),
                        &sender.operation_bytes(&ops[i]).unwrap(),
                    )
                    .unwrap();
            }
            writer.finish().unwrap();
            let receiver = &receivers[tc.draw(gs::integers::<usize>().max_value(1))];
            let imported = receiver.import_operations(&path);
            if honest {
                imported.unwrap();
            }
            let fresh = CanonicalStore::open(&receiver_dir, root_commit.clone()).unwrap();
            assert_eq!(fresh.torn().unwrap(), Vec::<String>::new());
            next += size;
        }
        if honest {
            let fresh = CanonicalStore::open(&receiver_dir, root_commit).unwrap();
            for ((view_id, _), op) in views.iter().zip(&ops) {
                assert_eq!(
                    blake2b_hash(&fresh.read_view(view_id).unwrap()).as_slice(),
                    view_id.as_bytes()
                );
                assert!(fresh.has_operation(op));
            }
        }
    }

    /// Another process can append a view that an import has checked, but not yet appended,
    /// in other bytes, which the log then keeps. A delta in the import made against the
    /// import's bytes for it is then made again, not stored as it came against bytes the log
    /// doesn't hold.
    #[test]
    fn a_delta_whose_base_another_process_appends_first_is_made_again() {
        let dir = musubi_testutil::tempdir();
        let root_commit = CommitId::from_bytes(&[0; 20]);
        let sender = CanonicalStore::open(&dir.path().join("sender"), root_commit.clone()).unwrap();
        let root = sender.root_operation_id().clone();
        let base_view = sender.write_view(&view_with_heads(30)).unwrap();
        let base = sender
            .write_operation(&operation(&root, base_view.clone()))
            .unwrap();
        let view = view_with_heads(31);
        let child_view = sender.write_view(&view).unwrap();
        let child = sender
            .write_operation(&operation(&base, child_view.clone()))
            .unwrap();
        let normal = sender.view_bytes(&base_view).unwrap();
        // The base in other bytes, in normal form too: an unknown field after the rest.
        let other = [normal.as_slice(), &[0x9a, 0x06, 0x01, 0x00]].concat();
        assert_eq!(normal_view(&other).as_deref(), Some(other.as_slice()));
        let delta = bundle::view_delta(&other, &sender.view_bytes(&child_view).unwrap()).unwrap();
        let bundle_file = tempfile::NamedTempFile::new_in(dir.path()).unwrap();
        let mut writer = BundleWriter::create(bundle_file.path()).unwrap();
        writer.view(base_view.as_bytes(), &other).unwrap();
        writer
            .operation(base.0.as_bytes(), &sender.operation_bytes(&base).unwrap())
            .unwrap();
        writer
            .view_delta_made(child_view.as_bytes(), base_view.as_bytes(), &delta)
            .unwrap();
        writer
            .operation(child.0.as_bytes(), &sender.operation_bytes(&child).unwrap())
            .unwrap();
        writer.finish().unwrap();

        let receiver_dir = dir.path().join("receiver");
        let receiver = CanonicalStore::open(&receiver_dir, root_commit.clone()).unwrap();
        let elsewhere = CanonicalStore::open(&receiver_dir, root_commit.clone()).unwrap();
        let (id, bytes) = (base_view.clone(), normal.clone());
        *receiver.meanwhile.lock().unwrap() = Some(Box::new(move || {
            elsewhere.import_view(&id, &bytes).unwrap();
        }));
        receiver.import_operations(bundle_file.path()).unwrap();
        drop(receiver);
        let fresh = CanonicalStore::open(&receiver_dir, root_commit).unwrap();
        assert_eq!(fresh.view_bytes(&base_view).unwrap(), normal);
        assert_eq!(fresh.read_view(&child_view).unwrap(), view);
        assert_eq!(fresh.torn().unwrap(), Vec::<String>::new());
    }

    fn view_with_heads(heads: u8) -> View {
        let mut view = View::make_root(CommitId::from_bytes(&[0; 20]));
        view.head_ids = (1..=heads)
            .map(|i| CommitId::from_bytes(&[i; 20]))
            .collect();
        view
    }

    fn operation(parent: &CanonicalOp, view_id: ViewId) -> Operation {
        let mut op = Operation::make_root(view_id);
        op.parents = vec![parent.0.clone()];
        op
    }

    /// A missing delta base can leave both complete operations and an orphaned view.
    /// Reopening and receiving the full history must still make every view readable.
    #[test]
    fn a_missing_delta_base_keeps_only_completed_batches() {
        let dir = tempfile::tempdir().unwrap();
        let root = CommitId::from_bytes(&[0; 20]);
        let sender = CanonicalStore::open(&dir.path().join("sender"), root.clone()).unwrap();
        let dest = dir.path().join("receiver");
        let receiver = CanonicalStore::open(&dest, root.clone()).unwrap();
        let mut parent = sender.root_operation_id().clone();
        let mut ops = vec![];
        let mut views = vec![];
        for n in 1..=4 {
            let view = sender.write_view(&view_with_heads(n)).unwrap();
            parent = sender
                .write_operation(&operation(&parent, view.clone()))
                .unwrap();
            ops.push(parent.clone());
            views.push(view);
        }

        // Send 1, 2 and 4 as if the receiver already had 3. In unit tests the second
        // view closes a batch, immediately before the second operation arrives.
        let path = dir.path().join("bundle");
        let offered = [ops[0].clone(), ops[1].clone(), ops[3].clone()];
        sender.export_operations(&offered, &path).unwrap();
        assert!(matches!(
            receiver.import_operations(&path),
            Err(CanonicalError::MissingDeltaBase { view, base })
                if view == views[3].hex() && base == views[2].hex()
        ));
        drop(receiver);
        let receiver = CanonicalStore::open(&dest, root).unwrap();
        assert_eq!(
            receiver.read_operation_view(&ops[0]).unwrap(),
            view_with_heads(1)
        );
        assert!(ops[1..].iter().all(|op| !receiver.has_operation(op)));
        assert!(receiver.has_view(&views[1]));
        assert!(!receiver.has_view(&views[3]));

        sender.export_operations(&ops, &path).unwrap();
        let imported = receiver.import_operations(&path).unwrap();
        assert_eq!(imported.len(), ops.len());
        for (i, (id, parents)) in imported.into_iter().enumerate() {
            assert_eq!(id, ops[i]);
            assert_eq!(parents.is_some(), i != 0);
            assert_eq!(
                receiver.read_operation_view(&id).unwrap(),
                sender.read_operation_view(&id).unwrap()
            );
        }
    }

    /// jj writes a set in hash order, so two stores can hold different bytes for the same
    /// view. A view sent as a delta against it still arrives intact.
    #[test]
    fn delta_survives_differently_encoded_base() {
        let dir = tempfile::tempdir().unwrap();
        let root_commit = CommitId::from_bytes(&[0; 20]);
        let sender = CanonicalStore::open(&dir.path().join("sender"), root_commit.clone()).unwrap();
        let receiver = CanonicalStore::open(&dir.path().join("receiver"), root_commit).unwrap();
        let root = sender.root_operation_id().clone();

        let base_view = sender.write_view(&view_with_heads(30)).unwrap();
        let base = sender
            .write_operation(&operation(&root, base_view.clone()))
            .unwrap();
        let view = view_with_heads(31);
        let child_view = sender.write_view(&view).unwrap();
        let child = sender
            .write_operation(&operation(&base, child_view.clone()))
            .unwrap();

        // The receiver has the base, with its heads in the opposite order.
        let bytes = sender.view_bytes(&base_view).unwrap();
        let mut proto = crate::protobuf::simple_op_store::View::decode(&*bytes).unwrap();
        proto.head_ids.reverse();
        let reordered = proto.encode_to_vec();
        assert_ne!(reordered, bytes);
        receiver.import_view(&base_view, &reordered).unwrap();
        receiver
            .import_operation(&base, &sender.operation_bytes(&base).unwrap())
            .unwrap();

        let bundle = tempfile::NamedTempFile::new().unwrap();
        sender
            .export_operations(std::slice::from_ref(&child), bundle.path())
            .unwrap();
        assert_eq!(
            receiver.import_operations(bundle.path()).unwrap(),
            [(child, Some(vec![base]))]
        );
        assert_eq!(receiver.read_view(&child_view).unwrap(), view);
    }
}
