//! Objects that canonical operations refer to, and moving them between stores.
//!
//! A canonical operation requires the commits its view and `commit_predecessors` mention,
//! plus everything reachable from them. Objects move between stores as bundles, one framed
//! file format for every backend (see [`bundle`]), so the transfer layer never needs to know
//! which backend a hive uses. See "Objects" in docs/internals/design.md.

use std::io;
use std::path::Path;

use jj_lib::backend::CommitId;
use jj_lib::simple_backend::SimpleBackend;
use jj_lib::stacked_table::TableStoreError;
use jj_lib::store::Store;
use serde::Deserialize;
use serde::Serialize;
use thiserror::Error;

use crate::git_command::GitError;

pub mod bundle;
mod git;
pub mod git_extras;
mod memory;
mod power;
mod simple;

pub use git::CHANGE_ID_LENGTH;
pub use git::GitObjects;
pub use git::GitStore;
pub use git::Incompleteness;
pub use git::KEEP_REFS;
pub use power::on_battery;
pub use simple::SimpleStore;

/// A backend musubi supports: the kind of repository a hive's machines have, which decides
/// how its objects are stored and moved. Every copy in a hive, and the hub's store of it,
/// has the same backend, down to the hash a git repository names its objects with: commits
/// named with one hash are different commits under the other.
///
/// Written as its [`Self::name`], in `hive.toml`, the hub store's `backend` file and the
/// wire alike.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(into = "String", try_from = "String")]
pub enum Backend {
    /// jj's git backend, its default.
    Git(GitHash),
    /// jj's simple backend, which exists mainly for jj's own tests.
    Simple,
}

/// The hash a git repository names its objects with, which `git init --object-format`
/// chooses once and for all.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GitHash {
    Sha1,
    Sha256,
}

impl GitHash {
    pub fn kind(self) -> gix::hash::Kind {
        match self {
            Self::Sha1 => gix::hash::Kind::Sha1,
            Self::Sha256 => gix::hash::Kind::Sha256,
        }
    }

    /// The hash of `kind`, if musubi supports it.
    pub fn of(kind: gix::hash::Kind) -> Option<Self> {
        match kind {
            gix::hash::Kind::Sha1 => Some(Self::Sha1),
            gix::hash::Kind::Sha256 => Some(Self::Sha256),
            _ => None,
        }
    }

    /// Its name for `git init --object-format`.
    pub fn object_format(self) -> &'static str {
        match self {
            Self::Sha1 => "sha1",
            Self::Sha256 => "sha256",
        }
    }
}

impl std::fmt::Display for GitHash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Sha1 => "SHA-1",
            Self::Sha256 => "SHA-256",
        })
    }
}

impl Backend {
    /// jj's git backend with SHA-1, as `jj git init` makes by default.
    pub const GIT: Self = Self::Git(GitHash::Sha1);

    /// The backend of a jj store, if musubi supports it.
    pub fn of(store: &Store) -> Option<Self> {
        if let Ok(git) = jj_lib::git::get_git_backend(store) {
            GitHash::of(git.git_repo().object_hash()).map(Self::Git)
        } else if store.backend().name() == SimpleBackend::NAME {
            Some(Self::Simple)
        } else {
            None
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Git(GitHash::Sha1) => "git",
            Self::Git(GitHash::Sha256) => "git-sha256",
            Self::Simple => "simple",
        }
    }

    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "git" => Some(Self::GIT),
            "git-sha256" => Some(Self::Git(GitHash::Sha256)),
            "simple" => Some(Self::Simple),
            _ => None,
        }
    }

    /// The backend's root commit, which every view may mention and no store contains.
    pub fn root_commit(self) -> CommitId {
        match self {
            Self::Git(hash) => CommitId::new(vec![0; hash.kind().len_in_bytes()]),
            Self::Simple => CommitId::from_bytes(&[0; 64]),
        }
    }
}

impl From<Backend> for String {
    fn from(backend: Backend) -> Self {
        backend.name().to_owned()
    }
}

impl TryFrom<String> for Backend {
    type Error = String;

    fn try_from(name: String) -> Result<Self, String> {
        Self::parse(&name).ok_or_else(|| format!("unknown backend {name:?}"))
    }
}

#[derive(Debug, Error)]
pub enum ObjectError {
    #[error(transparent)]
    Git(#[from] GitError),
    #[error("reading the git repository")]
    Gix(#[source] Box<dyn std::error::Error + Send + Sync>),
    #[error("I/O error")]
    Io(#[from] io::Error),
    #[error("missing objects after receiving bundle: {0}")]
    NotConnected(String),
    #[error("failed to read commit {commit}")]
    ReadCommit {
        commit: String,
        source: Box<dyn std::error::Error + Send + Sync>,
    },
    #[error("backend extras table")]
    Extras(#[from] TableStoreError),
    #[error("malformed extras entry for {0}")]
    MalformedExtras(String),
    #[error("malformed bundle: {0}")]
    MalformedBundle(String),
    #[error("malformed {kind} object {id}")]
    MalformedObject { kind: &'static str, id: String },
    #[error("backend error")]
    Backend(#[from] jj_lib::backend::BackendError),
}

/// A store of commits and everything they reach, able to exchange bundles with another
/// store of the same backend.
pub trait ObjectStore {
    /// The subset of `commits` not present.
    fn missing(&self, commits: &[CommitId]) -> Result<Vec<CommitId>, ObjectError>;

    /// Writes a bundle to `out` holding everything reachable from `wants` and not from
    /// `haves`. The receiver must have every object reachable from `haves`; haves this store
    /// lacks are ignored.
    fn export(&self, wants: &[CommitId], haves: &[CommitId], out: &Path)
    -> Result<(), ObjectError>;

    /// Fails unless everything reachable from `wants` is present, given that everything
    /// reachable from `haves` is.
    fn check_connected(&self, wants: &[CommitId], haves: &[CommitId]) -> Result<(), ObjectError>;

    /// The commits reachable from `wants` but not from `haves` whose only parent is the
    /// root commit: in git terms, the parentless commits. Two repositories that share one
    /// share history.
    fn roots(&self, wants: &[CommitId], haves: &[CommitId]) -> Result<Vec<CommitId>, ObjectError>;

    /// Stores a bundle's objects, then fails unless everything reachable from `wants` is
    /// present, given that everything reachable from `haves` was.
    fn import(
        &self,
        bundle: &Path,
        wants: &[CommitId],
        haves: &[CommitId],
    ) -> Result<(), ObjectError>;

    /// Tells a hub's store the visible heads of its accepted head's view, which a store may
    /// index for exporting what they reach.
    fn mark_head(&self, _commits: &[CommitId]) -> Result<(), ObjectError> {
        Ok(())
    }
}
