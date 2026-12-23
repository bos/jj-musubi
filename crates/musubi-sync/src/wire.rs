//! The bytes on the wire between nodes and a hub.
//!
//! Messages are postcard-encoded [`Envelope`]s. Every envelope starts with the protocol
//! version, the jj-lib version, and the sender's release of musubi, and each side refuses to
//! talk across a mismatch of the first two: canonical operation ids are hashes of jj-lib's
//! structs, so peers must agree on jj-lib exactly (docs/internals/design.md,
//! "Compatibility"). The three are read before the rest, which another release may encode
//! differently, so no release may change how they're encoded. The release lets a daemon
//! behind its hub's upgrade itself, whatever the hub's protocol.
//!
//! A small bundle travels inline, in the message that refers to it; a larger one as a blob,
//! in chunks, several of them in flight at once. A message that would itself exceed the
//! transport's payload limit (a long list of operation ids, say) is stored as a blob and
//! sent as [`HubRequest::Indirect`] or [`HubReply::Indirect`].

use std::io;
use std::io::Write as _;
use std::path::Path;

use jj_lib::backend::CommitId;
use jj_lib::object_id::ObjectId as _;
use musubi_core::message::OpEntry;
use musubi_core::message::Reply;
use musubi_core::message::Request;
use musubi_hub::activity::HubActivity;
use musubi_hub::activity::Report;
use musubi_hub::hub_dir::HiveId;
use musubi_hub::hub_dir::HiveInfo;
use musubi_hub::hub_dir::HiveSummary;
use musubi_hub::hub_dir::JoinRequest;
use musubi_hub::hub_dir::Joined;
use serde::Deserialize;
use serde::Serialize;

use crate::Attachment;
use crate::blobs::BlobId;
use crate::blobs::BlobStore;

pub const PROTOCOL_VERSION: u32 = 32;
pub const JJ_LIB_VERSION: &str = "0.48.0";
/// This release of musubi, as every message says, and `musubi --version`: for a build deployed
/// from source, followed by when it was deployed and its commit (`build.rs`).
pub const RELEASE: &str = env!("MUSUBI_RELEASE");

/// An operation or commit id on the wire.
pub type WireId = Vec<u8>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireAttachment {
    None,
    Blob { blob: BlobId, len: u64 },
    // As bytes, which postcard copies at once, rather than a sequence it takes one at a
    // time: attachments and chunks run to a megabyte.
    Inline(#[serde(with = "serde_bytes")] Vec<u8>),
    Haves(Vec<WireId>),
}

impl WireAttachment {
    /// `attachment` as it travels: inline if it fits in what `inline_left` leaves of the
    /// message, which it then takes, and otherwise as a blob, which `store` stores.
    pub fn of(
        attachment: &Attachment,
        inline_left: &mut u64,
        store: impl FnOnce(&Path) -> io::Result<(BlobId, u64)>,
    ) -> anyhow::Result<Self> {
        Ok(match attachment {
            Attachment::None => Self::None,
            Attachment::Bundle(_) | Attachment::File(_) => {
                let path = attachment.bundle_path()?;
                let len = std::fs::metadata(path)?.len();
                if len <= *inline_left {
                    *inline_left -= len;
                    Self::Inline(std::fs::read(path)?)
                } else {
                    let (blob, len) = store(path)?;
                    Self::Blob { blob, len }
                }
            }
            Attachment::Haves(ids) => Self::Haves(ids.iter().map(|id| id.to_bytes()).collect()),
        })
    }

    /// The attachment this stands for: inline bytes in a temporary file in `blobs`, and a
    /// blob as `find` makes it.
    pub fn into_attachment(
        self,
        blobs: &BlobStore,
        find: impl FnOnce(BlobId) -> anyhow::Result<Attachment>,
    ) -> anyhow::Result<Attachment> {
        Ok(match self {
            Self::None => Attachment::None,
            Self::Blob { blob, .. } => find(blob)?,
            Self::Inline(bytes) => {
                // Not reopened truncating (see `BundleWriter::create`).
                let mut file = blobs.temp_file()?;
                file.write_all(&bytes)?;
                Attachment::bundle(file.into_temp_path())
            }
            Self::Haves(ids) => Attachment::Haves(ids.into_iter().map(CommitId::new).collect()),
        })
    }
}

pub type WireRequest = Request<WireId, WireAttachment>;
pub type WireReply = Reply<WireId, WireAttachment>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum HubRequest {
    Protocol(WireRequest),
    /// The real request is the content of this blob, already uploaded.
    Indirect {
        blob: BlobId,
    },
    PutChunk {
        blob: BlobId,
        total: u64,
        offset: u64,
        #[serde(with = "serde_bytes")]
        data: Vec<u8>,
    },
    GetChunk {
        blob: BlobId,
        offset: u64,
        len: u64,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum HubReply {
    Protocol(WireReply),
    /// The real reply is the content of this blob; fetch it with `GetChunk`.
    Indirect {
        blob: BlobId,
        len: u64,
    },
    /// After `PutChunk`: the receiver has the first `received` bytes, or all of them.
    ChunkAck {
        received: u64,
        complete: bool,
    },
    Chunk {
        total: u64,
        #[serde(with = "serde_bytes")]
        data: Vec<u8>,
    },
    Error(String),
    /// The hub has no hive by the id asked about, nor did it remove one: it lost it, or is
    /// not the hub the asker was part of.
    NoHive,
    /// `musubi hub remove` removed the hive asked about.
    Removed,
}

/// The first token of every subject the hub serves (docs/internals/design.md, "Transport").
const SUBJECT_PREFIX: &str = "musubi";

/// What stands in for a hive id in the subject of requests to the hub as a whole:
/// `musubi.hub.rpc`.
pub const HUB_TOKEN: &str = "hub";

/// The subject of requests to the hive `hive`; with [`HUB_TOKEN`], to the hub as a whole,
/// and with `*`, a pattern for all of them.
pub fn rpc_subject(hive: &str) -> String {
    format!("{SUBJECT_PREFIX}.{hive}.rpc")
}

/// The subject the hub announces the hive `hive`'s new heads on.
pub fn head_subject(hive: &str) -> String {
    format!("{SUBJECT_PREFIX}.{hive}.head")
}

/// What a request's subject names in place of a hive id (see [`rpc_subject`]).
pub fn rpc_token(subject: &str) -> Option<&str> {
    subject
        .strip_prefix(SUBJECT_PREFIX)?
        .strip_prefix('.')?
        .strip_suffix(".rpc")
}

/// A request about the hub's hives rather than within one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum HubWideRequest {
    /// Find the hive a repository belongs to, creating it if need be.
    Join(JoinRequest),
    /// Hives in id order. Resume after the last id on the preceding page.
    List {
        after: Option<HiveId>,
    },
    /// Look up a hive by name, name prefix, or id.
    Resolve {
        name: String,
    },
    Rename {
        name: String,
        to: String,
    },
    Remove {
        name: String,
        immediately: bool,
    },
    /// How a machine's sync with the hive `hive`, by id, went: its daemon says after each.
    Report {
        hive: HiveId,
        report: Report,
    },
    /// What the hub has seen of its hives since it started, for `musubi top`.
    Activity,
    /// Validate and reserve the destination's inherited names before clone makes its path.
    PrepareClone {
        /// The exact id returned by Resolve, never a hive name or prefix.
        hive: HiveId,
        backend: musubi_jj::objects::Backend,
        remote_bindings: std::collections::BTreeMap<String, musubi_jj::remote_url::RemoteBinding>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum HubWideReply {
    Joined(Joined),
    Hives {
        hives: Vec<HiveSummary>,
        more: bool,
    },
    /// Let the reporting daemon follow a rename without sending the hive's clone settings,
    /// recorded URLs and machine names after every sync.
    Reported {
        id: HiveId,
        name: String,
    },
    Hive(HiveInfo),
    /// Renamed or removed. Include the previous name if it fits in the reply.
    Changed(Option<String>),
    Activity(HubActivity),
    Error(String),
}

/// Published on the head subject whenever the hub accepts a new head.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HeadNotice {
    pub seq: u64,
    pub head: WireId,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Envelope<T> {
    pub protocol: u32,
    pub jj_lib: String,
    pub release: String,
    pub body: T,
}

impl<T: Serialize> Envelope<T> {
    fn new(body: T) -> Self {
        Self {
            protocol: PROTOCOL_VERSION,
            jj_lib: JJ_LIB_VERSION.to_owned(),
            release: RELEASE.to_owned(),
            body,
        }
    }

    pub fn encode(body: T) -> anyhow::Result<Vec<u8>> {
        Ok(postcard::to_stdvec(&Self::new(body))?)
    }
}

/// The start of an [`Envelope`], the same in every release.
#[derive(Deserialize)]
struct Versions<'a> {
    protocol: u32,
    jj_lib: &'a str,
    release: &'a str,
}

/// The release of musubi that sent `bytes`, which this release can read even where it can't
/// read the rest.
pub fn release_of(bytes: &[u8]) -> Option<&str> {
    let (versions, _) = postcard::take_from_bytes::<Versions<'_>>(bytes).ok()?;
    Some(versions.release)
}

impl<T: for<'de> Deserialize<'de>> Envelope<T> {
    /// Checks versions, then decodes the body, which may not decode across them.
    pub fn decode(bytes: &[u8]) -> anyhow::Result<T> {
        let (versions, body) = postcard::take_from_bytes::<Versions<'_>>(bytes)?;
        anyhow::ensure!(
            versions.protocol == PROTOCOL_VERSION && versions.jj_lib == JJ_LIB_VERSION,
            "incompatible peer: protocol {} with jj-lib {} (musubi {}), but this is protocol {} \
             with jj-lib {} (musubi {RELEASE}); run the same release of musubi on the hub and \
             every machine",
            versions.protocol,
            versions.jj_lib,
            versions.release,
            PROTOCOL_VERSION,
            JJ_LIB_VERSION
        );
        let (body, rest) = postcard::take_from_bytes(body)?;
        anyhow::ensure!(
            rest.is_empty(),
            "a message with {} bytes after its end",
            rest.len()
        );
        Ok(body)
    }
}

/// The largest chunk to put in one message, leaving room for the envelope: 1024 bytes, or half
/// of `max_payload` where that is less.
pub fn chunk_size(max_payload: usize) -> usize {
    max_payload.saturating_sub(1024).max(max_payload / 2)
}

/// An error's message, cut short to fit in one reply: it can quote what the peer sent, and
/// a reply too large to send leaves the peer waiting for its timeout.
pub fn fit_error(mut message: String, max_payload: usize) -> String {
    let limit = chunk_size(max_payload);
    if message.len() > limit {
        message.truncate(message.floor_char_boundary(limit));
        message.push('…');
    }
    message
}

/// How many bytes of attachments one message carries inline, leaving room for the rest of
/// it. Larger attachments travel as blobs.
pub fn inline_limit(max_payload: usize) -> u64 {
    (max_payload / 4) as u64
}

/// Converts ids and attachments of a request.
pub fn map_request<O, A, P, B>(
    request: Request<O, A>,
    mut id: impl FnMut(O) -> P,
    mut attachment: impl FnMut(A) -> anyhow::Result<B>,
) -> anyhow::Result<Request<P, B>> {
    Ok(match request {
        Request::Fetch { base, haves } => Request::Fetch {
            base: id(base),
            haves: attachment(haves)?,
        },
        Request::GetObjects {
            for_ops,
            base,
            haves,
        } => Request::GetObjects {
            for_ops: for_ops.into_iter().map(&mut id).collect(),
            base: id(base),
            haves: attachment(haves)?,
        },
        Request::Push {
            ops,
            ops_attachment,
            objects,
            expected,
            new,
        } => Request::Push {
            ops: ops.into_iter().map(&mut id).collect(),
            ops_attachment: attachment(ops_attachment)?,
            objects: attachment(objects)?,
            expected: id(expected),
            new: id(new),
        },
    })
}

/// Converts ids and attachments of a reply.
pub fn map_reply<O, A, P, B>(
    reply: Reply<O, A>,
    mut id: impl FnMut(O) -> P,
    mut attachment: impl FnMut(A) -> anyhow::Result<B>,
) -> anyhow::Result<Reply<P, B>> {
    Ok(match reply {
        Reply::Head { kind, seq, head } => Reply::Head {
            kind,
            seq,
            head: id(head),
        },
        Reply::Fetched {
            seq,
            head,
            ops,
            ops_attachment,
            objects,
        } => Reply::Fetched {
            seq,
            head: id(head),
            ops: ops
                .into_iter()
                .map(|entry| OpEntry {
                    id: id(entry.id),
                    parents: entry.parents.into_iter().map(&mut id).collect(),
                })
                .collect(),
            ops_attachment: attachment(ops_attachment)?,
            objects: attachment(objects)?,
        },
        Reply::Objects {
            for_ops,
            attachment: a,
        } => Reply::Objects {
            for_ops: for_ops.into_iter().map(&mut id).collect(),
            attachment: attachment(a)?,
        },
    })
}

/// Chunk messages with the longest possible offsets and totals.
#[cfg(any(test, kani))]
fn chunk_messages(data: Vec<u8>) -> (HubRequest, HubReply) {
    let put = HubRequest::PutChunk {
        blob: BlobId([0xff; 32]),
        total: u64::MAX,
        offset: u64::MAX,
        data: data.clone(),
    };
    let reply = HubReply::Chunk {
        total: u64::MAX,
        data,
    };
    (put, reply)
}

/// Postcard encodes serde_bytes as a varint length then raw bytes. Replace the empty
/// vector's length with the actual length without allocating the data.
#[cfg(any(test, kani))]
#[allow(clippy::unwrap_used)]
fn chunk_message_sizes(len: usize) -> [usize; 2] {
    use postcard::experimental::serialized_size;

    let (put, reply) = chunk_messages(Vec::new());
    let extra = serialized_size(&len).unwrap() - serialized_size(&0usize).unwrap() + len;
    [
        serialized_size(&Envelope::new(put)).unwrap() + extra,
        serialized_size(&Envelope::new(reply)).unwrap() + extra,
    ]
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;

    fn envelope<T: Serialize>(protocol: u32, jj_lib: &str, body: T) -> Vec<u8> {
        let envelope = Envelope {
            protocol,
            jj_lib: jj_lib.to_owned(),
            release: "9.9.9".to_owned(),
            body,
        };
        postcard::to_stdvec(&envelope).unwrap()
    }

    /// Messages carry the jj-lib version musubi is built with, as the workspace pins it, and
    /// tests run the jj of that version: peers on different ones must refuse each other,
    /// since canonical operation ids are hashes of jj-lib's structs.
    #[test]
    fn jj_lib_version_is_the_pinned_one() {
        let manifest = concat!(env!("CARGO_MANIFEST_DIR"), "/../../Cargo.toml");
        let manifest = std::fs::read_to_string(manifest).unwrap();
        let pin = format!(r#"jj-lib = {{ version = "={JJ_LIB_VERSION}""#);
        assert!(
            manifest.contains(&pin),
            "jj-lib isn't pinned to {JJ_LIB_VERSION}"
        );
        assert_eq!(musubi_testutil::JJ_VERSION, JJ_LIB_VERSION);
    }

    #[test]
    fn a_reply_decodes() {
        let reply = HubReply::Error("no".to_owned());
        let bytes = Envelope::encode(reply.clone()).unwrap();
        assert_eq!(Envelope::<HubReply>::decode(&bytes).unwrap(), reply);
    }

    /// Nothing may follow a message, as nothing honest sends.
    #[test]
    fn bytes_after_a_message_are_refused() {
        let mut bytes = Envelope::encode(HubReply::Error("no".to_owned())).unwrap();
        bytes.push(0);
        let err = Envelope::<HubReply>::decode(&bytes).unwrap_err();
        assert!(err.to_string().contains("1 bytes after its end"), "{err}");
    }

    /// A message from another release is refused for its versions, even where this release
    /// can't decode the rest of it.
    #[test]
    fn another_release_is_refused_whatever_it_sends() {
        let unknown_variant = u32::MAX;
        let bytes = envelope(PROTOCOL_VERSION + 1, "9.9.9", unknown_variant);
        let err = Envelope::<HubReply>::decode(&bytes).unwrap_err();
        assert!(
            err.to_string().starts_with(&format!(
                "incompatible peer: protocol {} with jj-lib 9.9.9",
                PROTOCOL_VERSION + 1
            )),
            "{err}"
        );
        let bytes = envelope(PROTOCOL_VERSION, JJ_LIB_VERSION, unknown_variant);
        let err = Envelope::<HubReply>::decode(&bytes).unwrap_err();
        assert!(!err.to_string().contains("incompatible"), "{err}");
    }

    /// Check Kani's size calculation against real bytes at the minimum payload and each
    /// subsequent increase in the width of the chunk's length prefix.
    #[test]
    fn a_full_chunk_fits() {
        let minimum = *musubi_transport::stream::PLAUSIBLE_PAYLOADS.start();
        for limit in [minimum, (1 << 14) + 1024, (1 << 21) + 1024] {
            let chunk = chunk_size(limit);
            let (put, reply) = chunk_messages(vec![0xff; chunk]);
            let sizes = [
                Envelope::encode(put).unwrap().len(),
                Envelope::encode(reply).unwrap().len(),
            ];
            assert_eq!(sizes, chunk_message_sizes(chunk));
            assert!(sizes.into_iter().all(|size| size <= limit));
        }
    }

    /// Any release reads the release that sent a message, whatever its protocol, so that a
    /// daemon learns its hub is newer from the hub's refusal.
    #[test]
    fn the_sender_release_reads_across_protocols() {
        let bytes = envelope(PROTOCOL_VERSION + 1, "9.9.9", u32::MAX);
        assert_eq!(release_of(&bytes), Some("9.9.9"));
        let bytes = Envelope::encode(HubReply::NoHive).unwrap();
        assert_eq!(release_of(&bytes), Some(RELEASE));
        assert_eq!(release_of(&[]), None);
    }
}

#[cfg(kani)]
mod proofs {
    use musubi_transport::stream::PLAUSIBLE_PAYLOADS;

    use super::*;

    /// A full chunk fits even with the longest offsets, leaving at most 1 KiB unused.
    #[kani::proof]
    #[kani::unwind(34)]
    fn a_chunk_leaves_room_for_the_envelope() {
        let max_payload: usize = kani::any();
        kani::assume(PLAUSIBLE_PAYLOADS.contains(&max_payload));
        let chunk = chunk_size(max_payload);
        assert!(chunk > 0 && chunk >= max_payload / 2);
        assert!(max_payload - chunk <= 1024);
        let [put, reply] = chunk_message_sizes(chunk);
        assert!(put <= max_payload && reply <= max_payload);
    }
}
