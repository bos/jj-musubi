//! Content-addressed blobs and chunked transfer (docs/internals/protocol.md, "Chunked blobs").
//!
//! A transfer session is keyed by the blob's id, so it is never confused with another
//! blob's. Chunks may arrive lost, duplicated, or out of order: the receiver appends only
//! bytes that extend what it has contiguously, reports how much that is, and checks the
//! hash once everything has arrived, starting over on a mismatch. A receiver that already
//! has the blob reports it complete at once. `formal/Musubi/Chunks.lean` models this
//! receiver (`receive`), proves it a refinement of the protocol's model, and proves that a
//! sender resending from the prefix it reports finishes, attempt by attempt however few chunks
//! each carries before its deadline; `receive_follows_the_prefix_model` checks it against that
//! model (docs/internals/conformance.md, "Chunked blobs").
//!
//! Sweeps take blobs by age, so a blob a chunk moves to or from is renewed, at most every
//! [`RENEW_AFTER`]: one being moved stays as long as chunks of it keep moving, however long
//! that takes.

use std::collections::HashSet;
use std::fs;
use std::fs::File;
use std::fs::OpenOptions;
use std::io;
use std::io::Read as _;
use std::io::Seek as _;
use std::io::SeekFrom;
use std::io::Write as _;
use std::ops::Range;
use std::path::Path;
use std::path::PathBuf;
use std::sync::Mutex;
use std::time::Duration;
use std::time::SystemTime;

use musubi_jj::files;
use serde::Deserialize;
use serde::Serialize;

/// How often a blob that chunks keep moving to or from is renewed, at most: rarely enough that
/// a transfer doesn't touch its file's time at every chunk, and often enough that a sweep of
/// what has gone untouched for an hour never takes one still moving, though minutes pass
/// between its chunks, as while a node's sync waits to be tried again.
pub const RENEW_AFTER: Duration = Duration::from_secs(600);

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct BlobId(pub [u8; 32]);

impl BlobId {
    pub fn of_file(path: &Path) -> io::Result<(Self, u64)> {
        let mut hasher = blake3::Hasher::new();
        let len = io::copy(&mut File::open(path)?, &mut hasher)?;
        Ok((Self(*hasher.finalize().as_bytes()), len))
    }

    pub fn of_bytes(bytes: &[u8]) -> Self {
        Self(*blake3::hash(bytes).as_bytes())
    }

    pub fn hex(&self) -> String {
        blake3::Hash::from_bytes(self.0).to_hex().to_string()
    }
}

impl std::fmt::Debug for BlobId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "BlobId({})", &self.hex()[..12])
    }
}

/// What a receiver has of a blob after taking a chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Received {
    /// The first `n` bytes; send from there.
    Prefix(u64),
    Complete,
}

/// Blobs in a directory: `complete/<id>` and `partial/<id>`.
///
/// Blobs are not synced to disk: they only carry transfers, and syncing a clone's takes
/// seconds. So a blob this store did not write or check itself, as since a crash, is
/// checked before it is trusted, since one left torn would otherwise fail its hash check at
/// every receiver, every time it was sent.
pub struct BlobStore {
    dir: PathBuf,
    /// The complete blobs this store wrote or checked.
    whole: Mutex<HashSet<BlobId>>,
}

impl BlobStore {
    pub fn open(dir: &Path) -> io::Result<Self> {
        fs::create_dir_all(dir.join("complete"))?;
        fs::create_dir_all(dir.join("partial"))?;
        Ok(Self {
            dir: dir.to_owned(),
            whole: Mutex::new(HashSet::new()),
        })
    }

    fn whole(&self) -> std::sync::MutexGuard<'_, HashSet<BlobId>> {
        self.whole
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn complete_path(&self, id: &BlobId) -> PathBuf {
        self.dir.join("complete").join(id.hex())
    }

    fn partial_path(&self, id: &BlobId) -> PathBuf {
        self.dir.join("partial").join(id.hex())
    }

    /// The finished blob's file, if this store has it whole. One it did not write or check
    /// is checked now, and removed if torn.
    pub fn get(&self, id: &BlobId) -> Option<PathBuf> {
        let path = self.complete_path(id);
        if !path.exists() {
            return None;
        }
        if !self.whole().contains(id) {
            if !BlobId::of_file(&path).is_ok_and(|(actual, _)| actual == *id) {
                fs::remove_file(&path).ok();
                return None;
            }
            self.whole().insert(*id);
        }
        Some(path)
    }

    /// Whether this store has `id` whole, renewing it if so, as for a blob prepared again.
    pub fn renew(&self, id: &BlobId) -> io::Result<bool> {
        let Some(path) = self.get(id) else {
            return Ok(false);
        };
        renew(&path)?;
        Ok(true)
    }

    /// Adds a file this side created, returning its id and length. The file is linked in
    /// rather than copied where the filesystem allows: a bundle can be gigabytes, and its
    /// creator deletes its own name for it. A blob of that id already here whole is kept:
    /// renaming over it would make ext4 write the new one out to disk. It is wanted again,
    /// so it becomes as new as one just added.
    pub fn insert_file(&self, path: &Path) -> io::Result<(BlobId, u64)> {
        let (id, len) = BlobId::of_file(path)?;
        if let Some(existing) = self.get(&id) {
            renew(&existing)?;
        } else {
            let linked = tempfile::Builder::new().make_in(self.dir.join("partial"), |tmp| {
                fs::hard_link(path, tmp).or_else(|err| match err.kind() {
                    // Taken: tempfile tries another name.
                    io::ErrorKind::AlreadyExists => Err(err),
                    _ => fs::copy(path, tmp).map(drop),
                })
            })?;
            linked
                .persist(self.complete_path(&id))
                .map_err(|err| err.error)?;
            self.whole().insert(id);
        }
        Ok((id, len))
    }

    /// [`Self::insert_file`] for bytes in memory.
    pub fn insert_bytes(&self, bytes: &[u8]) -> io::Result<(BlobId, u64)> {
        let id = BlobId::of_bytes(bytes);
        if let Some(existing) = self.get(&id) {
            renew(&existing)?;
        } else {
            files::replace_through(&self.dir.join("partial"), &self.complete_path(&id), bytes)?;
            self.whole().insert(id);
        }
        Ok((id, bytes.len() as u64))
    }

    /// How much of `id` this store has received: the length of its partial blob.
    pub fn prefix(&self, id: &BlobId) -> u64 {
        fs::metadata(self.partial_path(id)).map_or(0, |metadata| metadata.len())
    }

    /// Takes a chunk of `id`, which is `total` bytes long. See the module docs. What it has
    /// of the blob, whole or in part, is renewed, as a chunk that adds to it renews it.
    pub fn receive(
        &self,
        id: &BlobId,
        total: u64,
        offset: u64,
        data: &[u8],
    ) -> io::Result<Received> {
        if let Some(path) = self.get(id) {
            // As a sender confirming the blob does, while it uploads what goes with it.
            renew_if_due(&path, fs::metadata(&path).and_then(|m| m.modified()));
            return Ok(Received::Complete);
        }
        let partial = self.partial_path(id);
        let mut file = OpenOptions::new()
            .create(true)
            .read(true)
            .append(true)
            .open(&partial)?;
        let metadata = file.metadata()?;
        let have = metadata.len();
        if let Some(skip) = new_from(have, offset, data.len()) {
            file.write_all(&data[skip..])?;
        } else {
            renew_if_due(&partial, metadata.modified());
        }
        let have = file.metadata()?.len();
        if have < total {
            return Ok(Received::Prefix(have));
        }
        drop(file);
        let (actual, len) = BlobId::of_file(&partial)?;
        if actual != *id || len != total {
            // Corrupt or mismatched data: start over.
            fs::remove_file(&partial)?;
            return Ok(Received::Prefix(0));
        }
        fs::rename(&partial, self.complete_path(id))?;
        self.whole().insert(*id);
        Ok(Received::Complete)
    }

    /// Up to `len` bytes of a finished blob from `offset`, and the blob's total length.
    pub fn read(&self, id: &BlobId, offset: u64, len: usize) -> io::Result<(u64, Vec<u8>)> {
        self.read_from(id, offset, len, false)
    }

    /// [`Self::read`] for a chunk sent to a receiver, which renews the blob.
    pub fn read_chunk(&self, id: &BlobId, offset: u64, len: usize) -> io::Result<(u64, Vec<u8>)> {
        self.read_from(id, offset, len, true)
    }

    fn read_from(
        &self,
        id: &BlobId,
        offset: u64,
        len: usize,
        renewing: bool,
    ) -> io::Result<(u64, Vec<u8>)> {
        let path = self
            .get(id)
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "no such blob"))?;
        let mut file = File::open(&path)?;
        let metadata = file.metadata()?;
        if renewing {
            renew_if_due(&path, metadata.modified());
        }
        let total = metadata.len();
        let span = span(total, offset, len);
        file.seek(SeekFrom::Start(span.start))?;
        let mut data = vec![];
        file.take(span.end - span.start).read_to_end(&mut data)?;
        Ok((total, data))
    }

    pub fn remove(&self, id: &BlobId) {
        self.whole().remove(id);
        fs::remove_file(self.complete_path(id)).ok();
        fs::remove_file(self.partial_path(id)).ok();
    }

    /// A temporary file, under `partial/`, so that [`Self::sweep`] removes it if a crash
    /// leaves it behind.
    pub fn temp_file(&self) -> io::Result<tempfile::NamedTempFile> {
        tempfile::NamedTempFile::new_in(self.dir.join("partial"))
    }

    /// Removes blobs, finished or not, and temporary files, last modified before `cutoff`.
    pub fn sweep(&self, cutoff: SystemTime) {
        sweep_files(&self.dir.join("complete"), cutoff, |entry| {
            let name = entry.file_name();
            let mut whole = self.whole();
            if fs::remove_file(entry.path()).is_ok()
                && let Some(hash) = name
                    .to_str()
                    .and_then(|hex| blake3::Hash::from_hex(hex).ok())
            {
                whole.remove(&BlobId(*hash.as_bytes()));
            }
        });
        sweep_dir(&self.dir.join("partial"), cutoff);
    }
}

/// The bytes [`BlobStore::read`] takes of a blob of `total` bytes: up to `len` from `offset`,
/// and none past the end.
pub(crate) fn span(total: u64, offset: u64, len: usize) -> Range<u64> {
    let start = offset.min(total);
    start..start + (len as u64).min(total - start)
}

/// Where the bytes of a chunk of `len` bytes at `offset` that extend a prefix of `have` bytes
/// start, if any do.
fn new_from(have: u64, offset: u64, len: usize) -> Option<usize> {
    // A chunk at an offset near `u64::MAX`, which no honest sender uses, extends nothing.
    let end = offset.saturating_add(len as u64);
    (offset <= have && end > have)
        .then(|| usize::try_from(have - offset).expect("chunks are small"))
}

/// Removes the files in `dir` last modified before `cutoff`.
pub(crate) fn sweep_dir(dir: &Path, cutoff: SystemTime) {
    sweep_files(dir, cutoff, |entry| {
        fs::remove_file(entry.path()).ok();
    });
}

/// Visits the files in `dir` last modified before `cutoff`.
fn sweep_files(dir: &Path, cutoff: SystemTime, mut remove: impl FnMut(fs::DirEntry)) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let old = entry
            .metadata()
            .and_then(|m| m.modified())
            .is_ok_and(|t| t < cutoff);
        if old {
            remove(entry);
        }
    }
}

/// Renews the blob at `path`, last modified at `modified`, if [`RENEW_AFTER`] has passed since.
/// A blob that can't be renewed is still read or received: it may be swept sooner.
fn renew_if_due(path: &Path, modified: io::Result<SystemTime>) {
    let due = modified.is_ok_and(|modified| modified.elapsed().is_ok_and(|age| age >= RENEW_AFTER));
    if due && let Err(err) = renew(path) {
        tracing::debug!("cannot renew {}: {err}", path.display());
    }
}

/// Makes a blob's file as new as one just added, since the hub expires blobs by age.
fn renew(path: &Path) -> io::Result<()> {
    // Open for writing, which Windows needs to set the time; nothing is written.
    OpenOptions::new()
        .write(true)
        .open(path)?
        .set_modified(SystemTime::now())
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use hegel::TestCase;
    use hegel::generators as gs;

    use super::*;
    use crate::oracle::Oracle;

    /// A file this side created goes into the store without being copied.
    #[cfg(unix)]
    #[test]
    fn inserted_files_are_linked() {
        use std::os::unix::fs::MetadataExt as _;
        let dir = tempfile::tempdir().unwrap();
        let store = BlobStore::open(&dir.path().join("blobs")).unwrap();
        let file = dir.path().join("bundle");
        fs::write(&file, b"contents").unwrap();
        let (id, len) = store.insert_file(&file).unwrap();
        assert_eq!(len, 8);
        let stored = store.get(&id).unwrap();
        let inode = |path: &Path| fs::metadata(path).unwrap().ino();
        assert_eq!(inode(&file), inode(&stored));
        fs::remove_file(&file).unwrap();
        assert_eq!(store.read(&id, 0, 100).unwrap(), (8, b"contents".to_vec()));
    }

    /// A sweep takes an old temporary file and forgets an old completed blob.
    #[test]
    fn a_sweep_forgets_only_old_files() {
        let dir = musubi_testutil::tempdir();
        let store = BlobStore::open(dir.path()).unwrap();
        let (_, path) = store.temp_file().unwrap().keep().unwrap();
        let (old, _) = store.insert_bytes(b"old").unwrap();
        let (fresh, _) = store.insert_bytes(b"fresh").unwrap();
        age(&path);
        age(&store.complete_path(&old));

        store.sweep(SystemTime::UNIX_EPOCH + Duration::from_secs(1));

        assert!(!path.exists());
        assert!(!store.complete_path(&old).exists());
        assert!(store.complete_path(&fresh).exists());
        assert_eq!(*store.whole(), HashSet::from([fresh]));
    }

    /// A blob that a crash left torn, before the store opened, is neither served nor kept.
    #[test]
    fn a_torn_blob_is_replaced() {
        let dir = tempfile::tempdir().unwrap();
        let blobs = dir.path().join("blobs");
        let file = dir.path().join("bundle");
        fs::write(&file, b"contents").unwrap();
        let (id, _) = BlobId::of_file(&file).unwrap();
        let torn = || {
            let store = BlobStore::open(&blobs).unwrap();
            fs::write(store.complete_path(&id), b"cont").unwrap();
            store
        };
        assert!(torn().read(&id, 0, 100).is_err());
        let store = torn();
        store.insert_file(&file).unwrap();
        assert_eq!(store.read(&id, 0, 100).unwrap(), (8, b"contents".to_vec()));
        let store = torn();
        store.insert_bytes(b"contents").unwrap();
        assert_eq!(store.read(&id, 0, 100).unwrap(), (8, b"contents".to_vec()));
    }

    /// A chunk renews what a store has of its blob as `Chunks.lean`'s `refresh` says, which
    /// the oracle works out: once [`RENEW_AFTER`] has passed since it last was, and not
    /// before. So does one read to send it, one taken of a blob stored whole, and one taken of
    /// a partial blob that adds nothing to it; one that adds to it writes it, renewing it at
    /// once. A plain read doesn't renew it.
    #[test]
    fn chunks_renew_what_they_touch() {
        let dir = musubi_testutil::tempdir();
        let store = BlobStore::open(dir.path()).unwrap();
        let blob = b"0123456789";
        let (whole, _) = store.insert_bytes(blob).unwrap();
        let partial = BlobId::of_bytes(b"abcdefghij");
        store.receive(&partial, 10, 0, b"abcd").unwrap();
        let minute = Duration::from_secs(60);
        let age_of = |path: &Path| {
            fs::metadata(path)
                .unwrap()
                .modified()
                .unwrap()
                .elapsed()
                .unwrap()
        };
        let set_age = |path: &Path, age: Duration| {
            OpenOptions::new()
                .write(true)
                .open(path)
                .unwrap()
                .set_modified(SystemTime::now() - age)
                .unwrap();
        };
        type Touch<'a> = (&'a str, PathBuf, Box<dyn Fn() + 'a>, bool);
        let touches: Vec<Touch<'_>> = vec![
            (
                "read to send",
                store.complete_path(&whole),
                Box::new(|| drop(store.read_chunk(&whole, 0, 4).unwrap())),
                true,
            ),
            (
                "taken whole",
                store.complete_path(&whole),
                Box::new(|| {
                    assert_eq!(
                        store.receive(&whole, 10, 0, b"01").unwrap(),
                        Received::Complete
                    );
                }),
                true,
            ),
            (
                "taken in part, adding nothing",
                store.partial_path(&partial),
                Box::new(|| {
                    assert_eq!(
                        store.receive(&partial, 10, 0, b"ab").unwrap(),
                        Received::Prefix(4)
                    );
                }),
                true,
            ),
            (
                "read",
                store.complete_path(&whole),
                Box::new(|| drop(store.read(&whole, 0, 4).unwrap())),
                false,
            ),
        ];
        let ages = [RENEW_AFTER - minute, RENEW_AFTER + minute];
        let renewed_ages = Oracle::rows(
            &serde_json::json!({
                "op": "refresh",
                "renew": RENEW_AFTER.as_secs(),
                "ages": ages.map(|age| age.as_secs()),
            }),
            "ages",
            ages.len(),
        );
        for (touch, path, take, renews) in &touches {
            for (age, model) in ages.iter().zip(&renewed_ages) {
                set_age(path, *age);
                take();
                let renewed = age_of(path) < minute;
                if *renews {
                    let observed = if renewed { 0 } else { age.as_secs() };
                    assert_eq!(model, observed, "{touch}, {age:?} old");
                } else {
                    assert!(!renewed, "{touch}, {age:?} old");
                }
            }
        }
    }

    /// A chunk whose offset and length add up past `u64::MAX` is ignored, not an overflow.
    #[test]
    fn chunk_past_the_largest_offset_is_ignored() {
        let dir = tempfile::tempdir().unwrap();
        let store = BlobStore::open(dir.path()).unwrap();
        let id = BlobId::of_bytes(b"blob");
        let received = store.receive(&id, 4, u64::MAX - 1, b"ob").unwrap();
        assert_eq!(received, Received::Prefix(0));
    }

    /// What a chunk of `receive_follows_the_prefix_model` carries wrong, if anything.
    #[derive(Clone, Copy, Debug)]
    enum DataDamage {
        Honest,
        /// The first byte's low bit flipped.
        Flipped,
        /// A byte too many.
        Extra,
    }

    /// The blob's total length, as a chunk of `receive_follows_the_prefix_model` claims it.
    #[derive(Clone, Copy, Debug)]
    enum TotalClaim {
        Honest,
        OneShort,
        OneLong,
    }

    /// A step the test took, and what `BlobStore` made of it: its reply to a chunk (none
    /// for a sweep), the partial blob, and whether it has the blob.
    struct Taken {
        step: serde_json::Value,
        received: Option<Received>,
        partial: Vec<u8>,
        stored: bool,
    }

    /// The prefix receiver's steps, `receive` among them, as `formal/Musubi/Chunks.lean`
    /// takes them from `initP`, through the oracle: after each, its reply, its prefix, and
    /// whether it has stored the blob.
    fn modelled(blob: &[u8], taken: &[Taken]) -> Vec<serde_json::Value> {
        let steps: Vec<&serde_json::Value> = taken.iter().map(|taken| &taken.step).collect();
        Oracle::rows(
            &serde_json::json!({
                "op": "chunks",
                "blob": blob,
                "steps": steps,
            }),
            "steps",
            taken.len(),
        )
    }

    /// Makes a file older than any sweep's cutoff here, if it exists.
    fn age(path: &Path) {
        if let Ok(file) = OpenOptions::new().write(true).open(path) {
            file.set_modified(SystemTime::UNIX_EPOCH).unwrap();
        }
    }

    /// `receive` takes the prefix receiver's steps, which `Chunks.lean` proves are runs of
    /// its chunked-blob model's (`preach_abs`), so that a stored blob is the one sent. Chunks
    /// arrive in any order, duplicated, corrupt, running past the blob's end or claiming the
    /// wrong length; sweeps remove the partial blob, the stored one, or both; and chunks keep
    /// coming once the blob is stored. After each step the reply, the partial blob and
    /// whether the blob is stored are the model's. Then a sender that resends from the
    /// prefix it was last told finishes within the resends that `prefix_finishes`'s measure
    /// comes to: to the end of a corrupt prefix, and from the start again; and one more for a
    /// sweep it wasn't told of.
    #[hegel::test(profile = "slow-cases", test_cases = 200)]
    fn receive_follows_the_prefix_model(tc: TestCase) {
        let dir = musubi_testutil::tempdir();
        let store = BlobStore::open(dir.path()).unwrap();
        let len = tc.draw(gs::integers::<usize>().max_value(300));
        let blob: Vec<u8> = (0..len).map(|i| (i * 7 % 251) as u8).collect();
        let id = BlobId::of_bytes(&blob);
        let chunk = tc.draw(gs::integers::<usize>().min_value(1).max_value(64));
        let mut taken: Vec<Taken> = vec![];
        let mut told = 0;
        let step = |taken: &mut Vec<Taken>, total: usize, offset: usize, data: &[u8]| {
            let received = store
                .receive(&id, total as u64, offset as u64, data)
                .unwrap();
            taken.push(Taken {
                step: serde_json::json!({"off": offset, "data": data, "total": total}),
                received: Some(received),
                partial: fs::read(store.partial_path(&id)).unwrap_or_default(),
                stored: store.get(&id).is_some(),
            });
            received
        };
        let rounds = tc.draw(gs::integers::<usize>().max_value(40));
        for _ in 0..rounds {
            // An eighth of the steps; Hegel shrinks a boolean to false, the ordinary chunk.
            let sweeps = tc.draw(gs::weighted_booleans(1.0 / 8.0));
            if sweeps {
                // `sweepPartial`, `sweepStored`, or both.
                let partial = tc.draw(gs::booleans());
                let stored = tc.draw(gs::booleans());
                if partial {
                    age(&store.partial_path(&id));
                }
                if stored {
                    age(&store.complete_path(&id));
                }
                store.sweep(SystemTime::UNIX_EPOCH + Duration::from_secs(1));
                taken.push(Taken {
                    step: serde_json::json!({"sweep": {"partial": partial, "stored": stored}}),
                    received: None,
                    partial: fs::read(store.partial_path(&id)).unwrap_or_default(),
                    stored: store.get(&id).is_some(),
                });
                continue;
            }
            // `send` or `inject`, then `recv`.
            let offset = tc.draw(gs::integers::<usize>().max_value(len + 1));
            let size = tc.draw(gs::integers::<usize>().max_value(chunk));
            let end = (offset + size).min(len);
            let mut data = blob[offset.min(len)..end.max(offset.min(len))].to_vec();
            // Honest eight times in ten, a flipped bit and an extra byte one in ten each, and
            // honest listed first, where a failure shrinks to.
            let mut damages = vec![DataDamage::Honest; 8];
            damages.push(if data.is_empty() {
                DataDamage::Honest
            } else {
                DataDamage::Flipped
            });
            damages.push(DataDamage::Extra);
            let damage = tc.draw(gs::sampled_from(damages));
            match damage {
                DataDamage::Honest => {}
                DataDamage::Flipped => data[0] ^= 1,
                DataDamage::Extra => data.push(0),
            }
            let mut claims = vec![TotalClaim::Honest; 8];
            claims.extend([TotalClaim::OneShort, TotalClaim::OneLong]);
            let claim = tc.draw(gs::sampled_from(claims));
            let total = match claim {
                TotalClaim::Honest => len,
                TotalClaim::OneShort => len.saturating_sub(1),
                TotalClaim::OneLong => len + 1,
            };
            if let Received::Prefix(have) = step(&mut taken, total, offset, &data) {
                told = usize::try_from(have).unwrap();
            }
        }
        let resends = 2 * len.div_ceil(chunk).max(1) + 1;
        let mut finished = false;
        for _ in 0..resends {
            let from = told.min(len);
            let end = (told + chunk).min(len);
            match step(&mut taken, len, told, &blob[from..end.max(from)]) {
                Received::Complete => {
                    finished = true;
                    break;
                }
                Received::Prefix(have) => told = usize::try_from(have).unwrap(),
            }
        }
        let modelled = modelled(&blob, &taken);
        for (at, (taken, model)) in taken.iter().zip(&modelled).enumerate() {
            let received = taken.received.map(|received| match received {
                Received::Prefix(have) => serde_json::json!(have),
                Received::Complete => serde_json::Value::Null,
            });
            assert_eq!(
                received.as_ref(),
                model.get("received"),
                "step {at}: {}",
                taken.step
            );
            assert_eq!(serde_json::json!(taken.partial), model["pre"], "step {at}");
            assert_eq!(taken.stored, model["stored"], "step {at}");
        }
        assert!(finished, "transfer did not finish in {resends} resends");
        assert_eq!(store.read(&id, 0, len + 1).unwrap(), (len as u64, blob));
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    /// A chunk extends the prefix exactly where the prefix ends, with at least one byte, for
    /// any prefix, offset and length, however large or hostile.
    #[kani::proof]
    fn a_chunk_extends_the_prefix_where_it_ends() {
        let (have, offset, len): (u64, u64, usize) = kani::any();
        match new_from(have, offset, len) {
            Some(skip) => {
                assert!(skip < len);
                assert_eq!(offset + skip as u64, have);
            }
            None => assert!(offset > have || offset.saturating_add(len as u64) <= have),
        }
    }
}
