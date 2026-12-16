//! Whether a hub has the memory for a full repack, so that a large repository on a small
//! machine isn't packed into swap. A full `git repack` holds a record of every object, which
//! for a repository the size of Firefox's is several gigabytes.

use std::collections::BTreeSet;
use std::path::Path;
use std::path::PathBuf;
use std::sync::Mutex;

/// What a full repack that writes a bitmap index holds for each object: the peak anonymous
/// memory of `git pack-objects` on a repository of 3.65M objects was 1.1 GiB, 319 bytes each,
/// rounded up. Reading the packs it reuses costs more address space but only page cache, which
/// the kernel gives back.
const REPACK_BYTES_PER_OBJECT: u64 = 350;

/// Whether a full repack of a repository of `objects` objects fits in `room` bytes. Where
/// `room` is unknown, it does: a machine that can't be asked is given the benefit of the doubt.
fn enough(objects: u64, room: Option<u64>) -> bool {
    room.is_none_or(|room| objects.saturating_mul(REPACK_BYTES_PER_OBJECT) <= room)
}

/// One cgroup's share of [`room`]: its limit, if it has one, and what its processes hold that
/// the kernel can't reclaim by dropping cached file pages.
#[cfg_attr(
    not(target_os = "linux"),
    allow(dead_code, reason = "Linux, and tests")
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Level {
    limit: Option<u64>,
    anon: u64,
}

/// What a process here can use without swapping: the least of `available`, the machine's own
/// estimate, and what is left under the limit of each cgroup from the process's up.
#[cfg_attr(
    not(target_os = "linux"),
    allow(dead_code, reason = "Linux, and tests")
)]
fn room(available: Option<u64>, levels: &[Level]) -> Option<u64> {
    levels
        .iter()
        .filter_map(|level| level.limit.map(|limit| limit.saturating_sub(level.anon)))
        .chain(available)
        .min()
}

/// `MemAvailable` in `/proc/meminfo`'s text, in bytes.
#[cfg_attr(
    not(target_os = "linux"),
    allow(dead_code, reason = "Linux, and tests")
)]
fn parse_available(meminfo: &str) -> Option<u64> {
    let kib: u64 = meminfo
        .lines()
        .find_map(|line| line.strip_prefix("MemAvailable:"))?
        .trim()
        .strip_suffix("kB")?
        .trim()
        .parse()
        .ok()?;
    kib.checked_mul(1024)
}

/// A cgroup's `memory.max`, in bytes: `None` for "max", which is no limit.
#[cfg_attr(
    not(target_os = "linux"),
    allow(dead_code, reason = "Linux, and tests")
)]
fn parse_limit(memory_max: &str) -> Option<u64> {
    memory_max.trim().parse().ok()
}

/// The `anon` line of a cgroup's `memory.stat`, in bytes.
#[cfg_attr(
    not(target_os = "linux"),
    allow(dead_code, reason = "Linux, and tests")
)]
fn parse_anon(memory_stat: &str) -> Option<u64> {
    memory_stat
        .lines()
        .find_map(|line| line.strip_prefix("anon "))?
        .trim()
        .parse()
        .ok()
}

/// A process's cgroup (v2) in `/proc/<pid>/cgroup`'s text, relative to the cgroup file system's
/// root. cgroup v1, which lists many, has none.
#[cfg_attr(
    not(target_os = "linux"),
    allow(dead_code, reason = "Linux, and tests")
)]
fn parse_cgroup(proc_cgroup: &str) -> Option<&str> {
    proc_cgroup
        .lines()
        .find_map(|line| line.strip_prefix("0::"))
        .map(|path| path.trim().trim_start_matches('/'))
}

/// What a process here can use without swapping, where the machine says: from `/proc/meminfo`
/// and the memory limits of the process's cgroups. Elsewhere, and where neither can be read,
/// it can't be told. macOS compresses memory and swaps without the stalls of Linux's, and has
/// no cheap measure of what is free.
#[cfg(target_os = "linux")]
fn room_now() -> Option<u64> {
    use std::fs;

    let available = fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|text| parse_available(&text));
    let root = Path::new("/sys/fs/cgroup");
    let own = fs::read_to_string("/proc/self/cgroup").ok();
    let mut levels = vec![];
    let mut dir = own
        .as_deref()
        .and_then(parse_cgroup)
        .map(|path| root.join(path));
    while let Some(current) = dir {
        let read = |name: &str| fs::read_to_string(current.join(name)).ok();
        levels.push(Level {
            limit: read("memory.max").and_then(|text| parse_limit(&text)),
            anon: read("memory.stat")
                .and_then(|text| parse_anon(&text))
                .unwrap_or(0),
        });
        dir = (current != root)
            .then(|| current.parent().map(Path::to_owned))
            .flatten();
    }
    room(available, &levels)
}

#[cfg(not(target_os = "linux"))]
fn room_now() -> Option<u64> {
    None
}

/// Repositories that [`repack_fits`] last found no room to repack, so that it says so once
/// while that holds, not at each try.
static SKIPPED: Mutex<BTreeSet<PathBuf>> = Mutex::new(BTreeSet::new());

/// Whether to say that `repo` was skipped: when it is now, and wasn't at the last try.
fn newly_skipped(skipped: &mut BTreeSet<PathBuf>, repo: &Path, fits: bool) -> bool {
    if fits {
        skipped.remove(repo);
        false
    } else {
        skipped.insert(repo.to_owned())
    }
}

/// Whether the machine has the memory for a full repack of `repo`, which holds `objects`
/// objects. If not, says so in the log, once until it does, and the caller leaves the repack
/// for a later try: the hub works without it, and serves clones more slowly. With `running`, a
/// gc is under way already, which is what takes the memory: the shortfall goes unsaid.
pub fn repack_fits(repo: &Path, objects: u64, running: bool) -> bool {
    let room = room_now();
    let fits = enough(objects, room);
    let say = (fits || !running) && {
        let mut skipped = SKIPPED
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        newly_skipped(&mut skipped, repo, fits)
    };
    if say {
        tracing::warn!(
            "not repacking {}: its {objects} objects need about {} MiB of memory and {} MiB is \
             available. Clones of its whole history are slower until the machine has more; the \
             hub tries again later",
            repo.display(),
            objects.saturating_mul(REPACK_BYTES_PER_OBJECT) >> 20,
            room.unwrap_or(0) >> 20,
        );
    }
    fits
}

#[cfg(test)]
mod tests {
    use super::*;

    const GIB: u64 = 1 << 30;

    #[test]
    fn a_repack_needs_350_bytes_an_object() {
        // Firefox's 12.7M objects want 4.4 GB: more than a 4 GiB machine has.
        assert!(!enough(12_700_000, Some(4 * GIB)));
        assert!(enough(12_700_000, Some(5 * GIB)));
        assert!(enough(1_000, Some(1_000 * REPACK_BYTES_PER_OBJECT)));
        assert!(!enough(1_000, Some(1_000 * REPACK_BYTES_PER_OBJECT - 1)));
        // Not knowing, it goes ahead; so does a repository of nothing.
        assert!(enough(u64::MAX, None));
        assert!(enough(0, Some(0)));
        // An absurd count doesn't wrap around to a small need.
        assert!(!enough(u64::MAX, Some(u64::MAX - 1)));
    }

    #[test]
    fn room_is_the_least_of_the_machine_and_each_cgroup() {
        let level = |limit, anon| Level { limit, anon };
        assert_eq!(room(None, &[]), None);
        assert_eq!(room(Some(8 * GIB), &[]), Some(8 * GIB));
        // Cgroups without a limit add nothing.
        assert_eq!(
            room(Some(8 * GIB), &[level(None, GIB), level(None, 0)]),
            Some(8 * GIB)
        );
        // A limit leaves room under it, less what is held.
        assert_eq!(
            room(Some(8 * GIB), &[level(Some(4 * GIB), GIB)]),
            Some(3 * GIB)
        );
        // Any cgroup up the tree can be the tightest, and the machine can be.
        let tree = [
            level(Some(6 * GIB), 0),
            level(Some(2 * GIB), 0),
            level(None, 0),
        ];
        assert_eq!(room(Some(8 * GIB), &tree), Some(2 * GIB));
        assert_eq!(room(Some(GIB), &tree), Some(GIB));
        // Where the machine can't say, the cgroups can.
        assert_eq!(room(None, &tree), Some(2 * GIB));
        // Holding more than the limit leaves none.
        assert_eq!(room(None, &[level(Some(GIB), 2 * GIB)]), Some(0));
    }

    #[test]
    fn what_the_kernel_says_is_read() {
        let meminfo = "MemTotal:       32100000 kB\nMemFree:          100000 kB\n\
                       MemAvailable:    4194304 kB\nBuffers:           1000 kB\n";
        assert_eq!(parse_available(meminfo), Some(4 * GIB));
        assert_eq!(parse_available("MemTotal: 1 kB\n"), None);
        assert_eq!(parse_available("MemAvailable: lots kB\n"), None);

        assert_eq!(parse_limit("4294967296\n"), Some(4 * GIB));
        assert_eq!(parse_limit("max\n"), None);
        assert_eq!(parse_limit(""), None);

        let stat = "anon 1073741824\nfile 2147483648\nfile_mapped 1\nanon_thp 0\n";
        assert_eq!(parse_anon(stat), Some(GIB));
        assert_eq!(parse_anon("file 1\n"), None);

        assert_eq!(
            parse_cgroup("0::/user.slice/user-1000.slice/app.slice/hub.service\n"),
            Some("user.slice/user-1000.slice/app.slice/hub.service")
        );
        assert_eq!(parse_cgroup("0::/\n"), Some(""));
        // cgroup v1 lists controllers, and has no unified hierarchy to ask.
        assert_eq!(
            parse_cgroup("12:memory:/user\n1:name=systemd:/user\n"),
            None
        );
    }

    #[test]
    fn a_skipped_repository_is_reported_once_until_it_fits() {
        let mut skipped = BTreeSet::new();
        let (a, b) = (Path::new("/hub/a"), Path::new("/hub/b"));
        assert!(!newly_skipped(&mut skipped, a, true));
        assert!(newly_skipped(&mut skipped, a, false));
        assert!(!newly_skipped(&mut skipped, a, false));
        // Another repository is its own.
        assert!(newly_skipped(&mut skipped, b, false));
        // Once it fits, a later shortage is news again.
        assert!(!newly_skipped(&mut skipped, a, true));
        assert!(newly_skipped(&mut skipped, a, false));
        assert!(!newly_skipped(&mut skipped, b, false));
    }
}
