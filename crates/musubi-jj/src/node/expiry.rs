//! Forgetting copies that go unused (docs/internals/design.md, "Copies that go unused"): each
//! copy records its `musubi.forget-after` in the history, and a daemon forgets a copy whose
//! latest work is older than that.

use std::collections::BTreeMap;
use std::time::Duration;
use std::time::SystemTime;

use jj_lib::config::ConfigFile;
use jj_lib::config::ConfigNamePathBuf;
use jj_lib::config::ConfigSource;
use pollster::FutureExt as _;

use super::MergedHead;
use super::NodeError;
use super::NodeRepo;
use super::musubi_description;
use crate::canonical::Work;
use crate::op_id::CanonicalOp;
use crate::presence::BadForgetAfter;
use crate::presence::FORGET_AFTER_ATTRIBUTE;
use crate::presence::Presence;
use crate::presence::WORK_ATTRIBUTE;
use crate::presence::format_forget_after;
use crate::presence::parse_forget_after;
use crate::workspaces;

/// The jj config key for how long a copy may go unused before a daemon forgets it.
pub const FORGET_AFTER_KEY: &str = "musubi.forget-after";

/// The attribute of an earlier release's fix-up saying when the work it stands for was done,
/// in milliseconds since the epoch: the copy's latest work, which an abandon dropped.
///
/// Compatibility until 2027-02-21: remove this, its read in `NodeRepo::work_time`, the mention
/// of it in `NodeRepo::last_work`, and the test
/// `an_earlier_releases_worked_at_attribute_still_reads`; `work_time` then returns the end of
/// the operation.
const WORKED_AT_ATTRIBUTE: &str = "musubi.worked-at";

/// A copy present in the hive, as `musubi list` shows it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Activity {
    /// The copy's machine key.
    pub key: String,
    /// The machine's name as its workspaces are shown here, or, for this machine, as the hive
    /// names it among the copies present.
    pub name: String,
    /// When it last worked, by the clock of the machine that did.
    pub last_work: SystemTime,
    /// How long it may go unused before a daemon forgets it, as it last recorded; `None`
    /// for never.
    pub forget_after: Option<Duration>,
}

impl NodeRepo {
    /// Opens this copy's local repo config; sync never writes it.
    pub(super) fn repo_config_file(&self) -> Result<Option<ConfigFile>, NodeError> {
        let Some(path) = &self.repo_config else {
            return Ok(None);
        };
        ConfigFile::load_or_empty(ConfigSource::Repo, path)
            .map(Some)
            .map_err(|err| NodeError::Config {
                path: path.clone(),
                message: err.to_string(),
            })
    }

    /// This copy's `musubi.forget-after` as jj's config sets it now, reading its repo config
    /// afresh: `None` for never, as when nothing sets it. A value that isn't one is taken
    /// for never, with a warning.
    pub fn configured_forget_after(&self) -> Result<Option<Duration>, NodeError> {
        let name: ConfigNamePathBuf = FORGET_AFTER_KEY.parse().expect("a valid config name");
        let look_up = |layer: &jj_lib::config::ConfigLayer| match layer.look_up_item(&name) {
            Ok(Some(item)) => Some(item.as_str().map(str::to_owned)),
            _ => None,
        };
        // jj's config as it was when the repository was opened, highest precedence first,
        // but for its repo config, which may have changed since, or been made, as by
        // `musubi join`: that is read afresh, where it ranks.
        let fresh_repo = || -> Result<Option<Option<String>>, NodeError> {
            Ok(self
                .repo_config_file()?
                .and_then(|file| look_up(file.layer())))
        };
        let mut text = None;
        let mut repo_read = false;
        for layer in self.loader.settings().config().layers().iter().rev() {
            if !repo_read && layer.source <= ConfigSource::Repo {
                repo_read = true;
                text = fresh_repo()?;
                if text.is_some() {
                    break;
                }
            }
            if matches!(layer.source, ConfigSource::Repo | ConfigSource::Default) {
                continue;
            }
            text = look_up(layer);
            if text.is_some() {
                break;
            }
        }
        if !repo_read {
            text = fresh_repo()?;
        }
        let Some(text) = text else {
            return Ok(None);
        };
        match text
            .as_deref()
            .map_or(Err(BadForgetAfter::NotADuration), parse_forget_after)
        {
            Ok(after) => Ok(after),
            Err(why) => {
                tracing::warn!("{FORGET_AFTER_KEY} {why}; taking it for never");
                Ok(None)
            }
        }
    }

    /// Records this copy's `musubi.forget-after` in the hive, if it isn't what the copy last
    /// recorded, or, where it has recorded nothing, never: an operation that is this copy's
    /// work, and changes nothing else. Writes nothing while the hive has forgotten the copy:
    /// the record, being work, would bring it back, as `record_name` explains. The copy
    /// records it once its own work brings it back. Returns whether it wrote one.
    pub fn record_forget_after(&mut self) -> Result<bool, NodeError> {
        let configured = self.configured_forget_after()?;
        let head = self.merged_head()?;
        self.record_forget_after_at(&head, configured)
    }

    pub(super) fn record_forget_after_at(
        &self,
        head: &MergedHead,
        configured: Option<Duration>,
    ) -> Result<bool, NodeError> {
        let presence = &head.presence;
        let key = self.machine.key();
        let recorded = presence.forget_after(key) == configured
            && (presence.has_forget_after(key) || configured.is_none());
        if !presence.is_present(key) || recorded {
            return Ok(false);
        }
        let mut tx = head.transaction();
        tx.set_attribute(WORK_ATTRIBUTE.to_owned(), key.to_owned());
        tx.set_attribute(
            FORGET_AFTER_ATTRIBUTE.to_owned(),
            format_forget_after(configured),
        );
        let description = match configured {
            Some(after) => musubi_description(format_args!(
                "forget this copy once unused for {}",
                format_forget_after(Some(after))
            )),
            None => musubi_description("never forget this copy"),
        };
        tx.commit(description).block_on()?;
        Ok(true)
    }

    /// Forgets each copy present in the hive, other than this one, that has gone unused for
    /// longer than its `musubi.forget-after` as of `now`, as `musubi forget` would, and
    /// returns their names. A copy's own `stagger`, up to that long, is added to the time, a
    /// different one on each machine, so that the machines seldom forget the same copy at
    /// once.
    pub fn expire_idle(
        &mut self,
        now: SystemTime,
        stagger: Duration,
    ) -> Result<Vec<String>, NodeError> {
        let head = self.merged_head()?;
        self.expire_at(&head, now, stagger)
    }

    pub(super) fn expire_at(
        &mut self,
        head: &MergedHead,
        now: SystemTime,
        stagger: Duration,
    ) -> Result<Vec<String>, NodeError> {
        let mut due = vec![];
        for key in head.presence.copies().filter(|k| *k != self.machine.key()) {
            let Some(after) = head.presence.forget_after(key) else {
                continue;
            };
            let last = self.last_work(&head.presence, key)?;
            let offset = staggered(self.machine.key(), key, stagger);
            // A duration too long to add to a time is as good as never.
            let at = last
                .checked_add(after)
                .and_then(|time| time.checked_add(offset));
            if at.is_some_and(|at| at <= now) {
                due.push((key, last));
            }
        }
        if due.is_empty() {
            return Ok(vec![]);
        }
        let names = self.shown_names(&head.canonical)?;
        let mut forgotten = vec![];
        for (key, last) in due {
            let name = names
                .get(key)
                .map_or_else(|| head.presence.name(key), String::as_str);
            if self.forget_copy(key, name)? {
                tracing::info!("forgot {name}, unused since {last:?}");
                forgotten.push(name.to_owned());
            }
        }
        Ok(forgotten)
    }

    /// Each copy present in the hive as of this machine's (merged) op head, this one
    /// included if it is: when it last worked, and how long it may go unused.
    pub fn activity(&mut self) -> Result<Vec<Activity>, NodeError> {
        let (canonical, presence) = self.present_copies()?;
        let names = self.shown_names(&canonical)?;
        let mut copies = vec![];
        for key in presence.copies() {
            let name = if key == self.machine.key() {
                self.name_in_hive(&presence)
            } else {
                names
                    .get(key)
                    .cloned()
                    .unwrap_or_else(|| presence.name(key).to_owned())
            };
            copies.push(Activity {
                key: key.to_owned(),
                name,
                last_work: self.last_work(&presence, key)?,
                forget_after: presence.forget_after(key),
            });
        }
        Ok(copies)
    }

    /// When a present copy last worked: the latest end of its latest work's operations, or
    /// when a fix-up an earlier release wrote says that work was done. Work that no operation
    /// stands for, as a stamp an earlier release wrote can name, counts as just done: it is
    /// never a reason to forget a copy.
    fn last_work(&self, presence: &Presence<Work>, copy: &str) -> Result<SystemTime, NodeError> {
        let mut last = SystemTime::UNIX_EPOCH;
        for work in presence.latest(copy).into_iter().flatten() {
            let time = match &work.op {
                Some(op) => {
                    let millis = self.work_time(op)?;
                    SystemTime::UNIX_EPOCH + Duration::from_millis(millis.max(0).unsigned_abs())
                }
                None => SystemTime::now(),
            };
            last = last.max(time);
        }
        Ok(last)
    }

    /// When the work a canonical operation stands for was done, in milliseconds since the
    /// epoch: the end of the operation, or what a fix-up an earlier release wrote recorded.
    fn work_time(&self, op: &CanonicalOp) -> Result<i64, NodeError> {
        tracing::trace!(name: "work_time", target: "musubi::work", "work_time");
        let operation = self.canonical.read_operation(op)?;
        Ok(operation
            .metadata
            .attributes
            .get(WORKED_AT_ATTRIBUTE)
            .and_then(|text| text.parse().ok())
            .unwrap_or(operation.metadata.time.end.timestamp.0))
    }

    /// This machine's name in the hive, as the hive names it among the copies present: its
    /// name, unless another copy present has that name too, as when a copy deleted without
    /// `musubi leave` is cloned again, or one renamed into another's name, and then with part
    /// of its key, `laptop-1a2b`. It is named as the hub names those
    /// with workspaces for `musubi list` (`workspaces::display_names`), so the two differ only
    /// where a copy present has no workspaces. A workspace of this machine's own never makes
    /// it longer, as it can another machine's name here: no machine shows those under a
    /// prefix.
    fn name_in_hive(&self, presence: &Presence<Work>) -> String {
        let own = self.machine.key();
        let mut machines = presence.named();
        machines
            .entry(own.to_owned())
            .or_insert_with(|| presence.name(own).to_owned());
        workspaces::display_names(&machines, |_| false)
            .remove(own)
            .unwrap_or_else(|| presence.name(own).to_owned())
    }

    /// The name of each other present copy, by machine key, even with no workspaces.
    pub(super) fn shown_names(
        &self,
        canonical: &CanonicalOp,
    ) -> Result<BTreeMap<String, String>, NodeError> {
        if canonical == self.canonical.root_operation_id() {
            return Ok(BTreeMap::new());
        }
        let view = self.canonical.read_operation_view(canonical)?;
        let presence = self.presence(canonical)?;
        Ok(self
            .machine_prefixes(canonical, &view)?
            .into_iter()
            .filter(|(key, _)| key != self.machine.key() && presence.is_present(key))
            .collect())
    }
}

/// How much later than its `musubi.forget-after` the machine `own` forgets `copy`: up to
/// `stagger`, and the same each time, from a hash of the two.
fn staggered(own: &str, copy: &str, stagger: Duration) -> Duration {
    let secs = stagger.as_secs();
    if secs == 0 {
        return Duration::ZERO;
    }
    // FNV-1a, which needn't be the same on every machine, only on this one each time.
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in own.bytes().chain([0]).chain(copy.bytes()) {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    Duration::from_secs(hash % secs)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Compatibility until 2027-02-21: remove with `WORKED_AT_ATTRIBUTE`.
    #[test]
    fn an_earlier_releases_worked_at_attribute_still_reads() {
        let env = musubi_testutil::TestEnv::new();
        let repo = env.init_repo("alpha");
        let mut node = NodeRepo::open(&repo.repo_path(), &repo.settings()).unwrap();
        node.create_join_operation("musubi: alpha joins").unwrap();
        let head = node.canonical_heads().unwrap().remove(0);
        let mut operation = node.canonical.read_operation(&head).unwrap();
        let ended = operation.metadata.time.end.timestamp.0;
        assert_eq!(node.work_time(&head).unwrap(), ended);
        for (text, expected) in [("1234", 1234), ("not a time", ended)] {
            operation
                .metadata
                .attributes
                .insert(WORKED_AT_ATTRIBUTE.to_owned(), text.to_owned());
            let written = node.canonical.write_operation(&operation).unwrap();
            assert_eq!(node.work_time(&written).unwrap(), expected, "{text}");
        }
    }

    #[test]
    fn staggering_stays_within_its_bound() {
        let bound = Duration::from_secs(300);
        let a = staggered("alpha#1", "beta#2", bound);
        assert!(a < bound);
        assert_eq!(a, staggered("alpha#1", "beta#2", bound));
        assert_eq!(
            staggered("alpha#1", "beta#2", Duration::ZERO),
            Duration::ZERO
        );
    }
}
