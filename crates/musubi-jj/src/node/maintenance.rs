//! Idle maintenance observes a merged head and refreshes it as soon as it changes.

use std::sync::Arc;
use std::time::Duration;
use std::time::SystemTime;

use jj_lib::repo::ReadonlyRepo;
use jj_lib::transaction::Transaction;

use super::NodeError;
use super::NodeRepo;
use super::configured_machine_name;
use crate::canonical::Work;
use crate::op_id::CanonicalOp;
use crate::op_id::LocalOp;
use crate::presence::Presence;

pub(super) struct MergedHead {
    pub repo: Arc<ReadonlyRepo>,
    pub canonical: CanonicalOp,
    pub presence: Arc<Presence<Work>>,
}

impl MergedHead {
    fn current(&self, node: &NodeRepo) -> Result<bool, NodeError> {
        Ok(matches!(node.local_heads()?.as_slice(), [id] if &id.0 == self.repo.op_id()))
    }

    pub fn transaction(&self) -> Transaction {
        tracing::trace!(name: "transaction", target: "musubi::work", "starting transaction");
        self.repo.start_transaction()
    }
}

impl NodeRepo {
    pub(super) fn merged_head(&mut self) -> Result<MergedHead, NodeError> {
        // This path also exports bookmarks moved by a colocated merge.
        let repo = self.merged_repo()?;
        let canonical = self.canonicalize(&LocalOp(repo.op_id().clone()))?;
        let presence = self.presence(&canonical)?;
        Ok(MergedHead {
            repo,
            canonical,
            presence,
        })
    }

    /// Run every check in order, preserving separate operations. A jj command can
    /// change the heads even between two checks that themselves write nothing.
    pub fn maintain(
        &mut self,
        idle_head: &CanonicalOp,
        now: impl FnOnce() -> SystemTime,
        stagger: Duration,
    ) -> Result<bool, NodeError> {
        self.refuse_slashed_workspaces()?;
        let mut head = match self.prepared.take() {
            Some(head) if head.current(self)? => head,
            _ => self.merged_head()?,
        };
        // A native command can also arrive between the policy's idle decision
        // and our first observation. Let the policy see that work first.
        if head.canonical != *idle_head {
            return Ok(true);
        }
        let now = now();
        let mut changed = false;
        type Check = fn(&NodeRepo, &MergedHead) -> Result<bool, NodeError>;
        let checks: [Check; 4] = [
            Self::show_at,
            |node, head| Ok(!node.replace_at(head, false)?.is_empty()),
            |node, head| match configured_machine_name(node.loader.settings().config()) {
                Some(name) => node.record_name_at(head, name),
                None => Ok(false),
            },
            |node, head| node.record_forget_after_at(head, node.configured_forget_after()?),
        ];
        for check in checks {
            if check(self, &head)? {
                changed = true;
                head = self.merged_head()?;
            } else if !head.current(self)? {
                // A concurrent command moved the head. Have the policy check
                // the new history before doing anything else to it.
                return Ok(true);
            }
        }
        Ok(!self.expire_at(&head, now, stagger)?.is_empty() || changed)
    }
}
