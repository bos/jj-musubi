//! A node's side of the protocol (docs/internals/protocol.md, "Node").
//!
//! [`NodeCore`] holds the node's volatile protocol state and implements the policy. Its
//! persistent state lives in the [`LocalRepo`]: the jj repository in production, a model of
//! it in tests. Neither performs I/O on the network: [`NodeCore::step`] returns a request to
//! send, and [`NodeCore::handle`] consumes replies.

use std::collections::HashMap;
use std::collections::HashSet;
use std::collections::VecDeque;
use std::fmt::Debug;
use std::hash::Hash;

use crate::message::Head;
use crate::message::HeadKind;
use crate::message::OpEntry;
use crate::message::Reply;
use crate::message::Request;

/// A node's persistent state, in canonical terms.
///
/// Some methods keep state only the jj repository has: what this node pushed and may
/// publish. The core's model leaves them to their default bodies. Tests with real
/// repositories cover what the jj repository does in them: docs/internals/conformance.md,
/// "Snapshot publication", and the rows of docs/internals/races.md on holding a publication.
pub trait LocalRepo {
    type Op: Clone + Ord + Hash + Debug;
    type Attachment;
    type Error;

    /// Nonempty canonical op heads, including newly translated local operations.
    fn heads(&mut self) -> Result<Vec<Self::Op>, Self::Error>;

    /// Whether `op` is present locally, as an original or a realization.
    fn is_local(&self, op: &Self::Op) -> Result<bool, Self::Error>;

    /// Whether `ancestor ∈ anc*(op)`, for local `op`.
    fn is_ancestor(&self, ancestor: &Self::Op, op: &Self::Op) -> Result<bool, Self::Error>;

    /// Has jj merge the op heads, as any `jj` command would.
    fn merge_heads(&mut self) -> Result<(), Self::Error>;

    /// `anc*(head) \ anc*(base)`, ancestors first, for local `head` and `base`.
    fn ops_between(&self, head: &Self::Op, base: &Self::Op) -> Result<Vec<Self::Op>, Self::Error>;

    /// The content of `ops`, for `Push`.
    fn ops_attachment(&self, ops: &[Self::Op]) -> Result<Self::Attachment, Self::Error>;

    /// The objects `ops` require, for `Push`, omitting what the hub has because it holds
    /// `closure(base)`.
    fn objects_attachment(
        &self,
        ops: &[Self::Op],
        base: &Self::Op,
    ) -> Result<Self::Attachment, Self::Error>;

    /// What to tell the hub in `Fetch` about the objects this node has beyond
    /// `closure(accepted_base)`, which the hub leaves out anyway.
    fn fetch_haves(&self) -> Result<Self::Attachment, Self::Error>;

    /// What to tell the hub in `GetObjects` for `ops` about the objects this node has
    /// beyond `closure(accepted_base)`.
    fn objects_request(&self, ops: &[Self::Op]) -> Result<Self::Attachment, Self::Error>;

    /// Stores received operations without realizing them.
    fn stage_ops(
        &mut self,
        ops: &[OpEntry<Self::Op>],
        attachment: &Self::Attachment,
    ) -> Result<(), Self::Error>;

    /// Stores received objects for `for_ops`.
    fn stage_objects(
        &mut self,
        for_ops: &[Self::Op],
        attachment: &Self::Attachment,
    ) -> Result<(), Self::Error>;

    /// For a nonlocal operation, its staged parents, or `None` if it is not staged.
    fn staged_parents(&self, op: &Self::Op) -> Result<Option<Vec<Self::Op>>, Self::Error>;

    /// The operations among `ops` whose objects are not all present, locally or staged.
    /// One question for many operations, since a real repository answers it by running
    /// `git`.
    fn objects_missing(&self, ops: &[Self::Op]) -> Result<Vec<Self::Op>, Self::Error>;

    /// Realizes a staged operation whose parents are local and whose objects are available.
    fn realize(&mut self, op: &Self::Op) -> Result<(), Self::Error>;

    /// Makes a local operation an op head (`heads := max(heads ∪ {op})`). A real repository
    /// may also merge that head set, as `merge_heads` would: model this as advance followed
    /// by an environment merge, not as a sync step that creates a canonical operation.
    fn advance(&mut self, op: &Self::Op) -> Result<(), Self::Error>;

    /// A local operation the hub has accepted, reachable from the op heads, used as the
    /// base of `Fetch` so a node is not sent history it already has. The root operation is
    /// always valid.
    fn accepted_base(&self) -> Result<Self::Op, Self::Error>;

    fn set_accepted_base(&mut self, op: &Self::Op) -> Result<(), Self::Error>;

    /// This node is about to push `head`.
    fn pushing(&mut self, _head: &Self::Op) -> Result<(), Self::Error> {
        Ok(())
    }

    /// Local publication policy, before recording an attempted push or preparing uploads.
    /// A refusal leaves receiving and realization available on the next sync.
    fn permit_publication(
        &mut self,
        _ops: &[Self::Op],
        _base: &Self::Op,
    ) -> Result<(), Self::Error> {
        Ok(())
    }

    /// This node learned that the hub's head is `head`, from a reply to its own request: if
    /// that is what it pushed last, the hub took it, though the base may not have moved to
    /// it yet, so that losing it, as a `jj op abandon` of it would, stops this node as losing
    /// the base would.
    fn learned(&mut self, _head: &Self::Op) -> Result<(), Self::Error> {
        Ok(())
    }
}

/// What [`NodeCore::step`] did.
#[derive(Debug, PartialEq, Eq)]
pub enum Step<O, A> {
    /// Nothing to do until a reply, a notification, or a local change.
    Idle,
    /// Asked jj to merge the op heads.
    Merged,
    Realized(O),
    Advanced(O),
    Send(Request<O, A>),
}

/// What [`NodeCore::handle`] did with a reply.
#[derive(Debug, PartialEq, Eq)]
pub enum Handled<O> {
    /// Adopted a newer `(seq, head)`.
    Learned { kind: HeadKind, seq: u64, head: O },
    /// Took in a `Fetched` reply: adopted its `(seq, head)` if it was newer, and staged its
    /// operations and their objects if they were all in `anc*(known.head)`.
    Fetched {
        learned: Option<Head<O>>,
        staged: Vec<O>,
    },
    /// Staged the objects of an `Objects` reply.
    StagedObjects(Vec<O>),
    /// Ignored: stale, or about another head, or not all reachable from the head it names.
    Ignored,
}

pub struct NodeCore<O> {
    root: O,
    known: Head<O>,
    /// Staged operations to realize, in order: each one's parents are local or earlier,
    /// and its objects are available. Planned by one walk, rather than one per step, for
    /// `known.head`, and dropped with it.
    plan: VecDeque<O>,
}

impl<O: Clone + Ord + Hash + Debug> NodeCore<O> {
    /// A node that has just started: it knows only the root operation.
    pub fn new(root: O) -> Self {
        Self {
            known: Head {
                seq: 0,
                head: root.clone(),
            },
            root,
            plan: VecDeque::new(),
        }
    }

    pub fn known(&self) -> &Head<O> {
        &self.known
    }

    /// What a node sends when it connects, and on every poll: a `Fetch` of the hub's head,
    /// with whatever is new since this node's accepted base.
    pub fn poll<R>(&self, repo: &R) -> Result<Request<O, R::Attachment>, R::Error>
    where
        R: LocalRepo<Op = O>,
    {
        Ok(Request::Fetch {
            base: repo.accepted_base()?,
            haves: repo.fetch_haves()?,
        })
    }

    /// Takes the next policy step (docs/internals/protocol.md, "Policy").
    pub fn step<R>(&mut self, repo: &mut R) -> Result<Step<O, R::Attachment>, R::Error>
    where
        R: LocalRepo<Op = O>,
    {
        let heads = repo.heads()?;
        // Heads are nonempty. A merge or a new reply can invalidate what we'd send,
        // so decide on one request at a time.
        let [head] = heads.as_slice() else {
            repo.merge_heads()?;
            return Ok(Step::Merged);
        };
        let known = &self.known.head;
        if head != known {
            if !self.plan.is_empty() || !repo.is_local(known)? {
                return self.catch_up(repo);
            }
            if !repo.is_ancestor(known, head)? {
                repo.advance(known)?;
                repo.set_accepted_base(known)?;
                return Ok(Step::Advanced(known.clone()));
            }
        }
        self.plan.clear();
        // The hub accepted `known`, and this node has it: fetch from here next time, so
        // that nothing is fetched twice, even when `known` is this node's own push. A
        // restart forgets `known`, so its root says nothing.
        if self.known.seq > 0 && repo.accepted_base()? != *known {
            repo.set_accepted_base(known)?;
        }
        if head == known {
            return Ok(Step::Idle);
        }
        // `known ∈ anc*(head)`: push, uploading what the hub lacks with it.
        Ok(Step::Send(self.push(repo, head)?))
    }

    /// A `Push` of `head`, which descends from `known.head`, uploading what the hub lacks.
    fn push<R>(&self, repo: &mut R, head: &O) -> Result<Request<O, R::Attachment>, R::Error>
    where
        R: LocalRepo<Op = O>,
    {
        let known = self.known.head.clone();
        let ops = repo.ops_between(head, &known)?;
        repo.permit_publication(&ops, &known)?;
        repo.pushing(head)?;
        Ok(Request::Push {
            ops_attachment: repo.ops_attachment(&ops)?,
            objects: repo.objects_attachment(&ops, &known)?,
            ops,
            expected: known,
            new: head.clone(),
        })
    }

    /// Plan a complete batch, parents first. A missing operation calls for Fetch,
    /// which brings objects too. Only ask about objects once we have the whole graph.
    fn catch_up<R>(&mut self, repo: &mut R) -> Result<Step<O, R::Attachment>, R::Error>
    where
        R: LocalRepo<Op = O>,
    {
        if self.plan.is_empty() {
            let mut order = Vec::new();
            let mut seen = HashSet::new();
            let mut stack = vec![(self.known.head.clone(), false)];
            while let Some((op, expanded)) = stack.pop() {
                if expanded {
                    order.push(op);
                } else if seen.insert(op.clone())
                    && (op == self.known.head || !repo.is_local(&op)?)
                {
                    let Some(parents) = repo.staged_parents(&op)? else {
                        return Ok(Step::Send(self.poll(repo)?));
                    };
                    stack.push((op, true));
                    stack.extend(parents.into_iter().map(|parent| (parent, false)));
                }
            }
            let mut missing = repo.objects_missing(&order)?;
            if !missing.is_empty() {
                missing.sort();
                return Ok(Step::Send(Request::GetObjects {
                    haves: repo.objects_request(&missing)?,
                    base: repo.accepted_base()?,
                    for_ops: missing,
                }));
            }
            self.plan = order.into();
        }
        let op = self.plan.pop_front().expect("known head is not local");
        // A failed write may have taken effect. Survey again before relying on it.
        if let Err(error) = repo.realize(&op) {
            self.plan.clear();
            return Err(error);
        }
        Ok(Step::Realized(op))
    }

    pub fn handle<R>(
        &mut self,
        repo: &mut R,
        reply: Reply<O, R::Attachment>,
    ) -> Result<Handled<O>, R::Error>
    where
        R: LocalRepo<Op = O>,
    {
        match reply {
            Reply::Head { kind, seq, head } => {
                if seq > self.known.seq {
                    // First, so that a failure leaves the reply to be taken again.
                    repo.learned(&head)?;
                    self.learn(seq, head.clone());
                    Ok(Handled::Learned { kind, seq, head })
                } else {
                    Ok(Handled::Ignored)
                }
            }
            Reply::Fetched {
                seq,
                head,
                ops,
                ops_attachment,
                objects,
            } => {
                if seq > self.known.seq {
                    repo.learned(&head)?;
                }
                let learned = (seq > self.known.seq).then(|| {
                    self.learn(seq, head.clone());
                    self.known.clone()
                });
                // Stage only operations in `anc*(known.head)`: the guard Locality, and so
                // MergeOwnership, depend on (docs/internals/protocol.md, "Fetch").
                if ops.is_empty() || head != self.known.head || !all_reach(&head, &ops) {
                    return Ok(match learned {
                        Some(Head { seq, head }) => Handled::Learned {
                            kind: HeadKind::Head,
                            seq,
                            head,
                        },
                        None => Handled::Ignored,
                    });
                }
                repo.stage_ops(&ops, &ops_attachment)?;
                let staged: Vec<O> = ops.into_iter().map(|entry| entry.id).collect();
                repo.stage_objects(&staged, &objects)?;
                Ok(Handled::Fetched { learned, staged })
            }
            Reply::Objects {
                for_ops,
                attachment,
            } => {
                repo.stage_objects(&for_ops, &attachment)?;
                Ok(Handled::StagedObjects(for_ops))
            }
        }
    }

    /// Whether `reply`, to this node's own request, says that the hub has gone back: to a
    /// head older than the one this node knows, or to another with the same sequence
    /// number. A hub that keeps what it accepts never does, since it answers a request only
    /// after everything this node learned before sending it, but one that lost heads, as a
    /// power cut can make it, does. Taking such a reply for a stale one would leave the
    /// node deaf to the hub's announcements, and pushing what the hub rejects, again and
    /// again, so [`Self::handle_reply`] restarts first. A notification can be stale, and
    /// never counts.
    pub fn hub_went_back<A>(&self, reply: &Reply<O, A>) -> bool {
        let (seq, head) = match reply {
            Reply::Head {
                kind: HeadKind::Notify,
                ..
            }
            | Reply::Objects { .. } => return false,
            Reply::Head { seq, head, .. } | Reply::Fetched { seq, head, .. } => (*seq, head),
        };
        seq < self.known.seq || (seq == self.known.seq && *head != self.known.head)
    }

    /// Adopts `(seq, head)`. A plan made for the head known before may realize operations
    /// that aren't in `anc*(head)`, if the hub went back, so it goes.
    fn learn(&mut self, seq: u64, head: O) {
        self.known = Head { seq, head };
        self.plan.clear();
    }

    /// Takes a reply to this node's own request, as [`Self::handle`] does, having first
    /// [`restart`](Self::restart)ed if it says the hub went back ([`Self::hub_went_back`]).
    pub fn handle_reply<R>(
        &mut self,
        repo: &mut R,
        reply: Reply<O, R::Attachment>,
    ) -> Result<Handled<O>, R::Error>
    where
        R: LocalRepo<Op = O>,
    {
        if self.hub_went_back(&reply) {
            self.restart();
        }
        self.handle(repo, reply)
    }

    /// Forgets everything volatile, as a restart does.
    pub fn restart(&mut self) {
        *self = Self::new(self.root.clone());
    }
}

/// Whether every entry is reachable from `head` through parents among the entries: the
/// check that keeps operations the hub has not accepted out of `staged`
/// (docs/internals/protocol.md, "Fetch").
fn all_reach<O: Hash + Eq>(head: &O, ops: &[OpEntry<O>]) -> bool {
    let parents: HashMap<&O, &[O]> = ops
        .iter()
        .map(|entry| (&entry.id, entry.parents.as_slice()))
        .collect();
    let mut reached = HashSet::new();
    let mut stack = vec![head];
    while let Some(op) = stack.pop() {
        if let Some(ps) = parents.get(op)
            && reached.insert(op)
        {
            stack.extend(ps.iter());
        }
    }
    reached.len() == parents.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn head(kind: HeadKind, seq: u64, head: u32) -> Reply<u32, ()> {
        Reply::Head { kind, seq, head }
    }

    #[test]
    fn a_reply_older_than_what_the_node_knows_says_the_hub_went_back() {
        let mut core = NodeCore::new(0);
        core.known = Head { seq: 4, head: 40 };
        for kind in [
            HeadKind::Head,
            HeadKind::Accepted,
            HeadKind::Rejected,
            HeadKind::Incomplete,
        ] {
            assert!(core.hub_went_back(&head(kind, 3, 30)), "{kind:?}");
            assert!(core.hub_went_back(&head(kind, 4, 41)), "{kind:?}");
            assert!(!core.hub_went_back(&head(kind, 4, 40)), "{kind:?}");
            assert!(!core.hub_went_back(&head(kind, 5, 50)), "{kind:?}");
        }
        let fetched = |seq, head| Reply::Fetched {
            seq,
            head,
            ops: vec![],
            ops_attachment: (),
            objects: (),
        };
        assert!(core.hub_went_back(&fetched(0, 0)));
        assert!(!core.hub_went_back(&fetched(4, 40)));
        // A notification can be stale, and an `Objects` reply names no head.
        assert!(!core.hub_went_back(&head(HeadKind::Notify, 3, 30)));
        assert!(!core.hub_went_back(&Reply::<u32, ()>::Objects {
            for_ops: vec![],
            attachment: (),
        }));
    }
}
