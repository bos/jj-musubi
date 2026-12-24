//! Bounded checks of the production push handler, not a second implementation of it.
//!
//! See docs/internals/bounded-verification.md for the adapter contract, bounds and limits.

use std::cell::Cell;

use crate::hub::CasOutcome;
use crate::hub::HandledBy;
use crate::hub::HubStorage;
use crate::hub::Push;
use crate::hub::PushCheck;
use crate::message::Head;
use crate::message::HeadKind;
use crate::message::OpEntry;
use crate::message::Reply;

/// Root 0, operation 1 (parent 0), operation 2 (parent 0 or 1), operation 3 (parent 1).
/// Each nonroot operation needs its own object. Bit i-1 represents operation or object i.
struct Storage {
    child: bool,
    ops: u8,
    objects: u8,
    head: u8,
    seq: u64,
    faults: bool,
    /// Operation mask for batches completed before a missing base in the [2, 3] bundle.
    delta_prefix: Option<u8>,
    may_walk: Cell<bool>,
}

impl Storage {
    fn fail(&self) -> bool {
        self.faults && kani::any()
    }

    fn closed(&self, op: u8) -> bool {
        let required = match op {
            0 => 0,
            1 => 1,
            2 if self.child => 3,
            2 => 2,
            3 => 5,
            _ => unreachable!("operation outside 0..=3"),
        };
        self.ops & required == required && self.objects & required == required
    }

    fn descends_from(&self, ancestor: u8, op: u8) -> bool {
        ancestor == 0 || ancestor == op || (ancestor == 1 && (op == 3 || (op == 2 && self.child)))
    }

    /// An import can leave any subset of the offered items on error, including all of
    /// them. Success stores everything offered. It never removes stored content.
    fn import(&self, offered: u8) -> (u8, Result<(), ()>) {
        if self.fail() {
            (offered & kani::any::<u8>(), Err(()))
        } else {
            (offered, Ok(()))
        }
    }
}

impl HubStorage for Storage {
    type Checked = u8;
    type Op = u8;
    type Attachment = u8;
    type Error = ();

    fn head(&self) -> Head<u8> {
        Head {
            seq: self.seq,
            head: self.head,
        }
    }

    fn set_head(&mut self, seq: u64, head: u8) -> Result<(), ()> {
        if self.fail() {
            return Err(());
        }
        // These are caller obligations, not assumptions that discard failing paths.
        assert_eq!(seq, self.seq + 1);
        assert!(self.closed(head));
        assert!(self.descends_from(self.head, head));
        self.seq = seq;
        self.head = head;
        Ok(())
    }

    fn store_ops(&mut self, ops: &[u8], attachment: &u8) -> Result<(), ()> {
        assert_eq!(
            ops,
            match attachment {
                2 => &[2][..],
                3 => &[1, 2][..],
                4 => &[3][..],
                6 => &[2, 3][..],
                _ => unreachable!(),
            }
        );
        if let Some(prefix) = self.delta_prefix {
            // HubAdapter turns MissingDeltaBase into success before checking the IDs.
            assert_eq!(*attachment, 6);
            assert!(prefix == 0 || prefix == 2);
            self.ops |= prefix;
            return Ok(());
        }
        let (stored, result) = self.import(*attachment);
        self.ops |= stored;
        result
    }

    fn store_objects(&mut self, _: &[u8], attachment: &u8) -> Result<(), ()> {
        let (stored, result) = self.import(*attachment);
        self.objects |= stored;
        result
    }

    fn check_push(&self, op: &u8) -> Result<PushCheck<u8>, ()> {
        assert!(self.may_walk.replace(false), "unnecessary closure walk");
        if self.fail() {
            Err(())
        } else if !self.closed(*op) {
            Ok(PushCheck::Incomplete)
        } else if self.descends_from(self.head, *op) {
            Ok(PushCheck::Extends(*op))
        } else {
            Ok(PushCheck::Divergent)
        }
    }

    fn ops_since(&self, _: &u8, _: &u8) -> Result<(Vec<OpEntry<u8>>, u8), ()> {
        unreachable!("push does not fetch operations")
    }

    fn objects_for(&self, _: &[u8], _: &u8, _: &u8) -> Result<u8, ()> {
        unreachable!("push does not fetch objects")
    }
}

fn attempt(storage: &mut Storage, expected: u8, objects: u8) {
    let before = storage.head();
    // At most one closure walk. A stale push or a replay needs none.
    storage
        .may_walk
        .set(before.head == expected && before.head != 2);
    let prior = storage.objects;
    let offered = prior | objects;
    let result: Result<(CasOutcome, HandledBy<Storage>), ()> = Push {
        ops: &[1, 2],
        ops_attachment: &3,
        objects: &objects,
        expected: &expected,
        new: &2,
    }
    .answer(storage);

    kani::cover!(
        result.is_err() && before.head == 1 && storage.objects != prior,
        "an error retains a newly uploaded object before acceptance"
    );
    assert!(storage.closed(storage.head));
    assert!(storage.descends_from(before.head, storage.head));
    // The only possible transition is 1 -> 2, once, even after an error or a replay.
    assert_eq!(
        storage.seq,
        before.seq + u64::from(storage.head != before.head)
    );
    assert!(storage.head == 1 || storage.head == 2);
    let Ok((outcome, handled)) = result else {
        assert!(storage.faults);
        assert_eq!(storage.head(), before);
        return;
    };
    kani::cover!(outcome == CasOutcome::Incomplete, "an incomplete upload");
    // Either rejection alone can conceal an assumption excluding the other.
    kani::cover!(
        outcome == CasOutcome::Rejected && before.head != expected,
        "a stale push"
    );
    kani::cover!(
        outcome == CasOutcome::Rejected && before.head == expected,
        "a matching push of a sibling"
    );
    kani::cover!(outcome == CasOutcome::Accepted, "a new acceptance");
    kani::cover!(outcome == CasOutcome::Idempotent, "an idempotent retry");
    let Reply::Head { kind, seq, head } = handled.reply else {
        panic!("a push is answered with a head");
    };
    assert_eq!(Head { seq, head }, storage.head());
    // The finite graph decides the answer from the inputs, independently of check_push.
    let answer = match (before.head, expected, offered, storage.child) {
        (2, ..) => (CasOutcome::Idempotent, HeadKind::Accepted),
        (1, 1, 1, _) => (CasOutcome::Incomplete, HeadKind::Incomplete),
        (1, 1, 3, true) => (CasOutcome::Accepted, HeadKind::Accepted),
        _ => (CasOutcome::Rejected, HeadKind::Rejected),
    };
    assert_eq!((outcome, kind), answer);
    if outcome == CasOutcome::Accepted {
        assert_eq!(head, 2);
        assert_eq!(handled.publish, Some(Head { seq, head }));
    } else {
        assert_eq!(storage.head(), before);
        assert!(handled.publish.is_none());
    }
}

/// Two possibly failing attempts, a complete fault-free retry, and its replay. Every
/// fallible call chooses independently; incomplete objects, stale expected heads and a
/// sibling rather than a descendant are also checked.
#[kani::proof]
#[kani::unwind(4)]
fn push_storage_retries() {
    let seq: u64 = kani::any();
    kani::assume(seq > 0 && seq < u64::MAX);
    let mut storage = Storage {
        child: kani::any(),
        ops: 1,
        objects: 1,
        head: 1,
        seq,
        delta_prefix: None,
        faults: true,
        may_walk: Cell::new(false),
    };
    let expected = if kani::any() { 0 } else { 1 };
    let objects = kani::any::<u8>() & 3;
    for _ in 0..2 {
        attempt(&mut storage, expected, objects);
    }
    storage.faults = false;
    attempt(&mut storage, expected, 3);
    // With a matching expected head and a descendant, one complete retry suffices.
    assert_eq!(storage.head == 2, storage.child && expected == 1);
    assert_eq!(storage.seq, seq + u64::from(storage.head == 2));
    let accepted = storage.head();
    attempt(&mut storage, expected, 3);
    assert_eq!(storage.head(), accepted);
}

/// A missing delta base can leave a useful prefix but no proposed operation. Another
/// client may advance the head before the original client retries with a complete view.
#[kani::proof]
#[kani::unwind(4)]
fn delta_retry_after_competing_push() {
    let seq: u64 = kani::any();
    kani::assume(seq > 0 && seq < u64::MAX);
    // A stale client expects a head this hub lacks, outside its graph.
    let expected = if kani::any() { 4 } else { 1 };
    let prefix = if kani::any() { 2 } else { 0 };
    let mut storage = Storage {
        child: true,
        ops: 1,
        objects: 1,
        head: 1,
        seq,
        faults: false,
        delta_prefix: Some(prefix),
        may_walk: Cell::new(false),
    };
    let mut push = |ops: &[u8],
                    attachment: u8,
                    objects: u8,
                    expected: u8,
                    new: u8,
                    (outcome, kind): (CasOutcome, HeadKind),
                    wanted: Head<u8>| {
        let before = storage.head();
        storage
            .may_walk
            .set(before.head == expected && new != before.head);
        let (answer, handled) = Push {
            ops,
            ops_attachment: &attachment,
            objects: &objects,
            expected: &expected,
            new: &new,
        }
        .answer(&mut storage)
        .unwrap();
        storage.delta_prefix = None;
        assert_eq!(storage.objects, 7);
        assert_eq!(answer, outcome);
        assert_eq!(storage.head(), wanted);
        assert_eq!(
            handled.reply,
            Reply::Head {
                kind,
                seq: wanted.seq,
                head: wanted.head
            }
        );
        assert_eq!(
            handled.publish,
            (outcome == CasOutcome::Accepted).then_some(wanted)
        );
        (storage.ops, answer)
    };
    let first = if expected == 1 {
        (CasOutcome::Incomplete, HeadKind::Incomplete)
    } else {
        (CasOutcome::Rejected, HeadKind::Rejected)
    };
    let (retained, outcome) = push(&[2, 3], 6, 6, expected, 3, first, Head { seq, head: 1 });
    assert_eq!(retained, 1 | prefix);
    kani::cover!(
        retained == 3 && outcome == CasOutcome::Rejected,
        "a stale push retains an earlier operation"
    );
    kani::cover!(
        retained == 3 && outcome == CasOutcome::Incomplete,
        "an incomplete push retains an earlier operation"
    );
    // Both clients now expect the actual head from the first reply.
    let compete: bool = kani::any();
    let winner = Head {
        seq: seq + 1,
        head: if compete { 2 } else { 3 },
    };
    if compete {
        push(
            &[2],
            2,
            2,
            1,
            2,
            (CasOutcome::Accepted, HeadKind::Accepted),
            winner,
        );
    }
    let (answer, kind) = if compete {
        (CasOutcome::Rejected, HeadKind::Rejected)
    } else {
        (CasOutcome::Accepted, HeadKind::Accepted)
    };
    push(&[3], 4, 4, 1, 3, (answer, kind), winner);
    kani::cover!(compete, "a competing writer wins before the retry");
    kani::cover!(!compete, "the complete retry wins");
    let replay = if compete {
        CasOutcome::Rejected
    } else {
        CasOutcome::Idempotent
    };
    push(&[3], 4, 4, 1, 3, (replay, kind), winner);
}
