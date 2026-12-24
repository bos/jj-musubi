# Bounded verification of storage retries

Two [Kani harnesses](../../crates/musubi-core/src/storage_proofs.rs), `push_storage_retries`
and `delta_retry_after_competing_push`, check the production `hub::Push::answer` against a
small nondeterministic `HubStorage`. They supplement the Lean models and their conformance
tests, the storage-call fault tests, fuzzing and the end-to-end search. They do not establish
unbounded implementation refinement or asynchronous liveness.

## What this adds

Where the [storage-error tests](conformance.md#storage-errors) inject individual errors in
generated histories, Kani exhausts the choices below through the Rust handler, including
independent faults on consecutive attempts. It checks these properties on each attempt.

- The hub's head is closed and descends from its previous head.
- Its sequence advances exactly once for a new head, even across retries.
- An error leaves the logical `(seq, head)` unchanged; imported content may remain.
- Each reply reports the actual head and sequence. The old head, expected head, available
  objects and graph determine both the outcome and the reply kind. In particular, a matching
  push missing an object gets `Incomplete`. Calling it `Rejected` could trigger endless retries.
- Only a newly accepted head is published, with matching contents.
- The handler calls `check_push` at most once, and never on a stale expectation or a replay
  of an accepted head. This bounds requests for closure checks. The work inside the real
  adapter and the cost of importing the upload are outside the bound.
- Once failures stop and the upload is complete, a matching push of a descendant is accepted;
  a stale expectation or sibling is rejected unless the requested head is already current.
  Replaying an accepted push changes no head or sequence.

For the first harness, six `kani::cover!` checks require an error retaining a newly uploaded
object, an incomplete upload, a stale rejection, a sibling rejection with a matching expectation,
a new acceptance and an idempotent retry to be reachable. The nightly job requires all six and
the four goals of the second harness. Kani 0.68.0 exits successfully even when a goal is
unreachable, so the job checks both summaries.

These are bounded safety and retry-completion checks, not a fairness claim about whether a
driver sends that retry. [Asynchronous liveness](conformance.md#liveness) has separate
source contracts and environmental assumptions.

## Bounds and adapter assumptions

The first harness has exactly three operations: root `0`, operation `1` with parent `0`, and
operation `2` with parent either `0` or `1`. Each nonroot operation requires one distinct
object. Initially the closed head is `1`, with only its operation and object stored. Both
harnesses start with any positive `u64` sequence below its maximum, independent of the head
label. This abstracts a prefix of history and leaves room for the one possible advance.
There are no other writers during or between calls in the first harness.

Every push in the first harness announces operations `[1, 2]` and carries both in its
attachment, with standalone views. The requested head is `2` and the expected head is either
`0` (stale) or `1`. The first two attempts resend the same upload, whose object attachment is
any subset of the two objects. Each fallible call may independently fail on either attempt.
The third sends all objects with failures disabled. The fourth replays it. There are exactly
four handler calls, no crashes and no other requests. Both harnesses use `#[kani::unwind(4)]`
with unwinding assertions enabled, so insufficient loop expansion fails the check.

The first harness follows these adapter contracts, traced through
[`HubAdapter`](../../crates/musubi-sync/src/hub.rs),
[`HubStore`](../../crates/musubi-hub/src/store.rs),
[`CanonicalStore`](../../crates/musubi-jj/src/canonical.rs) and
[`SimpleStore`](../../crates/musubi-jj/src/objects/simple.rs):

| Boundary | Result and effect |
| --- | --- |
| `store_ops`, `store_objects` | On success, retain everything offered. On error, retain any subset offered, including none or all. Never remove existing content. |
| `check_push` | Reports an incomplete closure, a divergent head, an extension or a read error. |
| `set_head` | Error with the logical head unchanged, or success setting the requested pair. Caller obligations (closed descendant, next sequence) are assertions, never assumptions. |
| `head` | Exact, infallible observation. |
| Fetch-only methods | Unreachable assertions: this harness exercises only pushes. |

`HubAdapter::store_ops` imports operations before checking the announced ids; the harness
always supplies those ids. `CanonicalStore::import_operations` can store earlier batches
before a later batch fails. Simple-backend object import can store earlier objects before a
later error. The subset effects abstract that retained content, allowing any upload order;
they do not claim each backend has every subset outcome. An object upload may succeed while
still missing objects needed by the new head: the hub checks closure separately.

`HubAdapter::store_ops` can also succeed without every operation when a view delta lacks its
base. Requiring standalone views in the first harness means every successful import stored
everything offered. This restricts the operation attachment without filtering out failing
executions. The second harness covers a missing base.

`HubStore::set_head` appends the head log, then installs the ids gathered by `check_push`
without another fallible read. A failed append can leave log effects with the logical
head unchanged. The harness abstracts those effects away, retries against the same
logical adapter, and proves nothing about reopening it, torn files, power loss, or recovery.
It adds no hub durability requirement.

The graph, storage contents and closure/ancestry queries are the harness's trusted finite
abstraction. The production adapters, bundle validation, content hashes, real object graphs,
sequence exhaustion, other requests and longer histories are outside this check. Their
existing tests and proofs remain necessary.

## Missing delta base and competing pushes

`delta_retry_after_competing_push` starts at head 1 and adds two children of 1, operations
2 and 3. The first push announces both in bundle order and proposes 3. A missing delta base
stops import before operation 3. Either no batch finished or a prior batch stored operation 2.
In both cases `HubAdapter::store_ops` returns success before checking the announced IDs.
Both objects must arrive and stay stored through every subsequent call.

- A node unaware that the hub went back can expect a head the hub lacks, represented by ID 4
  outside the graph. The handler must return `Rejected` without a closure check.
- A peer expecting head 1 must get `Incomplete` because operation 3 is absent. This matching
  expectation and the extra operation in the bundle exercise inputs beyond a normal upload.

Both replies must report the unchanged head and sequence. A competing client may then push
2 successfully. A complete retry of 3 expecting 1 must lose to that writer or succeed if it
has no competitor. A replay must leave the winner at the initial sequence plus one. Four
cover goals require a retained prefix with each first reply and both outcomes of the race.
These are serialized calls without other storage errors. The finite adapter abstracts batch
boundaries, delta decoding and the old history.

## Mutation evidence and cost

The measurements from 2026-11-02 and 2026-12-22 apply to earlier versions of
`push_storage_retries`, before the starting sequence became symbolic. They do not cover
`delta_retry_after_competing_push`.

On 2026-11-02, Kani 0.68.0 with CBMC 6.11.0 found no assertion failures in the unmodified
harness, with all five cover properties satisfied. Each of the following changes, applied on
its own, made an assertion fail:

| Mutation in `hub::Push::answer` | Failing assertion |
| --- | --- |
| Replace the incomplete-closure guard with `if false` | `self.closed(head)` at the `set_head` boundary: an incomplete upload can reach acceptance. |
| Replace `if *self.new == head` with `if false` | Accepted reply iff the hub holds the requested head: a retry of an accepted push is wrongly rejected. |
| Remove `storage.set_head(seq + 1, checked)?` | The reply's `(seq, head)` equals storage's: acceptance reports a head it never installed. |
| Replace the same `set_head(...)?` with `let _ = set_head(...)` | The reply's `(seq, head)` equals storage's: a failed head write is wrongly reported as accepted. |

Each mutant changed only the stated production expression or statement in an isolated
scratch copy. The unmodified harness passed, all five cover properties were reached, and each
mutant failed its intended assertion. This checks sensitivity to the core, rather than only
to a broken assertion in the harness.

The success-only `FakeHub` cannot expose an ignored head-write error. Both this bounded
adapter and the [fallible conformance wrappers](conformance.md#storage-errors) can. All five
cover properties still passed for that mutant, so its failure comes from the safety assertion
rather than lost reachability.

On 2026-12-22, with the same tool versions on Linux x86-64, changing only the reply kind for
an incomplete upload to `Rejected` passed the old harness, including all five cover checks.
It failed the new `(outcome, kind)` assertion with all five still reached. Inserting a second
`storage.check_push(self.new)?` before the existing call failed the closure walk bound.
The unmodified handler passed with all five reached in about six seconds of solver time.

### Testing the harness

On 2026-12-23 we tested the harness itself. To repeat these controls in a scratch copy,
run `just kani --harness push_storage_retries` after each change. The other harness
checks publication separately.

Add `kani::assume(expected == 1);` just after choosing `expected` in
`push_storage_retries`. The original five goals all passed with stale rejections excluded.
A matching push of a sibling still reached rejection. Splitting the two rejections made
the same mutation reach only five of six goals. The error goal now also needs the current
call to add an object. An object retained on a previous attempt no longer suffices.

An assertion needs a different control. With the original five goals, changing the
non-advancing reply in `Push::answer` from `publish: None` to `publish: Some(storage.head())`
failed `assert!(handled.publish.is_none())`. Removing that assertion as well let the faulty
handler pass `push_storage_retries`. Both runs reached all five goals. Repeat this pair
when changing the publication check. Coverage alone cannot detect a missing assertion.

## Running and maintaining it

Install Kani as [testing.md](testing.md#kani-proofs) describes, then run from the repository
root:

```sh
just kani --harness push_storage_retries
just kani --harness delta_retry_after_competing_push
just kani
```

Run `just kani` for changes to these proofs or the code they cover. The nightly job runs
it too. Keep unwinding assertions enabled and check that both sets of cover properties hold.
