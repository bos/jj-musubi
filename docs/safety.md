# How jj-musubi keeps your work safe

You can pick up work on another machine without changing the files open in your editor.
Each machine keeps its own repo. A background process, the daemon, sends work that jj has
recorded to a hub that passes it on to your other machines.

## What changes on your machine

Sync updates the repo, including commits, bookmarks, Git refs and jj's record of what each
workspace has checked out. A rewrite can move that record while your files stay put. If jj
reports a stale working copy, [update it when you're ready](guides/working-across-machines.md).
Concurrent edits can leave conflicts or two versions of a change.

Only edits that jj records in a snapshot can travel. Optional
[background snapshots](guides/working-across-machines.md#record-saves-automatically)
read checked-out files and leave them in place. A mistaken restore or a snapshot of the
wrong files can spread to every copy. Keep separate backups.

Run `musubi daemon stop` to pause background syncing on this machine. Work already sent or
received stays put. [Leaving](guides/manage.md#pause-syncing-or-leave) normally tries a
final sync.

## How jj-musubi is tested and verified

### Can a lost reply lose work or apply it twice?

Suppose the hub accepts a push and crashes before the sender gets the reply. If the hub
keeps its history, retrying the same push must leave the accepted work in place. If it
lost history, the sender needs to discover that and send the missing work again.

* **Protocol proofs.** Lean checks a model in which messages can disappear, arrive late or
  arrive many times. The hub must have the operations and objects its head needs. While
  accepted history only grows, every later head includes the earlier work and no two
  merges have the same set of parent operations. Different merges can rebase the same
  commit. Rebuilding the hub can even allow the same parents to merge again.
* **Production handler.** Kani checks the Rust code that answers pushes on a
  [three-operation history](internals/bounded-verification.md). Two attempts can fail
  partway through storage, followed by a complete retry and a replay. The check distinguishes
  stale pushes from incomplete ones and checks the reply against what the hub stored.
* **Running code.** Tests interrupt writes and check what survived before retrying.
  One test crashes a hub worker after acceptance. The next fetch must recover the accepted
  work and the hub must keep serving another repo.

The hub makes no promise to survive a power cut. The recovery model assumes an intact earlier
history or an empty replacement hub. Work missing from every copy is beyond its reach.

### Can machines agree on the wrong result?

Yes. Agreement alone would miss a change dropped everywhere. The
[generated search](internals/testing.md#generated-end-to-end-tests) runs jj and Git in real
repos. It checks completed histories against a separate repo using jj's merges and checks
that the shared history can still be read after removing caches. It records which events
actually happened and which reached the final checks. [Race tests](internals/races.md)
also force specific conflicts and compare what each machine sees.

Lean separately models writing incoming work while jj commands run. It proves retention of
recorded operations under rules for locking, checking the current heads and adding a new
head before removing old ones. It excludes deliberate history removal with
`jj op abandon`. Tests check the assumptions about jj, including how it orders simultaneous
operations. How musubi translates a workspace or a change into local history remains a
property to test.

For [snapshot limits](guides/snapshots.md), a proof accounts for file versions and what
an approval covers. Tests read trees and file sizes from jj and compare charges with the
model. Identifying which edits you intended to share still depends on how musubi interprets
jj's records.

### Will syncing finish, and how much work can it repeat?

Lean proves that a fixed group of machines in the model settles on one shared history
under [specific conditions](../formal/README.md#asynchronous-progress-and-work). Edits,
background snapshots, maintenance changes, restarts and hub rollbacks must stop. Old
calls must have drained. Replies can arrive late but must keep each machine moving
forward once it knows a valid point in the hub's history. Each machine must keep getting
complete replies to polls and chances to act on them, including getting pushes processed.

If each new head the hub accepts is still a machine's sole head when accepted, the total
number of advances in this part of the run is at most the number of machines. That condition
matters. A machine with a push still in flight when it makes its last edit can get both
pushes accepted after it stops editing.

Retries, bytes sent and time spent waiting can still grow without limit. Separate Rust
tests count storage calls. In one test, catching up on 200 fully received operations in a
chain must read each one's parents once and check for missing objects in one batch.

### What remains outside the guarantees

The [proofs](../formal/README.md) cover separate models. The
[conformance tests](internals/conformance.md) compare generated executions of the Rust core
with an executable Lean model, step by step. They sample those executions. They cannot prove
that every daemon run meets the assumptions about storage, scheduling, replies or jj.
A [snapshot hold](guides/snapshots.md), continued edits, repeated failures or loss of
access to the hub can keep machines apart.

[Mutation tests](internals/testing.md#testing-the-tests) check whether deliberate defects
make the checks fail. Fuzzers try malformed messages and imported data. The
[coverage report](../contrib/assurance/data/2026-11-18/README.md) and
[interactive map](https://www.serpentine.com/software/jj-musubi/assurance/) show which
code earlier runs exercised. A line can run even when no assertion would catch a mistake
in it.

<!-- musubi-assurance: Measured on November 18, 2026, using jj 0.47.1. -->
