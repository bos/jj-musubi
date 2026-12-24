# Reading the property tests

The Hegel suite checks small algebraic laws, implementation/model agreement, and generated
histories of real repositories. Start with the law being checked, then follow its generated
inputs and its independent answer. [Testing](testing.md) owns how to run each layer;
[conformance](conformance.md) owns the correspondence with Lean and its limits.

## Small laws

[Ref algebra](../../crates/musubi-jj/tests/it/ref_laws.rs) is the shortest example: generate
three targets, apply jj's merge, and check the three equations the model assumes. The small
pool of commit symbols makes equalities and conflicts common.

[Presence](../../crates/musubi-jj/tests/it/presence.rs) separates a generated history,
`computed` by the implementation, from `modelled` by the oracle.

## TLS authorization histories

[TLS conformance](../../crates/musubi/src/tls/conformance.rs) replays fixed schedules and
histories Hegel can shrink. Each request gets a fresh key. Hegel chooses the order in which
requests reach the locked checks, including where an administrator withdraws an invitation.
For a session it varies when the listener reloads the file and when the session checks for a
change. The same trace drives the Rust implementation and the
[Lean oracle](conformance.md#hub-authorization). Comparing after each step catches a lost
notification even if a later change wakes the session again.

## Protocol histories

[The protocol machine](../../crates/musubi-core/tests/protocol.rs) chooses actions; its
[world](../../crates/musubi-core/tests/support/world.rs) executes the real cores and translates
their effects into model steps. `Environment` names the additional actions allowed in a run:

| Environment | Additional behavior | Independent check |
|---|---|---|
| `Protocol` | Network scheduling and crashes | Rust safety; optionally Lean steps |
| `FalseReplies` | Dishonest well-formed replies | Weaker safety assumptions; honest recovery |
| `StorageFailures` | Storage boundary faults | Lean where representable; Rust throughout |

[The safety laws](../../crates/musubi-core/tests/support/world/properties.rs) compose node
safety and hub monotonicity. Their exceptions sit beside the assumptions that justify them.
`quiesce` then makes delivery reliable and checks eventual convergence and retention; with an
oracle it also checks the model's decreasing progress measures. A targeted prefix can feed a rare
state into the same generated walk and the same final checks.

[Refs conformance](../../crates/musubi-sync/tests/races/refs.rs) composes a `Realization`
([scenario.rs](../../crates/musubi-sync/tests/races/refs/scenario.rs)) from the peer's
`RefCommand`, its order relative to local work, physical export access, and an optional local
command. The same scenarios serve the [regression
examples](../../crates/musubi-sync/tests/races/refs/examples.rs) and the generated rules. Each
phase captures its history, checks the peer's native command, then compares realization with the
model; a bookmark move cannot carry an unrelated fetch target. [The
model](../../crates/musubi-sync/tests/races/refs/model.rs) holds `SharedRefs`, which names the
shared fields being compared, and `judge`, which only compares the real repository with the model;
the state machine's `check` moves the snapshots on separately, and `ModelAtOperation` pairs each
model snapshot with its native operation.

## Real repository histories

The end-to-end search has three boundaries:

1. [Rules](../../crates/musubi-sync/tests/e2e_search/machine.rs) draw actions from what a machine
   can do. Candidate selection and fault budgets belong here. A rule chooses and acts; it
   judges nothing, not even whether `jj undo` undid an operation of the right workspace.
2. [The world](../../crates/musubi-sync/tests/e2e_search/world.rs) runs those actions and captures
   their source evidence in `NativeEvidence`, separate from the live actors. Native command
   inputs must be recorded before a later realization or abandonment can rewrite them. A
   canonical marker alone is not proof of native authorship.
3. [Checks](../../crates/musubi-sync/tests/e2e_search/checks.rs) judge the resulting history, and
   what an undo undid.
   [Imports](../../crates/musubi-sync/tests/e2e_search/imports.rs) checks each machine's private
   Git state; [the reference](../../crates/musubi-sync/tests/e2e_search/reference.rs) rebuilds
   the shared history with jj's own merges.

The scripted tests ([regressions.rs](../../crates/musubi-sync/tests/e2e_search/regressions.rs))
run fixed sequences through the same world and checks for cases the generated walk rarely lines
up. A failing generated case prints each draw as what it means: a machine, file or workspace by
name, an operation by what it did and how far back it is, then its id. The id differs between
runs, since jj records each command's arguments, temporary paths among them, in its operation,
so only the description and position identify the operation when reproducing a failure by hand.
The trace names an operation both ways too.

The reference keeps structural comparison, jj's merge and application of operations, and the
record of what each merge rewrote in child modules. Its adjudication classifies each operation's
source, checks that source before replay, and records each merge that differs from jj's as a
deviation, which a failure lists.

[Coverage](../../crates/musubi-sync/tests/e2e_search/coverage.rs) lists, as each test ends, the
rules and setup or outcome events that never fired in it (shown with `--no-capture`). It
claims no race: a rule firing says only that its precondition held.

Native jj commands cross one recorded-command boundary: observation, workspace command or
command at an older operation. Each variant owns its capture and completion order, including
refusals; source recording sits between those phases. Rules select inputs and call complete
actors, including Git branch moves and deletes, which capture their import frontiers and ledger
effects themselves.

Preserving a publication's independently observed Git frontier requires an explicit
`GitRecordAuthorization`: either a root transition, or private workspaces whose names the
published carrier retains. The latter checks the carrier's view before accepting it.

[Operation identities](../../crates/musubi-sync/tests/e2e_search/identity.rs) distinguish the
metadata relations used by evidence joins:

| Key | What equality means |
|---|---|
| `SourceKey` | Same millisecond times and first description line |
| `HistoryKey` | Same normalized history metadata across copies |
| `SourceHeader` | Same normalized source key, hostname and username |
| `ImportIdentity` | Same full native import metadata despite later reparenting |

These correlate candidates; exact native/canonical ids and source-body collision checks remain
necessary. Native operation classification has one owner beside those key definitions.

A convergence checkpoint has an explicit order:

1. `settle` syncs, snapshots pending edits and loads stale workspaces, recording what those
   actors do. Its final fixture comparison can sync too.
2. `check_converged_history` reads the settled heads and checks fresh translation, retained
   operations, tags, workspaces and the history's divergence and conflicts against the reference.
   It reads the live mapping without translating missing heads. The replay uses a copy. Its
   read-only jj commands use a separate seed, so even the next actor's clock stays put. The
   caller takes the observed workspace names and trace notes once all checks pass.
3. `exercise_workspace_visibility` makes new work in every workspace and checks what the other
   machines show. This phase intentionally changes the repositories.
4. Only then does the ledger reset for the next generated prefix.

Keep expected answers independent of the effects they judge. When extending an actor, follow
its existing evidence capture and recording path; when extending a check, state which captured
input justifies its expected answer. Read the existing negative controls before allowing a new
exception. [Testing philosophy](testing-philosophy.md) owns the required evidence for a change,
and [efficient tests](efficient-tests.md#make-generated-cases-replay-exactly) owns deterministic
replay.
