# Working on jj-musubi

The working agreement for this repository, for people and coding agents alike.
[CONTRIBUTING.md](CONTRIBUTING.md) covers setup and the slow runs outside `just check`.

## Priorities

musubi rewrites people's jj repositories where they work, across machines, so correctness and
robustness come first: the Lean models, conformance tests, fuzzing and the end-to-end search
are never paused or cut to make room for other work. What users see gets the same care
alongside them, not after: a confusing message, or a step that doesn't work as the guide says,
is a bug like any other.

## Source control

This is a jj repository: use jj, never git.

Before building in a new workspace, [seed its build
cache](CONTRIBUTING.md#working-in-another-workspace) from an idle workspace. Keep the source idle
until seeding finishes. Never hardlink build artifacts or share a writable target directory.

## Checks

Prefer a large EC2 devbox for coverage collection, mutation campaigns, fuzzing and other heavy
computation. Budget total concurrency across all work on a machine, including nested campaign
workers, compiler jobs, test threads and child processes. Use the allocated CPUs on a dedicated
devbox, and leave headroom on shared machines such as the laptop. Bound nested parallelism to
the machine's capacity; a limit on outer workers alone does not bound the load.

`just check` runs every local check (see the justfile). The test suite alone takes about two
minutes, so each check runs once, by whoever owns it:

- While working, run only what the change touches: typically one test, one test file
  (`cargo nextest run -p musubi-jj -E 'test(/^join::/)'`), or one crate
  (`cargo nextest run -p musubi-jj`).
- For documentation-only changes, review accuracy and consistency, and check affected links,
  spelling and formatting. Do not run builds, tests or `just check`.
- Fix any failing check before asking for a review.
- Once a change to code, tests, proofs, dependencies or build/check behavior is final, its
  author runs `just check`. A request for review says which checks passed.
- A reviewer doesn't run the checks again, not even `cargo check`, but reads the diff and
  reasons about it. Run one targeted test only when a specific finding depends on its result,
  and say so.
- After acting on a review, rerun only what those changes can affect.

## Tests

For Lean models and proofs, read [Working on Lean proofs](docs/internals/lean.md).

Before adding, changing, removing, or reviewing a test, read
[docs/internals/testing-philosophy.md](docs/internals/testing-philosophy.md). Write new tests as
[docs/internals/efficient-tests.md](docs/internals/efficient-tests.md) says. Restructure an
existing test to fit it, or measure as it describes, only when the task is making tests
faster; otherwise run the checks as above.

## Reviews

Have subagents review every change before it is pushed, as
[docs/internals/code-reviews.md](docs/internals/code-reviews.md) says: a change to a command,
message, help text or the user guide gets a reviewer reading it as a new user would. Evaluate
each finding: decide whether it is correct, since a finding can be wrong, and if so, what to do
about it, and do that before pushing.

## Resilience

The hub only stitches together copies of a repository that exist anyway, so it needn't be
durable: a hub that loses its state is deleted and made again. Don't add durability, or
recovery from torn (partly written) files, to it.

musubi makes no synchronous fsyncs, on the hub or on any machine: surviving a power cut isn't
a goal. A sync in the background, off the path of every request, is fine. ext4
(`auto_da_alloc`) also writes a file out at once in two cases: when a file truncated to
nothing is closed, even one empty already, and when a file is renamed over another. So on a
path that runs often:

- Write a tempfile through its own handle, never by reopening its path.
- Don't rewrite a file whose contents haven't changed.
- Overwrite in place (then `set_len`) or append, rather than replace.

## Compatibility

Until 1.0, musubi keeps working with what earlier releases left on users' machines for about
three months, not for good. When a flag, config key, command, or a file or directory that a
machine keeps for itself changes, its old form keeps working, or is migrated, for three months
and at least until a release has shipped the change; then the code that handles it goes. While
it lasts:

- Accept the old form. Where the user wrote it down, as in their config, print a hint that
  says what to change it to. A renamed flag can be a clap `alias`, which `--help` leaves out
  (`visible_alias` shows it).
- Migrate a file or directory in place only when nothing outside it names it. On the hub's
  machine, repositories name the hub by its directory, so a hub where an earlier release made
  it is served there, not moved.
- Mark each piece of compatibility code `// Compatibility until YYYY-MM-DD:`, three months
  from when it lands, with what to remove then, including what the docs say about it. Test
  it.

For example, to rename the `--dir` flag to `--hub-dir`, rename the field, keep `short = 'd'`
(`short` would otherwise take `-h` from the new name, which help has), and add
`alias = "dir"`. To rename the config key `musubi.hub-dir` to `musubi.hub-directory`, read the
new key, and if it is unset, the old one, with a hint to run `jj config set --user
musubi.hub-directory <value>` and `jj config unset --user musubi.hub-dir`. When the date
passes, remove the alias and the fallback read.

Wire formats are the exception. Machines and hubs built either side of a change refuse each
other instead of staying compatible, and
[`musubi.upgrade-command`](docs/reference/configuration.md#this-machines) lets a daemon
upgrade to match its hub:

- Every change that machines and hubs built either side of it would disagree about, whether in
  a message, an encoding, or what a message means, bumps `PROTOCOL_VERSION`, even if an
  earlier change since the last release already did, so that they refuse each other, saying
  so. Never change how an `Envelope` (`crates/musubi-sync/src/wire.rs`) encodes the versions it
  starts with: every release reads them first.

Finally:

- The workspace version in `Cargo.toml` changes only for a release
  ([docs/internals/releasing.md](docs/internals/releasing.md)). Machines follow a build from
  source between releases by when it was deployed, not by its version.
- Add user-visible changes to `release-notes/unreleased.md`, creating it as needed. Say what
  users must do on upgrading and what stops working when compatibility code goes. Follow the
  [release note style guide](release-notes/AGENTS.md).

## Building against jj's main branch

The `jj-next` bookmark holds what musubi needs to build and pass against jj's main branch,
and nothing else: mutable changes on top of musubi's `main`, one for each change in jj that
musubi must adapt to. Before working on it, rebase it onto `main`; pushing it rewrites it.
Leave the jj release musubi pins as it is there: the job that builds it points it at jj's
main branch.

A fix that builds and passes against the jj release `main` pins goes on `main`, not
`jj-next`; split a fix that does so only in part. Drop from `jj-next` what lands on `main`.
Bumping the pinned jj release lands `jj-next` on `main`, which leaves it empty. The nightly
job against jj's main branch builds `jj-next` rebased onto `main`.

## Style

- Wrap comments and Markdown at 98 columns. Keep each release note paragraph or list item on
  one line for GitHub. rustfmt formats code at 100.
- A commit's subject says what it does in plain words, as an imperative sentence with no
  trailing period: "Refuse bytes after the end of a frame or a message". Its body, if it
  needs one, says why. Hard-wrap commit-message bodies at 76 columns.

## Documentation

`docs/` is the user guide and `docs/internals/` the contributor docs.
[docs/AGENTS.md](docs/AGENTS.md) says which page owns what, and the vocabulary for users. A
change to what users see updates the user guide and the built-in help with it.
