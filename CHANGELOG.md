# Changelog

## 0.48.0

With automatic snapshots turned on, saving a file in your editor is enough for musubi to
send the edit to your other machines. You can also rename a machine across all its repos and
start a new hive without sharing your old undo history.

### Upgrading from 0.47.1

**Upgrade jj-musubi on the hub and every machine together.** The two releases can't sync with
each other. You can keep using **jj 0.47.1**. We run the full test suite with jj 0.48.0.

1. **Before upgrading**, run `musubi sync` in each joined repo on every machine. This matters
   especially if you've used `jj op abandon`. See [Abandoning operations](#abandoning-operations).
2. [Upgrade the hub and daemons](docs/guides/upgrading.md). Keep the hub's directory where it
   is. If you replace the executables by hand, stop the daemons first with `musubi daemon stop`
   and run `musubi daemon restart` after upgrading. Machines set up for automatic upgrades
   follow the hub.
3. Run `musubi sync` again. Check `musubi top` to see which machines have upgraded. If sending
   is held, run `musubi sync --outgoing` and review the files before approving them. Old
   approvals no longer apply.

### If sync stops because a workspace name contains a slash

musubi reserves names like `laptop/default` for other machines' workspaces.

- If you named your own workspace `feat/x`, run `jj workspace rename feat-x` in its directory.
- If other machines show a spurious `desk/laptop/default` after an old `jj op restore` and
  `jj op abandon`, run `jj workspace forget laptop/default` on `desk` to remove the duplicate.
- If you already forgot the workspace or its disk is offline,
  [check the recovery steps](docs/troubleshooting.md#start-with-this-copy) before renaming it.

### Working across machines

- **Sync saves automatically.** In a joined repo, run
  `jj config set --repo musubi.auto-snapshot true`. The daemon will
  [record edits](docs/guides/working-across-machines.md#record-saves-automatically) even if
  your editor or agent never runs jj. Check your ignore rules first.
- **Rename a machine.** Run `jj config set --user musubi.machine-name work-laptop`. Each repo
  takes the name at its next sync. Update revsets and aliases that use the old name. The first
  `--machine` sets this same [machine-wide name](docs/guides/setup.md#naming-machines).
  If two machines share a name, forgetting one lets the other use the plain name again.
- **Start fresh in a different hive.** Use `musubi create --fresh` or `musubi join --fresh`
  to share current commits and bookmarks while keeping the old operation log local. Without
  `--fresh`, musubi warns as it sends the previous hive's history, including files you may
  have deleted. Rejoining the same hive after `musubi leave` keeps your machine's identity
  and brings along work done while away (#178).
- **Cancel a new copy's first sync.** Press Ctrl-C during `musubi create`, `musubi join` or
  `musubi clone` to cancel before musubi starts applying the hive's history. Once that step
  begins, the sync continues. Interrupting `musubi join` in a repo that still belongs to a
  hive only ends the command.
- **Recover from a force-push.** If copies disagree about a remote bookmark like `main@origin`,
  `musubi create` and `musubi join` try fetching it again, with a 30-second limit per remote.
  If a remote is unreachable, the conflict remains. Ordinary sync leaves Git remotes alone.

### Abandoning operations

**Don't run `jj op abandon` on shared operations.** Other machines keep those operations,
and your copy stops syncing without them. If this happens,
[rescue your work in a new copy](docs/troubleshooting.md#rescue-work-in-a-new-copy).
To remove snapshots held back by the limits, follow the
[pruning steps](docs/guides/snapshots.md#inspecting-and-dropping-unwanted-files).

Keep the operation that was current when you first joined or last used `--fresh`, even
before the first sync. Losing it could previously send history from before you joined.
Now musubi stops if it can't tell what to share. Upgrading can't recall history already sent.

If an older release already passed an abandon to other machines, the upgraded hub rebuilds
that hive from its copies. A machine that missed the abandon while offline can bring the
operations back. To remove sensitive data, follow [Purge shared
history](docs/troubleshooting.md#purge-shared-history). The new
`musubi hub remove --immediately <hive>` deletes the hub's copy before returning. Other
copies still have the data.

### Snapshots and cleanup

- [Snapshot limits](docs/guides/snapshots.md#what-counts) now count what each snapshot adds.
  Moving a file adds a path and zero bytes. Restoring a file by hand counts even if it was
  in the repo before. If you hit a limit during `musubi create` or `musubi join`, the repo
  still joins and musubi tells you that sending is held (#184).
- Checking limits skips most history. On a copy of rust-lang/rust, `musubi sync --outgoing`
  fell from three minutes to 0.05 seconds and `musubi create` from 280 to 90 seconds (#184).
- Repos made with `jj git init` in an existing Git clone no longer hit the limits just
  because some commits are reachable only through remote branches or tags. If you joined
  with `--full-history`, review any remaining hold with `musubi sync --outgoing`.
- If pruning stops partway through or can't update a workspace, **back up your edits before
  running jj**. Even `jj status` can check out an older version during recovery.
  Follow [Recovering after cleanup](docs/troubleshooting.md#accidental-files-and-cleanup).

### Other changes

- When two operations finish in the same millisecond, musubi follows jj's merge order. This
  can change which of two moves of the same workspace wins. Sync errors now identify the
  operation you can revert, even when concurrent rebases form a cycle.
- A saved ssh destination keeps using ssh if a local hub takes the same name. Recovery
  commands now name the original hub. Use `--ssh-hub devbox` to select ssh explicitly.
- The daemon retries after a panic, such as when the disk fills up (#192). If it runs out of
  filesystem watches, it checks for work every 30 seconds. A hub short on memory defers
  repacking large repos so sync can continue (#184).
- In a colocated repo, `musubi leave` no longer causes the next jj command to create a
  second working-copy commit. If leaving was interrupted, run `musubi leave` again (#190).
  If you already have a duplicate, check which commit holds your work before abandoning one.
- On Windows, `musubi clone` checks for conflicting Git remotes even with short paths like
  `PROGRA~1`. You can now paste most paths printed by musubi directly into `cmd`.
- On [illumos](docs/guides/setup.md#illumos), `musubi daemon install` and `musubi hub install`
  set up SMF services. If you copied `contrib/upgrade-from-source`, refresh your copy for the
  illumos fix.
- The [Dev Container Feature](docs/guides/setup.md#use-musubi-in-a-dev-container) installs
  and starts musubi in Codespaces and other dev containers.

### If you use jj 0.47.1

In a colocated repo, a jj 0.47.1 command run at an older operation with `--at-op` can still
update Git refs. jj 0.48.0 leaves them alone when you specify an operation ID. It also changes
the default base for `jj workspace add` to the closest immutable ancestors of `@`. Pass
`-r @-` to start at the parents of `@` as before.

### Before the next upgrade

If any of these apply to you, take care of them while running 0.48.0. A later release can
drop each migration after the date shown.

- **February 21, 2027.** New hubs use `musubi/hub` in your data directory. If your hub still
  starts in `~/musubi-hub` by default, run `jj config set --user musubi.hub-dir '~/musubi-hub'`
  on that machine now. Later releases will stop looking there. Keep the directory in place
  because repos and services refer to it by path.
- **February 21, 2027.** If an older release hadn't finished syncing a `jj op abandon`,
  musubi detects this in `records.json` and stops that copy. Later releases will ignore the
  file and treat hives that recorded abandons as damaged when rebuilding them.
- **February 23, 2027.** On Windows, run `musubi list` once with this release to update
  stored paths. Without that conversion, `musubi leave <path>` may miss a copy and joining
  again may register it twice.
- **February 25, 2027.** Sync each repo once so musubi can warn about workspaces with a
  slash that an older jj added without recording their directories. Later releases will
  forget those workspaces silently. Their files stay on disk.

## 0.47.1

This is the initial release.
