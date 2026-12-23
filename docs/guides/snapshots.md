# Snapshot limits and cleanup

jj-musubi can keep large accidental additions from spreading to your other machines. You can
clean up the unwanted snapshots, or choose to send them.

It's not uncommon to accidentally add a lot of file data to a repo. You might mistakenly unpack
a tarball or zip file in a repo and discover that you've got thousands of new files not covered
by an existing `.gitignore` entry.

With jj's automatic snapshots, this can be kind of annoying: running a command like `jj status`
will cause you to unexpectedly snapshot all of those files. Because you don't normally look at
jj snapshots (I have never done so even once), this is an invisible tax. Deleting the files
creates a new snapshot that records their removal. If your tarball accident was large, the add
and remove snapshots could each be big.

By default, if jj-musubi sees more than 1,000 new file paths or 64 MiB of data in a snapshot that
hasn't been committed, it will put the sync of that snapshot on hold. The design assumption is
that these kinds of additions, without a commit, are usually accidental. The hold prevents these
presumed mistaken snapshots from spamming the op logs of your other repos in the hive.

If a snapshot gets used by a subsequent `jj commit` or other command that creates or modifies
changes, jj-musubi will automatically treat the snapshot as *intentional*, and lift the hold. A
commit of *some* snapshotted files will not cause leftover files from the snapshot to be
automatically approved.

{{< callout title="You might not care" >}}
  You could legitimately decide that this extra oversight isn't something you need. If so,
  you can either turn it off, or set the limits much higher.
{{< /callout >}}

## What counts

jj-musubi counts what each snapshot not yet on the hub adds: the files whose contents differ
from its parents and from earlier versions of its change, as `jj diff` shows them. Each file
version counts once, however many snapshots keep it. A file version that a commit you made
keeps at the same path doesn't count, which is why committing some files lifts the hold for
those.

- A file you move counts as a new path but adds no bytes: its parent had the same contents at
  the old path. A copy adds a path and its bytes.
- When the working copy is a merge (`jj new a b`), the files jj writes to merge its parents
  don't count.
- A file you delete and later put back by hand counts again, even if history had the same
  contents long ago: jj-musubi compares a snapshot with its parents and its own earlier
  versions, not with all history.

## Inspecting and dropping unwanted files

Suppose we accidentally unpacked an archive into `scratch/data/`, and jj snapshotted 1,200 small
files before we noticed. Inspect the snapshots that retain them before choosing what to prune.
This reads recorded history without taking a new snapshot or contacting the hub (output trimmed
here):

```text
$ musubi sync --outgoing
Sending held: snapshots retain 1200 files, 1228800 bytes beyond intentional history.
...
Retaining operations (their byte counts overlap):
  a12b34c56d78  1200 files, 1228800 bytes  snapshot working copy
```

Deleting the files leaves their older versions in history. Pruning records your current edits
and deletions, then removes the selected operations while keeping the resulting commits and
their ids, bookmarks and workspace positions. It can discard older uncommitted versions of
files; if you want one, [save it first](#inspecting-older-edits-before-pruning).

Delete the accidental files, then use the ids from your report to prune their snapshots:

```text
$ rm -r scratch/data/
$ musubi sync --prune a12b34c56d78
Discarded 1 unpublished operation; current work is unchanged.
```

An operation that records this machine's name (`musubi: name this machine ...`) stays, without
the files it retained, so that the machine keeps its name.

Pruning runs `jj util snapshot` in the invoking workspace before cleanup, so recent edits and
deletions are included. This follows jj's normal snapshot behavior, including importing changes
from colocated Git refs, which can rebase commits and update checkout files. Automatic stale
working-copy recovery is disabled for this step, even when `snapshot.auto-update-stale` is
enabled; follow jj's recovery hint if the workspace is already stale.

If pruning refuses to start because a workspace is stale, run
`jj --config=snapshot.auto-update-stale=false status` there and follow jj's recovery hint.
Check secondary workspaces too, then retry.

If pruning stops partway through or finishes with a workspace metadata error, **back up edits
in every affected workspace before running jj**. Even `jj status` can replace files during
automatic recovery. See [recovery advice](../troubleshooting.md#accidental-files-and-cleanup).

Now check that the hold is lifted:

```text
$ musubi sync --outgoing
Within publication budget: snapshots retain 0 files, 0 bytes beyond intentional history.
$ musubi sync
```

If sending is still held, the report will list the remaining snapshots; prune the unwanted
ones too. To pick up your work elsewhere, follow
[Pick up on another machine](working-across-machines.md#pick-up-on-another-machine).

To keep the extracted files on disk, move them outside the repo instead of deleting them.
Or add `scratch/data/` to `.gitignore`, then run `jj file untrack scratch/data/`.
Ignoring a file that's already tracked doesn't stop jj from snapshotting it.

You can add `--dry-run` to preview cleanup of the last recorded state without snapshotting or
removing anything. Pending edits and deletions are included when you run the command without
`--dry-run`, so they can change the result. Pruning removes whole operations, so it can't remove
individual files from a snapshot. It doesn't immediately free disk space or erase secrets;
jj's garbage collection reclaims unused objects later. If the history has reached the hub,
see [Purge shared history](../troubleshooting.md#purge-shared-history).

Pruning is limited to operations this copy has never tried to send to the hub. If `musubi`
refuses a selection, it discards no operations; follow the
[recovery advice](../troubleshooting.md#accidental-files-and-cleanup). History already sent
stays in the hive: see
[Abandoning operations](working-across-machines.md#abandoning-operations).

If the report says "Cleanup unavailable", jj didn't record what the operation it names, such as
an undo, meant to keep, so pruning could lose work.
[Approve the history](#approve-the-history-or-change-limits) instead, or, to send only the files
you want, copy them into a new copy as
[Accidental files and cleanup](../troubleshooting.md#accidental-files-and-cleanup) says.

## Approve the history or change limits

You might have unpacked a large set of test data on purpose and want it on another machine.
To send it without committing it or cleaning up snapshots, copy the approval command printed by
`musubi sync --outgoing`. This approves all the outgoing history in the report, including any
accidental files:

```sh
musubi sync --approve <approval-token>
```

The token approves the outgoing history you inspected, with the limits in effect at that time.
Any jj command that records an operation in the repo meanwhile makes it stale, including one
that a shell prompt, an editor or
[automatic snapshots](working-across-machines.md#record-saves-automatically) run for you, as do
changes arriving from the hub. `musubi sync --approve` then says what changed and prints the
command that approves the work as it is now; run `musubi sync --outgoing` first if you want to
see it.

Upgrading jj-musubi can make an approval lapse too, when the new release counts differently.
If sending is held again, run `musubi sync --outgoing` and approve the new token.

If the sync fails or the hub is offline, the approval still holds: the daemon can retry sending
the same history. The outgoing report will say "Approved for sending".

If you often work with larger snapshots, you can raise the limits for this repo:

```sh
jj config set --repo musubi.publication.max-files 2000
jj config set --repo musubi.publication.max-bytes '128 MiB'
```

Use `--user` instead of `--repo` to set your defaults. Zero disables a limit; setting both to
zero disables the hold. See the
[configuration reference](../reference/configuration.md#each-repos) for details.

You can also set `snapshot.auto-track = 'none()'` to stop jj from automatically adding new
files. This changes your jj workflow; you don't need to do it to use jj-musubi's snapshot limits.

## Inspecting older edits before pruning

If you want an older uncommitted version of a file, inspect the snapshot that contains it:

```sh
jj --ignore-working-copy op show --patch a12b34c56d78
```

Take the file's commit id from that output and use it as `<commit>` to save a copy outside the
repo:

```sh
jj --at-op a12b34c56d78 file show -r <commit> AGENTS.md > ../AGENTS-before-cleanup.md
```

These commands read history without snapshotting your current files.

[bookmark-rescue]:
  ../troubleshooting.md#rescue-work-in-a-new-copy
