# Release note style

Collect changes in `unreleased.md` in this directory. At release time, rename it to match
the tag, for example `v0.48.0.md`. Leave published notes intact. The
[release guide](../docs/internals/releasing.md#write-the-release-notes) covers what to include
and how to check it.

GitHub uses the file as the release body. Start with the news, since the title already names
the release. Keep each paragraph or list item on one line so GitHub displays it as written.
Use absolute links. For repo files, link to the version under the release tag. End with a
link comparing the previous and new tags.

Write for someone who uses jj and wants to know what they can do after upgrading. Address
them as “you”. Assume they haven't followed the commits or the design discussions. Use the
[user guide's vocabulary](../docs/AGENTS.md#audience-and-vocabulary).

- Lead with the most useful changes. If something breaks, put upgrade instructions first.
  Say who needs to act, what stops working and what to do. If the hub and all machines must
  upgrade together, say so once, up front.
- Give a new workflow a heading that names the task, such as “Rename a machine”. Start with
  a familiar situation, show the commands, then say how to check the result. Name the
  machine and directory where each command runs when it matters.
- Say what changes here and what someone on another machine sees after syncing. Distinguish
  a change arriving in a repo from files changing on disk.
- For a fix, describe what the reader did, what went wrong and what happens now. One bullet
  usually suffices. If upgrading leaves an existing problem in place, explain how to recover.
- Keep warnings beside the action they affect, especially if it can share deleted work or
  replace local edits. Link to the relevant guide for the full procedure and rare cases.

## Example

This entry shows how to describe
[automatic snapshots](../docs/guides/working-across-machines.md#record-saves-automatically).

> ### Sync edits from your editor
>
> If your editor never runs jj, the daemon can now record your saves. In the joined repo on
> your laptop, check your ignore rules, then run `jj config set --repo musubi.auto-snapshot true`.
>
> Save an edit in the laptop's default workspace. Once both machines sync, open the repo
> on your devbox. Run `musubi status` to find the laptop's workspace name. If it shows
> `laptop/default@`, run `jj diff -r laptop/default@` to see the edit. Syncing leaves the
> files in your devbox's working copy alone.
