# Setup: hub and daemons

The **hub** stores shared history and passes updates over ssh or authenticated TLS. A background
**daemon** on each machine syncs its repositories with the hub. Copies of one repo form a
**hive**; a hub can serve several hives.

We'll walk you through choosing what machine the hub will run on, sharing a repo, and
adding other machines. These examples use `devbox` for the hub's ssh name and `app` for the
project. Replace them with yours.

## Before you start

You need a few prerequisites on every machine:

- jj-musubi, which provides the `musubi` command. See [Install jj-musubi](#install-jj-musubi).
- `jj` and `git`.
- [ssh access](#connect-over-ssh) or [a TLS connection](#connect-over-tls) to the hub machine.

Use a jj repo with at least one commit and complete history (shallow and partial clones are not
supported). To try things out, I recommend you use a disposable clone of some project.

## Install jj-musubi

Install jj-musubi on every working machine and the hub machine. The easiest way is to download
an archive from the [releases page](https://github.com/bos/jj-musubi/releases) and put
its `musubi` executable on your `PATH`. There are builds for Linux (static), macOS and Windows,
each for x86_64 and aarch64. On illumos, build it from source, with
[rustup](https://rustup.rs)'s Rust, a C compiler and git (`pkg install build-essential` on
OmniOS):

```sh
cargo install --locked jj-musubi
```

jj publishes no illumos build either: build it from source too, as [jj's installation
guide](https://docs.jj-vcs.dev/latest/install-and-setup/) says.

The release's `SHA256SUMS` lists each archive's checksum. To check that this repo's
release workflow built an archive, run `gh attestation verify <archive> --repo bos/jj-musubi`.

On macOS, downloads via browser will not run by default because `musubi` isn't notarized. Use
`curl -LO`, or clear the browser's mark with `xattr -d com.apple.quarantine musubi`.

## Choose the hub machine

Choose a machine that's usually available and reachable over ssh or TLS, such as a devbox or home
server. When it's unavailable (e.g. sleeping, shut down), other machines can't sync.

The hub can coexist on a machine alongside the daemons.

A hub for a large repo needs memory and disk to match: it keeps a copy of the repo's history,
and works out what each machine lacks. The first sync of a large history can take a while. If
the hub hasn't answered by the time a machine stops waiting, the command says so, and the daemon
keeps trying; `musubi status` shows how it goes. See
[A busy hub](../troubleshooting.md#a-busy-hub).

As a rule of thumb, give the hub's machine about 350 bytes of available memory for each object
in the repo's history, so 3.5 GB for 10 million objects. In a copy of the repo, `git --git-dir
"$(jj git root)" count-objects -v` shows the count as `in-pack`. Once the hub has the history, it
repacks it and writes a bitmap index, which makes clones fast, and needs that memory to do so.
A hub short of it, by `free`'s `available` column or its service's memory limit, skips the
repack and tries again later. It keeps working, but each `clone` or `join` that needs the whole
history is slower. Give the machine more memory, and the hub repacks on its own.

## Connect over ssh

The hub may not know the hostname under which other machines can reach it (e.g. if you're
connecting to it over Tailscale), or you may have an ssh alias for it. `musubi hub --advertise
<name>` tells jj-musubi your preferred hostname.

The hub's `musubi` must be on the `PATH` of non-interactive shells. Check from another machine:

```sh
ssh devbox musubi --version
```

If that says `musubi: command not found`, put its directory on `PATH` in your shell's startup
file, before any line that returns early for non-interactive shells.

The first time it contacts a hub over ssh, jj-musubi will authorize an ssh key that can only
talk to the hub. It will use ssh to set up that key, so ssh may ask for your password once.
After that, the daemon uses this key and should never prompt.

To be very clear, jj-musubi is intended for use by just one person (and their agents). Anyone
who can talk to a hub can read and write every hive on it ([SECURITY.md](../../SECURITY.md)).
See [SSH configuration](../reference/configuration.md#ssh) for more details.

## Start the hub

On the hub machine, start the hub interactively:

```sh
musubi hub
```

The hub will keep running until you stop it. Leave this terminal open for now. Once you're
satisfied that you want to continue using jj-musubi, you can [manage it through a
service](#keep-the-hub-running).

When you first start a hub, it creates `~/.local/share/musubi/hub` by default (see [the hub's
directory](../reference/configuration.md#on-the-hubs-machine) for other systems) and prints
what to run elsewhere:

```text
Created a new hub in /home/you/.local/share/musubi/hub
To share a repository:               musubi create --hub devbox
To add another machine's copy of it: musubi join --hub devbox
To make a new copy of a hive:        musubi clone <name> [<dir>] --hub devbox
Other machines reach this hub over ssh: use the name they ssh to this machine by, if it isn't devbox.
On this machine, leave out --hub.
```

To choose a different data directory for the default hub, set
[`musubi.hub-dir`](../reference/configuration.md#this-machines) on the hub's machine before
starting the hub:

```sh
jj config set --user musubi.hub-dir '~/data/musubi-hub'
```

To run an additional hub in the foreground, use `musubi hub --dir <directory>`. The usual
ssh command still reaches the default hub. `musubi hub install --dir <directory>` replaces
the installed service and directs ordinary ssh connections to that directory. Commands on
this machine can still have a different default for `--hub`.

To reach both hubs from one machine, use separate ssh accounts. For example, log in to
`second@devbox`, set `musubi.hub-dir` there as above and run `musubi hub` without `--dir`.
On the other machine use `--hub second@devbox` for the second hub. Each account can then
use the usual key setup. Two aliases for the same account use the same key.

If a machine with a jj-musubi key needs only the additional hub on that account, set its
[ssh key command](../reference/configuration.md#ssh) before sharing. Changing this command
redirects **every repo** using that key on that account.

## Connect over TLS

Use TLS if the hub's machine can't run an ssh server. Pick an address other machines can reach
directly over TCP and allow the port through your firewall. An HTTP proxy won't work.

On the hub's machine, stop any foreground hub with Ctrl-C. For example, if its Tailscale
address is `100.114.177.64`, run this and leave the terminal open.

```sh
musubi hub --listen 100.114.177.64:49655 --advertise musubi://100.114.177.64:49655
```

For an installed hub, run `musubi hub install` with the two TLS flags above. Keep any
`--dir` and `--at-boot` flags from the original command. If you used `--advertise` for ssh,
replace it with the TLS option for this command. This restarts the service.
`--listen` without an address listens on **all IPv4 interfaces** at port 49655. The hub saves
both settings for subsequent starts and keeps any ssh alias you set with `--advertise`.
If switching interfaces on the same port would conflict with the installed listener, choose
another port or run `musubi hub uninstall` first. That stops the hub until you reinstall it.

When you give `--listen`, the address must be available. On later starts the hub retries a
saved address if the network is still coming up. Local and ssh access continue while it waits.

In another terminal on the hub's machine, run the invitation command the hub printed.
For the default hub, you can use

```sh
musubi hub invite --single-use
```

Keep all 48 words private. Anyone with the invitation can enroll a machine that can read and
write **every hive on this hub**. Make a new invitation for each machine. Without
`--single-use`, an invitation works until you revoke it. Even a single-use invitation
has no time limit. Revoke it if you decide against using it.

If this repo belonged to another hive, [choose what history to
share](#sharing-complete-operation-history) before running `create` or `join`.

In a repo on another machine, use the TLS address in place of the ssh name:

```sh
musubi create --hub musubi://100.114.177.64:49655
```

Or, if the hive already exists, run `musubi join --hub musubi://100.114.177.64:49655` in
another copy, or `musubi clone <hive> --hub musubi://100.114.177.64:49655` to make a copy.
When prompted, paste the whole invitation and press Enter after its last line. The machine
checks the hub's identity before sending the secret and keeps its own key and certificate
for later connections. If the connection breaks or the machine cannot save its key after the
hub accepts the invitation, [check the client list](#revoke-access) and revoke the unused
certificate. Make a new single-use invitation before retrying.

Follow [Your first sync](#your-first-sync) to check that recorded work reaches the other copy.

To enroll before running a command, or replace revoked credentials with a new invitation:

```sh
musubi enroll --hub musubi://100.114.177.64:49655
```

For scripts, feed the invitation on standard input. Each hub address needs its own enrollment.
A running daemon reads replaced credentials when it next connects.

### Revoke access

Run these commands on the hub's machine. For a hub started with `--dir PATH`, add
`--dir PATH` to each command, including `musubi hub invite`.

When issuing an invitation or enrolling a machine, compare the lists below before and after
and keep a private record of the new ids. A machine supplies its own name. If you can't tell
which ids belong to it, revoke all the possible matches and enroll trusted machines again.

1. Run `musubi hub invitations` to see invitation ids. Use `musubi hub revoke-invite <id>`
   for each invitation the machine knows. This prevents new enrollments. Machines already
   enrolled keep their access.
2. Run `musubi hub clients` to see certificate ids and the jj `operation.hostname` each machine
   supplied at enrollment. Names can repeat. Use `musubi hub revoke-client <id>` for each of
   that machine's certificates to close its connections and prevent it reconnecting.

The listener closes connections when it reloads access and the sessions see the change.
A connection already starting can get through before the reload. Work already accepted may
finish. To cut access immediately, stop the hub before revoking access. If the machine also
uses ssh, [remove its ssh key](manage.md#rejoin-or-stop-using-jj-musubi) and end its
open ssh sessions separately.

To stop serving TLS, stop the hub, remove `listen` and `tls_advertise` (if present) from
`hub.toml`, and restart the hub. Keep `advertise` if it names your ssh host. The hub keeps
its invitations and certificates for later use.

## Share a repo

If this repo belonged to another hive, `create` and `join` send the history it shared there,
including work you've since deleted. To keep that history local, use `--fresh` when
[starting or joining a different hive](manage.md#rejoin-or-stop-using-jj-musubi).

In your repo on one machine, create a jj-musubi hive from it:

```sh
musubi create --hub devbox
```

The hive is named after the repo's `origin` remote (`app` for `github.com/you/app`), or its
directory if it has no remotes. If you'd prefer a different name, just provide that: `musubi
create work-app`.

The first time you share a repo, earlier undo history stays local by default.
You can [share the complete operation history](#sharing-complete-operation-history) instead.

`create`, `join` and `clone` start the daemon if needed and wait for the first sync.
For a new copy, press Ctrl-C before musubi starts applying the hive's history to
[cancel the sync](../reference/commands.md#run-the-daemon) and take the repo out of the hive.
Once musubi starts applying that history, the sync continues even if you press Ctrl-C.
Interrupting `join` in a repo that already belongs to a hive only ends the command.

## Add other machines

On each other machine, in its copy of the repo:

```sh
musubi join --hub devbox
```

The hub figures out which hive from your repo's history and remotes; you don't need to name it.

```text
Joined hive app (matched remote origin), 2 machines
```

A newer descendant of `main` can come from either copy. If the copies have observed different
rewrites of upstream history, `join` tries fetching the conflicted bookmarks once, with a
30-second limit per remote, and syncs the result. `create` does the same if its starting repo
has conflicted remote bookmarks. Neither
command changes your checkout files. If a remote is unavailable, joining still succeeds and
prints how to [resolve the remaining conflict][join-conflict].
Local bookmark differences merge as they do in jj; a fetch can leave those conflicted.

[join-conflict]: ../troubleshooting.md#remote-bookmarks-remain-conflicted-after-joining

If the repo you're trying to join from doesn't match a hive, or matches more than one, `join`
stops and says why. (See [Joining is refused](../troubleshooting.md#joining-is-refused).)

On a machine that doesn't yet have a copy of the repo, clone the hive. This creates a
repo, joins the hive and syncs, then checks out `trunk()` using this machine's jj config:

```sh
musubi clone app ~/src/app --hub devbox
```

A small amount of repo-local config is copied during a clone. For instance, a machine might not
have name or email settings in its jj config, which is common in disposable environments used by
agents.

## Your first sync

If you want to see what's going on, run:

```sh
musubi status
```

Look for `Daemon: running`, `serving this repository`, a recent `synced ... ago`, and `the hub
has all its work`. `musubi status` doesn't contact the hub, so it should return immediately even
if e.g. your laptop isn't on a network.

Let's say you're on a laptop. To see a sync happen, edit some files, then run `jj status` to
snapshot those edits. You can then either wait a moment or run `musubi sync` to be sure the send
part of a sync has completed.

On another machine, either wait a moment or run `musubi sync` to ensure that the receive side of
the sync has completed, then run `jj log`. The laptop's in-progress commit should appear as
`laptop/default@`, using the machine name from `musubi status`. You can inspect its contents
using `jj diff -r laptop/default@`. jj-musubi won't update your working copy, so nothing changes
until you [pick up the work](working-across-machines.md#pick-up-on-another-machine).

I almost never run `musubi sync` by hand. It's occasionally convenient for debugging, because it
will report holds and failures. For a hold or other warning, see
[Troubleshooting](../troubleshooting.md#start-with-this-copy).

## Keep the hub running

So you've decided to use jj-musubi for real. Stop the foreground hub, then install a service
that will start it now and at login:

```sh
musubi hub install
```

This installs a launchd agent on macOS, a systemd user unit on Linux, or an SMF service on
illumos, and that will restart the hub if it fails. (Windows has no `hub install`.) On illumos,
the service starts at boot, whether or not you're logged in (see [illumos](#illumos)).

To start the hub at boot and keep it running after logout, on macOS or Linux:

```sh
musubi hub install --at-boot
```

Run this as your normal user, without `sudo`. It will ask for administrator permission to
install and manage the service as you, using your home and state directory. On macOS this
installs a launchd daemon; on Linux, a systemd system unit.

Without `--at-boot`, macOS needs a logged-in user session. This is also the default on Linux,
but you can keep the login service running using `loginctl enable-linger` (N.B. that command
will affect *all* of your user services).

On macOS, the hub logs to `hub.log` in jj-musubi's state directory. On Linux, use `journalctl
--user -u musubi-hub` for a login service, or `sudo journalctl -u musubi-hub-$(id -u).service`
for a boot service. On illumos, see [illumos](#illumos).

`musubi hub uninstall` stops the hub and removes the service.

## Start the daemon at login

`create`, `join` and `clone` start the daemon. To start it at login (at boot on illumos) too:

```sh
musubi daemon install
```

This starts the daemon and installs a launchd agent on macOS, a systemd user unit on Linux, an SMF
service on illumos, or a Windows `Run` registry entry. On macOS and Linux, the [user-service
requirements](#keep-the-hub-running) apply.

### illumos

On illumos, `daemon install` and `hub install` each set up an SMF instance for you:
`svc:/site/musubi/daemon:<you>` and `svc:/site/musubi/hub:<you>`. `<you>` is your user name, or
`uid` and your numeric user ID (`uid1000`, say) if that name isn't a valid SMF instance name;
`install` prints the full name, and `svcs '*musubi*'` lists them. SMF starts each at boot,
whether or not you're logged in, runs it as you, and starts it again if it exits, so `hub
install` needs no `--at-boot` there.

musubi runs `svccfg` and `svcadm` through `pfexec` to set the service up, and to start and
stop it afterwards, so your account needs the Service Management rights profile (Primary
Administrator includes it). `profiles` lists yours. The profile lets an account change how any
service on the machine runs, including as root, so granting it amounts to granting root on
that machine. pfexec uses your account's own profiles: one granted to a role you `su` to
doesn't count. Without it, `create`, `join` and `clone` still start the daemon, but nothing
starts it after a reboot.

An administrator adds the profile with `usermod -P`, which replaces the account's profiles, so
name the ones it has already too, comma-separated. `grep '^<you>:' /etc/user_attr` shows them,
as `profiles=` (none if there's no such line). For an account with Basic Solaris User, say:

```sh
usermod -P 'Basic Solaris User,Service Management' <you>
```

SMF writes the daemon's output to `/var/svc/log/site-musubi-daemon:<you>.log` and the hub's to
`/var/svc/log/site-musubi-hub:<you>.log`, which `logadm` rotates. If one isn't running, or SMF
has put it in maintenance, see [Troubleshooting](../troubleshooting.md#illumos).

`musubi daemon stop` stops the daemon until a musubi command starts it again (`musubi daemon
start`, or one that needs the daemon) or the next boot.

## Use musubi in a dev container

Add the jj-musubi [Dev Container Feature](https://containers.dev/features) to your project's
`.devcontainer/devcontainer.json`. It installs a Linux release of `musubi` on Debian and Ubuntu
images for x86_64 or aarch64, and starts the daemon as your development user each time the
container starts. Make sure the container also has `jj` and `git`.

```json
{
    "features": {
        "ghcr.io/bos/jj-musubi/musubi:1": {}
    }
}
```

The Feature installs the latest jj-musubi release by default. Set the Feature's `version`
option to select a specific release. For Codespaces, use 0.48.0 or a later release so OpenSSH
can use the private key generated on the workspace mount.

In GitHub Codespaces, add `"remoteEnv": {"MUSUBI_STATE_DIR": "/workspaces/.musubi"}` to the
same configuration before joining a hive. Codespaces keeps `/workspaces` across rebuilds, so
the daemon can keep its hub key and remember which repos it syncs. This path is outside the
project checkout. If you configure SSH aliases or trust your hub's host key in the container,
restore that SSH configuration and host key verification after a rebuild.

Create or rebuild the container. If Codespaces cloned your project with Git, run
`jj git init --colocate` in that checkout first. From inside the container,
[connect over TLS](#connect-over-tls) or [set up ssh](#connect-over-ssh) and
[join the hive](#add-other-machines).

## Optional clone defaults

Depending on how you like to work, it can be convenient to choose which jj and jj-musubi
settings future clones can inherit. Name and email are the defaults.

```sh
jj config set --repo musubi.clone-config '["user.name", "user.email", "aliases.l"]'
```

I recommend auto-configuring only portable settings. For instance, signing keys, tool paths and
watchers shouldn't be shared because they'll probably cause you headaches. See
[`musubi.clone-config`](../reference/configuration.md#each-repos) for override rules and
behaviour when a hive is recreated.

## Naming machines

When a repo is managed by musubi, jj shows each machine's working copy as a workspace named
after the machine, such as `laptop/default@` (`@` = "the working copy", `default` = "the default
workspace", `laptop/` = "on the machine named `laptop`").

The machine name defaults to jj's `operation.hostname`, usually its hostname, and these are
often horrendously long and unfriendly. To choose a friendlier or shorter name, pass `--machine`
to `create`, `join` or `clone`:

```sh
musubi join --machine work-laptop
```

The first `--machine` on a machine sets
[`musubi.machine-name`](../reference/configuration.md#this-machines) in your jj user config,
which names the machine in all its repos: repos you add later get the name too, and repos the
machine has already joined under another name take this one at their next sync. Once that's
set, `--machine` with a different name is refused, with the command that renames the machine
instead. A machine has one name in all its repos.

To rename a machine, change the setting there:

```sh
jj config set --user musubi.machine-name work-laptop
musubi sync
```

Each repo on the machine takes the new name when the daemon next syncs it, usually within a minute
while the machine is online; `musubi sync` does it at once for the repo you run it in. Other
machines show the new name after their own next sync, and `musubi status` there lists it under
Copies. Revsets, aliases and agent instructions that use the old name, such as
`laptop/default@`, stop finding the machine's working copy, so update them too. Unsetting the
setting keeps the name a machine has: it doesn't go back to the hostname. musubi lowercases the
name, and turns any character other than a letter, digit, `-` or `_` into `-`.

If two machines in a hive have the same name, usually because they have the same hostname,
both are shown with part of their ids, such as `laptop-1a2b/default@` and
`laptop-5e6f/default@`, for as long as both are in the hive. Once one leaves, or is forgotten,
the other is shown under the plain name again. To avoid this, give each machine its own
`musubi.machine-name` or `--machine`.

Part of an id also keeps a machine's name clear of a workspace you named like another
machine's, such as `laptop/default`.

## Sharing complete operation history

The first time a repo joins a hive, it shares its current commits and bookmarks by default.
To include its earlier `jj op log` too, use `musubi create --full-history --hub devbox` or
pass `--full-history` to `join`. This can share deleted files from earlier snapshots.

After a repo leaves a hive, it carries the history it shared into the next hive by default.
Use `--fresh` to leave that history out when creating or joining a different hive. To
[rejoin the same hive](manage.md#rejoin-or-stop-using-jj-musubi), specify the original hub
and hive and omit `--fresh`.
