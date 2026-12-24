## Connect to a hub without ssh

You can now use a direct TLS connection to sync with a machine that can't run an ssh server. Enrollment and sync require TLS 1.3 with hybrid post-quantum key exchange. Existing ssh and local connections need no changes or coordinated upgrade.

If you use `--dir PATH` for this hub, include it on every `musubi hub` command below so you start and manage the same hub.

On the hub's machine, stop any foreground hub and run `musubi hub --listen IP:PORT --advertise musubi://host:port` with an address the other machine can reach. For an installed hub, run `musubi hub install` with those two flags and keep `--at-boot` if you used it before.

In another terminal there, run `musubi hub invite --single-use`. Keep the invitation private. It grants read and write access to **every hive on this hub**.

In your repo on the other machine, run `musubi create --hub musubi://host:port`, or `musubi join --hub musubi://host:port` for an existing hive. Paste the invitation when asked. Run `musubi hub clients` on the hub's machine to check that the new machine appears.

The hub keeps your ssh alias when you enable TLS. On restart, local and ssh connections keep working while the hub retries an unavailable TLS listener. If you tried an earlier TLS build, start the hub with this version to move a `musubi://` address from `advertise` to `tls_advertise` in `hub.toml`. After March 23, 2027, the old field will only set the ssh name. If the earlier build erased your ssh alias, give `--advertise your-alias` without `--listen` on the next start.

If you used an earlier TLS build, run `musubi hub invitations` on the hub's machine while `hub.toml` still has its `listen` setting. The command removes plaintext secrets from the authorization file and leaves invitations valid. It also works while the hub is stopped. Revoke any exposed invitations with `musubi hub revoke-invite <id>`, then check `musubi hub clients` and revoke unknown clients with `musubi hub revoke-client <id>`. After March 23, 2027, files still containing those secrets will need an intermediate upgrade.

On Windows, use a local drive with access control lists. If other users could read earlier keys, replace the affected hub identity or revoke the affected client certificates and enroll again.

## Fixes

- If a crash interrupted the first sync while this copy was saving where to resume, later syncs could keep failing with `corrupt accepted_base` or a missing operation. After upgrading, run `musubi sync` in the affected repo. It can now retry from the start if that first record was only partly written.

[All changes since 0.48.0](https://github.com/bos/jj-musubi/compare/v0.48.0...main)
