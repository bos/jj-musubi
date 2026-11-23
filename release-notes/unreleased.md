## Connect to a hub without ssh

You can now use a direct TLS connection to sync with a machine that can't run an ssh server. Enrollment and sync require TLS 1.3 with hybrid post-quantum key exchange. Existing ssh and local connections need no changes or coordinated upgrade.

On the hub's machine, run `musubi hub --listen IP:PORT --advertise musubi://host:port` with an address the other machine can reach. In a second terminal there, run `musubi hub invite --single-use`. Keep the invitation private. It grants read and write access to **every hive on this hub**.

In your repo on the other machine, run `musubi create --hub musubi://host:port`, or `musubi join --hub musubi://host:port` for an existing hive. Paste the invitation when asked. Run `musubi hub clients` on the hub's machine to check that the new machine appears.

[All changes since 0.48.0](https://github.com/bos/jj-musubi/compare/v0.48.0...main)
