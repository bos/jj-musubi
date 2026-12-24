# Security

Report a vulnerability privately, through
[GitHub](https://github.com/bos/jj-musubi/security/advisories/new), not in a public issue.
Only the latest release gets fixes.

## What jj-musubi protects

Anyone authorized to connect to a hub can read and write every hive on it. A hub always serves
a local socket restricted to its own user. Other machines connect over ssh with a key allowed
only to run `musubi hub connect`, or over TLS with an authorized client certificate.

Enrollment and sync require TLS 1.3. Both peers offer only `X25519MLKEM768` through rustls
and AWS-LC. This combines X25519 and ML-KEM-768 for key exchange. Certificate signatures
remain classical ECDSA. Neither endpoint accepts a classical-only key exchange.

A 48-word invitation contains two checksummed groups of 24 words. One encodes the hub's
certificate fingerprint and the other a random enrollment secret. The client checks the pin
before sending the secret, generates its own key and proves possession. The hub checks the
secret before processing the certificate request and again when it authorizes the client.
Without a client certificate a connection can only attempt enrollment.

Run `musubi hub invite --single-use` locally for each new machine. The hub consumes the
invitation when it issues the certificate, even if the reply is lost. Without that flag, an
invitation is reusable. The hub stores only a tag and lookup id for each new secret.
`musubi status` never displays invitations.

Invitations have no time limit. Revoke invitations a lost machine knows before revoking
its client certificates, or it can enroll again. Check for clients enrolled in the meantime.
Treat client access as lasting until revoked. The listener reloads authorization on admission,
on file notifications and periodically while sessions are open. A handshake in progress may
still succeed before the reload. Sessions close when they process the change, with no fixed
deadline. Work the hub has accepted may still finish.

TLS and ssh access are independent. Removing an ssh key leaves existing ssh sessions open.
To cut off access immediately, stop the hub, terminate the machine's ssh sessions and revoke
both forms of access before restarting.

A power loss or restoring an old backup can bring back revoked clients and spent invitations.
The hub replaces authorization as a whole without forcing it to disk. Keep the hub offline
while [checking or replacing TLS state](docs/guides/manage.md#replace-or-move-a-hub).

The listener limits simultaneous handshakes, anonymous enrollments and authenticated sessions
separately. Authentication and enrollment share one ten-second deadline. If the hub cannot
read valid authorization, it requests cancellation of TLS sessions and pauses new accepts
until the file recovers. Local socket and ssh service continue. There is no plaintext network
mode.

TLS sync connections share a 256 MiB allowance for relay buffers, including queued messages
and an allowance for metadata. A connection that runs out of space closes. This limit excludes
other memory such as TLS state and repository operations. One machine can use all the slots
or buffer space. Restrict network access to the machines that need it.
