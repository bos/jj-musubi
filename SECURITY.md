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

Revoking an invitation prevents new enrollments. Revoking a client certificate ends its
connections and refuses reconnects. Revoke invitations that machine knows too, or it can
enroll again.

The listener limits simultaneous handshakes, anonymous enrollments and authenticated sessions
separately. Authentication and enrollment share one ten-second deadline. If the hub cannot
read valid authorization, it closes TLS sessions and pauses admission until the file recovers.
Local socket and ssh service continue. There is no plaintext network mode.
