//! Replay the observable boundaries of Authorization.lean. Nothing here schedules threads
//! by sleeping or guesses from response order which client won the file lock.

use super::tests::enrollment_request;
use super::*;
use crate::copy::conformance::oracle::Oracle;
use futures::FutureExt as _;
use serde_json::json;

type Action = (&'static str, usize);

#[cfg_attr(target_os = "illumos", ignore = "no Lean on illumos")]
#[test]
fn enrollment_conforms() -> anyhow::Result<()> {
    // All six merges of two sign/commit pairs, with withdrawal in every gap or absent.
    let mut schedules = 0;
    for single in [true, false] {
        for first in 0..3 {
            for second in first + 1..4 {
                let mut actions = vec![("sign", 1), ("commit", 1)];
                actions.insert(first, ("sign", 0));
                actions.insert(second, ("commit", 0));
                for gap in 0..=actions.len() {
                    let mut trace = actions.clone();
                    trace.insert(gap, ("withdraw", 0));
                    replay(single, &trace)?;
                    schedules += 1;
                }
                replay(single, &actions)?;
                schedules += 1;
            }
        }
        replay(
            single,
            &[("sign", 0), ("sign", 1), ("abort", 0), ("commit", 1)],
        )?;
    }
    assert_eq!(schedules, 72);
    Ok(())
}

fn replay(single: bool, actions: &[Action]) -> anyhow::Result<()> {
    let rows = Oracle::rows(
        &json!({
            "op": "authorization", "kind": "enroll", "single": single, "requests": actions
        }),
        "rows",
        actions.len(),
    );
    let dir = musubi_testutil::tempdir();
    let admin = Hub::open(dir.path())?;
    let (id, text) = admin.invite(single)?;
    let clients = [Hub::open(dir.path())?, Hub::open(dir.path())?];
    let mut signed = Vec::new();
    let mut pending = [None, None];
    let mut issued = Vec::new();
    for (index, (&(action, i), expected)) in actions.iter().zip(rows).enumerate() {
        let hub = &clients[i];
        match action {
            "sign" => {
                let request = enrollment_request(&text)?;
                if let Ok(result) = hub.sign_enrollment(request, None) {
                    pending[i] = Some(result);
                    signed.insert(0, i);
                }
            }
            "abort" | "commit" => {
                if let Some(mut request) = pending[i].take() {
                    signed.retain(|&j| j != i);
                    if action == "abort" {
                        // Expire after signing, before the locked check.
                        request.deadline = Some(tokio::time::Instant::now());
                    }
                    if let Ok(cert) = hub.commit_enrollment(request) {
                        issued.insert(0, (i, hash(&cert)));
                    }
                }
            }
            "withdraw" => {
                // The other process may already have spent it.
                let was_valid = !admin.invitations()?.is_empty();
                assert_eq!(admin.revoke_invite(&id).is_ok(), was_valid);
            }
            _ => unreachable!(),
        }
        let trace = &actions[..=index];
        let mut ids: Vec<_> = issued.iter().map(|(_, id)| id.clone()).collect();
        ids.sort();
        assert_eq!(
            admin
                .clients()?
                .into_iter()
                .map(|(id, _)| id)
                .collect::<Vec<_>>(),
            ids,
            "{trace:?}"
        );
        let invitations = admin.invitations()?;
        let valid = !invitations.is_empty();
        if valid {
            assert_eq!(invitations, [(id.clone(), single)], "{trace:?}");
        }
        let winners: Vec<_> = issued.iter().map(|(i, _)| i).collect();
        assert_eq!(
            json!({"valid": valid, "signed": signed, "issued": winners}),
            expected,
            "{trace:?}"
        );
    }
    Ok(())
}

#[cfg_attr(target_os = "illumos", ignore = "no Lean on illumos")]
#[tokio::test]
async fn revocation_conforms() -> anyhow::Result<()> {
    // Move admission past the admin command, then past the listener's observation.
    // Change another key while the first session is open, both with and without a
    // pending notification when its own revocation is published.
    for trace in [
        "sign commit publish admit removeOther notify service remove publish service admit",
        "sign commit publish admit removeOther notify remove publish publish service admit",
        "sign commit publish remove admit service publish service admit",
        "sign commit publish remove publish admit",
        "sign commit publish admit close remove publish admit",
        "sign withdraw commit publish admit",
    ] {
        let events: Vec<_> = trace.split_ascii_whitespace().collect();
        let rows = Oracle::rows(
            &json!({
                "op": "authorization", "kind": "tls", "events": events
            }),
            "rows",
            events.len(),
        );
        let dir = musubi_testutil::tempdir();
        let admin = Hub::open(dir.path())?;
        let (invitation, key) = admin.invite(false)?;
        let other = hash(&admin.enroll(enrollment_request(&key)?)?);
        let listener = Arc::new(Hub::open(dir.path())?);
        let mut id = String::new();
        let mut signed = None;
        let mut session = None;
        for (index, (&event, expected)) in events.iter().zip(rows).enumerate() {
            match event {
                "sign" => {
                    let request = admin.sign_enrollment(enrollment_request(&key)?, None)?;
                    id = hash(&request.certificate);
                    signed = Some(request);
                }
                "commit" => {
                    let result = admin.commit_enrollment(signed.take().expect("signed first"));
                    assert_eq!(expected["listed"], result.is_ok(), "{events:?}");
                    if let Ok(certificate) = result {
                        assert_eq!(hash(&certificate), id);
                    }
                }
                "withdraw" => admin.revoke_invite(&invitation)?,
                "publish" | "notify" => listener.reload_authorization().await?,
                "remove" => admin.revoke_client(&id)?,
                "removeOther" => admin.revoke_client(&other)?,
                "admit" => session = listener.watch_client(&id).ok(),
                "service" => {
                    let receiver = session.as_mut().expect("service an admitted stream");
                    if let Some(Err(_)) = listener.recheck_client(&id, receiver).now_or_never() {
                        session = None;
                    }
                }
                "close" => session = None,
                _ => unreachable!(),
            }
            let pending = session
                .as_ref()
                .map(watch::Receiver::has_changed)
                .transpose()?
                .unwrap_or(false);
            let listed = admin.clients()?.iter().any(|(client, _)| client == &id);
            assert_eq!(
                json!({"listed": listed, "cached": listener.authorized(&id),
                "open": session.is_some(), "pending": pending}),
                expected,
                "{:?}",
                &events[..=index]
            );
        }
    }
    Ok(())
}
