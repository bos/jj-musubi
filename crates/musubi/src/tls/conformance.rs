//! Replay the observable boundaries of Authorization.lean. Nothing here schedules threads
//! by sleeping or guesses from response order which client won the file lock.

use super::tests::enrollment_request;
use super::*;
use crate::copy::conformance::oracle::Oracle;
use futures::FutureExt as _;
use hegel::TestCase;
use hegel::generators as gs;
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

// Always race at least three signed requests. Each new CSR has its own number, even
// when another request on the same hub handle is still waiting to commit.
#[hegel::composite]
fn enrollment_history(tc: &TestCase) -> Vec<Action> {
    let count = tc.draw(gs::integers::<usize>().min_value(3).max_value(8));
    let mut pending = vec![0, 1, 2];
    let mut actions = vec![("sign", 0), ("sign", 1), ("sign", 2)];
    let mut next = 3;
    while next < count || !pending.is_empty() {
        if next < count && (pending.is_empty() || tc.draw(gs::booleans())) {
            actions.push(("sign", next));
            pending.push(next);
            next += 1;
        } else {
            let slot = tc.draw(gs::integers::<usize>().max_value(pending.len() - 1));
            let end = tc.draw(gs::sampled_from(vec!["commit", "abort"]));
            actions.push((end, pending.remove(slot)));
        }
    }
    if tc.draw(gs::booleans()) {
        let gap = tc.draw(
            gs::integers::<usize>()
                .min_value(3)
                .max_value(actions.len() - 1),
        );
        actions.insert(gap, ("withdraw", 0));
    }
    actions
}

#[cfg_attr(target_os = "illumos", ignore = "no Lean on illumos")]
#[hegel::test(profile = "slow-cases")]
fn generated_enrollment_conforms(tc: TestCase) {
    let single = tc.draw_named("single use", gs::booleans());
    let actions = tc.draw(enrollment_history());
    replay(single, &actions).expect("replay enrollment history");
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
    let mut pending = Vec::new();
    let mut issued = Vec::new();
    for (index, (&(action, i), expected)) in actions.iter().zip(rows).enumerate() {
        let hub = &clients[i % clients.len()];
        match action {
            "sign" => {
                let request = enrollment_request(&text)?;
                if let Ok(result) = hub.sign_enrollment(request, None) {
                    pending.insert(0, (i, result));
                }
            }
            "abort" | "commit" => {
                // A sign attempted after withdrawal or consumption has nothing to finish.
                if let Some(slot) = pending.iter().position(|(j, _)| *j == i) {
                    let (_, mut request) = pending.remove(slot);
                    let fingerprint = hash(&request.certificate);
                    if action == "abort" {
                        // Expire after signing, before the locked check.
                        request.deadline = Some(tokio::time::Instant::now());
                    }
                    if let Ok(cert) = hub.commit_enrollment(request) {
                        assert_eq!(hash(&cert), fingerprint, "{:?}", &actions[..=index]);
                        issued.insert(0, (i, fingerprint));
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
        let signed: Vec<_> = pending.iter().map(|(i, _)| i).collect();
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
        replay_session(&events).await?;
    }
    Ok(())
}

// Vary how many notifications are coalesced, serviced, or abandoned by closing the
// stream. Each notify reloads an unrelated edit while the tracked membership is current.
#[hegel::composite]
fn session_history(tc: &TestCase) -> Vec<&'static str> {
    let mut events = vec!["sign", "commit", "publish", "admit"];
    let steps = gs::sampled_from(vec!["other", "service", "publish", "reconnect"]);
    for step in tc.draw(gs::vecs(steps).min_size(1).max_size(12)) {
        match step {
            "other" => events.extend(["removeOther", "notify"]),
            "reconnect" => events.extend(["close", "publish", "admit"]),
            _ => events.push(step),
        }
    }
    // A handshake can reload before removal but finish admission afterwards.
    if tc.draw(gs::booleans()) {
        events.extend(["close", "publish", "remove", "admit"]);
    } else {
        events.push("remove");
    }
    if tc.draw(gs::booleans()) {
        events.push("service");
    }
    if tc.draw(gs::booleans()) {
        events.push("removeOther");
    }
    events.push("publish");
    if tc.draw(gs::booleans()) {
        events.extend(["removeOther", "notify"]);
    }
    // Even a redundant reload must leave the wake pending. One service turn closes
    // the session, and the revoked certificate cannot open the next one.
    events.extend(["publish", "service", "admit"]);
    events
}

#[cfg_attr(target_os = "illumos", ignore = "no Lean on illumos")]
#[hegel::test(profile = "slow-cases")]
fn generated_revocation_conforms(tc: TestCase) {
    let events = tc.draw(session_history());
    crate::block_on(replay_session(&events)).expect("replay TLS session history");
}

async fn replay_session(events: &[&str]) -> anyhow::Result<()> {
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
    let mut others = Vec::new();
    for _ in events.iter().filter(|&&event| event == "removeOther") {
        others.push(hash(&admin.enroll(enrollment_request(&key)?)?));
    }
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
            "removeOther" => admin.revoke_client(&others.pop().expect("another client"))?,
            "admit" => {
                assert!(session.is_none(), "session already open: {events:?}");
                session = listener.watch_client(&id).ok();
            }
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
    assert!(session.is_none(), "revoked session still open: {events:?}");
    Ok(())
}
