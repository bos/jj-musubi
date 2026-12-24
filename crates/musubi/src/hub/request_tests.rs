//! Command-side errors and deadlines, using the same transport as the hub service.

#![allow(clippy::unwrap_used)]

use super::*;

pub(crate) fn connection(network: &MemoryNetwork, dir: &Path) -> Connection {
    Connection {
        transport: Arc::new(network.connect()),
        place: Place::Local(dir.to_owned()),
    }
}

#[tokio::test(start_paused = true)]
async fn a_missing_local_hub_fails_before_waiting_for_a_connection() {
    let dir = musubi_testutil::tempdir();
    // Both a directory that was never a hub and one whose hub has stopped.
    for marked in [false, true] {
        if marked {
            HubSettings::default().save(dir.path()).unwrap();
        }
        let before = tokio::time::Instant::now();
        let result = connect(dir.path().to_str().unwrap(), Duration::from_secs(60)).await;
        assert_eq!(tokio::time::Instant::now(), before);
        let err = result.err().expect("no hub is listening");
        assert_eq!(
            err.to_string(),
            format!("no hub is serving {}", dir.path().display())
        );
        let network = MemoryNetwork::new(0, MAX_PAYLOAD);
        let connection = connection(&network, dir.path());
        assert_eq!(connection.out_of_reach().await, Some(err.to_string()));
    }
}

#[tokio::test(start_paused = true)]
async fn hub_requests_report_missing_responders_and_refusals() {
    let network = MemoryNetwork::new(0, MAX_PAYLOAD);
    let connection = connection(&network, Path::new("/unused"));
    let err = ask_within(
        &connection,
        "test-hub",
        HubWideRequest::List { after: None },
        Duration::from_secs(1),
    )
    .await
    .unwrap_err();
    assert_eq!(err.to_string(), "no hub is serving at test-hub");

    let server = network.connect();
    let mut requests = server.subscribe(&rpc_subject(HUB_TOKEN)).await.unwrap();
    let answer = async {
        let request = requests.next().await.unwrap();
        assert!(matches!(
            Envelope::decode(&request.payload).unwrap(),
            HubWideRequest::List { after: None }
        ));
        server
            .publish(
                &request.reply.unwrap(),
                Envelope::encode(HubWideReply::Error("hub refused the request".to_owned()))
                    .unwrap()
                    .into(),
            )
            .await
            .unwrap();
    };
    let (result, ()) = tokio::time::timeout(Duration::from_secs(2), async {
        tokio::join!(
            ask_within(
                &connection,
                "test-hub",
                HubWideRequest::List { after: None },
                Duration::from_secs(1)
            ),
            answer,
        )
    })
    .await
    .expect("the request must reach its responder");
    assert_eq!(result.unwrap_err().to_string(), "hub refused the request");
}

#[tokio::test(start_paused = true)]
async fn hub_requests_obey_the_callers_deadline() {
    let network = MemoryNetwork::new(0, MAX_PAYLOAD);
    let connection = connection(&network, Path::new("/unused"));
    // A listener receives the request but never answers it.
    let _requests = network
        .connect()
        .subscribe(&rpc_subject(HUB_TOKEN))
        .await
        .unwrap();
    let before = tokio::time::Instant::now();
    let limit = Duration::from_secs(7);
    let err = ask_within(
        &connection,
        "test-hub",
        HubWideRequest::List { after: None },
        limit,
    )
    .await
    .unwrap_err();
    assert_eq!(tokio::time::Instant::now() - before, limit);
    assert_eq!(err.to_string(), "asking the hub");
    assert!(matches!(
        err.downcast_ref::<TransportError>(),
        Some(TransportError::Timeout)
    ));
}

/// The limit fits any one summary exactly, but neither two summaries nor one complete
/// description. Exercise the client and server together over a small transport.
#[tokio::test]
async fn listings_cross_pages_and_oversized_replies_report_an_error() {
    use musubi_hub::hub_dir::HubDir;
    use musubi_jj::objects::Backend;

    let dir = musubi_testutil::tempdir();
    let mut hubs = HubDir::open(dir.path()).unwrap();
    let names = ["a".repeat(80), "b".repeat(80), "c".repeat(80)];
    let mut ids =
        ["first", "second", "third"].map(|name| hubs.create(name, Backend::Simple).unwrap());
    ids.sort_unstable();
    for (id, name) in ids.iter().rev().zip(&names) {
        hubs.rename(id.as_str(), name).unwrap();
    }
    let limit = Envelope::encode(HubWideReply::Hives {
        hives: hubs.summaries_after(None).take(1).collect(),
        more: true,
    })
    .unwrap()
    .len();
    let huge = hubs.create(&"x".repeat(limit), Backend::Simple).unwrap();
    drop(hubs);
    let network = MemoryNetwork::new(0, limit);
    let hub = HubServer::open(dir.path()).unwrap();
    let (ready, listening) = oneshot::channel();
    tokio::spawn(hub.run(Arc::new(network.connect()), move || {
        ready.send(()).unwrap();
    }));
    listening.await.unwrap();
    let connection = connection(&network, dir.path());
    // Even the name is too large. Removing by id must still confirm the deletion.
    let remove = HubWideRequest::Remove {
        name: huge.to_string(),
        immediately: true,
    };
    let timeout = Duration::from_secs(5);
    let reply = ask_within(&connection, "test-hub", remove, timeout)
        .await
        .unwrap();
    assert_eq!(reply, HubWideReply::Changed(None));

    let listing = crate::list::list_over(&connection, "test-hub")
        .await
        .unwrap();
    assert_eq!(
        listing.into_iter().map(|h| h.name).collect::<Vec<_>>(),
        names
    );
    let resolve = HubWideRequest::Resolve {
        name: names[0].clone(),
    };
    let err = ask_within(&connection, "test-hub", resolve, Duration::from_secs(5))
        .await
        .unwrap_err();
    assert_eq!(err.to_string(), "the hub's answer is too large to send");

    let rename = HubWideRequest::Rename {
        name: "a".to_owned(),
        to: "short".to_owned(),
    };
    let reply = ask_within(&connection, "test-hub", rename, timeout)
        .await
        .unwrap();
    assert_eq!(reply, HubWideReply::Changed(Some(names[0].clone())));
}

/// The hub-wide client refuses incomplete and overlong activity replies and accepts
/// the next complete reply.
#[tokio::test(start_paused = true)]
async fn activity_requests_survive_malformed_replies() {
    use musubi_hub::activity::HiveActivity;
    use musubi_hub::activity::HubActivity;

    let network = MemoryNetwork::new(0, MAX_PAYLOAD);
    let connection = connection(&network, Path::new("/unused"));
    let server = network.connect();
    let mut requests = server.subscribe(&rpc_subject(HUB_TOKEN)).await.unwrap();
    let activity = HubWideReply::Activity(HubActivity {
        version: "0.1.0".to_owned(),
        uptime: 42,
        hives: vec![HiveActivity {
            id: "hive-id".to_owned().into(),
            name: "renamed".to_owned(),
            head: Some(5),
            traffic: Default::default(),
            failure: None,
            recent: vec![],
            machines: vec![],
        }],
    });
    let good = Envelope::encode(activity.clone()).unwrap();
    let mut overlong = good.clone();
    overlong.push(0);
    for (payload, valid) in [
        (good[..good.len() - 1].to_vec(), false),
        (overlong, false),
        (good, true),
    ] {
        let answer = async {
            let request = requests.next().await.unwrap();
            assert_eq!(
                Envelope::<HubWideRequest>::decode(&request.payload).unwrap(),
                HubWideRequest::Activity
            );
            server
                .publish(&request.reply.unwrap(), payload.into())
                .await
                .unwrap();
        };
        let start = tokio::time::Instant::now();
        let (reply, ()) = tokio::time::timeout(Duration::from_secs(2), async {
            tokio::join!(
                ask_within(
                    &connection,
                    "test-hub",
                    HubWideRequest::Activity,
                    Duration::from_secs(1),
                ),
                answer,
            )
        })
        .await
        .expect("the request must reach its responder");
        assert_eq!(tokio::time::Instant::now(), start, "the reply timed out");
        if valid {
            assert_eq!(reply.unwrap(), activity);
        } else {
            assert!(reply.is_err());
        }
    }
}
