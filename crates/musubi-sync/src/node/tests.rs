//! Recovery decisions outside the protocol model: the daemon pauses only a copy whose
//! history cannot be repaired by another sync. Error context must not change that decision.

use super::history_lost;
use musubi_jj::node::NodeError;
use musubi_transport::TransportError;

#[test]
fn permanent_history_loss_survives_error_context() {
    for cause in [
        NodeError::UnreachableHistory,
        NodeError::RewrittenRealization,
    ] {
        let error = anyhow::Error::new(cause);
        assert!(history_lost(&error), "{error:#}");
        let error = error
            .context("applying the hub's reply")
            .context("sync failed");
        assert!(history_lost(&error), "{error:#}");
    }
}

#[test]
fn retryable_errors_do_not_pause_a_copy() {
    for error in [
        anyhow::Error::new(TransportError::Timeout),
        anyhow::Error::new(TransportError::Disconnected),
        anyhow::Error::new(NodeError::BeforeJoin("older operation".into())),
        anyhow::Error::new(NodeError::Io {
            path: "operation".into(),
            source: std::io::Error::from(std::io::ErrorKind::PermissionDenied),
        }),
        // The classification follows the typed cause, not a peer's or an I/O error's text.
        anyhow::anyhow!(NodeError::UnreachableHistory.to_string()),
    ] {
        let error = error.context("sync failed");
        assert!(!history_lost(&error), "{error:#}");
    }
}

/// A repeated head needs no probe. Advancing it needs just the
/// last edge, but moving it back must still enforce both reachability checks.
#[test]
fn history_checks_only_walk_new_history() -> anyhow::Result<()> {
    // 2 and 5 are siblings. 3 descends from 2, and 4 merges 3 and 5.
    let ids = [0, 1, 2, 3, 4, 5].map(|id| super::OpId::new(vec![id]));
    let mut history = super::HistoryChecks::default();
    let mut check = |head, base, pushed| {
        let mut calls = vec![];
        history.check(
            &ids[0],
            std::slice::from_ref(&ids[head]),
            &ids[base],
            Some(&ids[pushed]),
            |_| true,
            |a, b| {
                calls.push((a.clone(), b.clone()));
                Ok(if b == &ids[5] {
                    a == b || a <= &ids[1]
                } else {
                    a <= b || b == &ids[4]
                })
            },
        )?;
        Ok::<_, anyhow::Error>(calls)
    };
    let pair = |a: usize, b: usize| (ids[a].clone(), ids[b].clone());
    assert!(check(3, 0, 3)?.is_empty());
    assert_eq!(check(3, 1, 1)?, [pair(1, 3)]);
    assert_eq!(check(3, 1, 2)?, [pair(2, 3)]);
    assert!(check(3, 1, 2)?.is_empty());
    assert_eq!(check(4, 1, 2)?, [pair(3, 4)]);
    assert_eq!(check(2, 1, 2)?, [pair(4, 2), pair(1, 2)]);
    assert!(check(1, 1, 2).is_err());
    // Move the base witness back to 2, leaving the push witness at 4. Extending 2 says
    // nothing about whether the other branch of the merge survived.
    check(4, 1, 5)?;
    check(2, 1, 1)?;
    assert!(check(3, 1, 5).is_err());
    Ok(())
}
