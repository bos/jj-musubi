//! The presence rule as musubi computes it (`musubi_jj::presence`) against the Lean model's
//! executable form, through the oracle (docs/internals/conformance.md, "Presence"): for
//! random histories, the copies present at every operation, with each one's latest work that
//! no forget saw, and the name it last recorded (`NameIs`), are what the model says.

#![allow(clippy::unwrap_used)]

use std::collections::BTreeSet;
use std::convert::Infallible;

use hegel::TestCase;
use hegel::generators as gs;
use musubi_jj::presence::Kind;
use musubi_jj::presence::Presence;
use serde_json::Value;
use serde_json::json;

use crate::oracle::Oracle;

/// How many copies and operations a history has at most: enough for a copy's work to race
/// forgets of it from two sides, and for merges of merges; and how many names copies record,
/// few, so that records on two lines of history differ and agree.
const COPIES: u64 = 3;
const OPS: usize = 12;
const NAMES: u64 = 3;

/// An operation: its parents, all earlier, and what it is to presence, as musubi makes
/// operations: work by one copy, which may record its name, or a forget of some, never both.
#[derive(Debug)]
struct Op {
    parents: Vec<usize>,
    work: Option<u64>,
    name: Option<u64>,
    forgets: BTreeSet<u64>,
}

/// Drawn as one value, so a failure prints the history once, as the operations it has.
#[hegel::composite]
fn history(tc: &TestCase) -> Vec<Op> {
    let len = tc.draw(gs::integers::<usize>().min_value(1).max_value(OPS));
    let copy = || gs::integers::<u64>().max_value(COPIES - 1);
    (0..len)
        .map(|x| {
            let parents = if x == 0 {
                BTreeSet::new()
            } else {
                tc.draw(
                    gs::btree_sets(gs::integers::<usize>().max_value(x - 1))
                        .min_size(1)
                        .max_size(x.min(3)),
                )
            };
            // No work is the ordinary operation: it forgets nothing either, once shrunk.
            let work = tc.draw(gs::optional(copy()));
            let (forgets, name) = if work.is_none() {
                (tc.draw(gs::btree_sets(copy()).max_size(2)), None)
            } else {
                let name = gs::integers::<u64>().max_value(NAMES - 1);
                (BTreeSet::new(), tc.draw(gs::optional(name)))
            };
            Op {
                parents: parents.into_iter().collect(),
                work,
                name,
                forgets,
            }
        })
        .collect()
}

/// Each operation's copies, as `Presence::merge` and `Presence::apply` compute them from the
/// parents'.
fn computed(ops: &[Op]) -> Vec<Presence<usize>> {
    let is_ancestor = |a: &usize, b: &usize| -> Result<bool, Infallible> {
        let mut stack = vec![*b];
        while let Some(x) = stack.pop() {
            if x == *a {
                return Ok(true);
            }
            stack.extend(ops[x].parents.iter().filter(|&&p| p >= *a));
        }
        Ok(false)
    };
    let mut presences: Vec<Presence<usize>> = vec![];
    for (x, op) in ops.iter().enumerate() {
        let parents: Vec<(usize, &Presence<usize>)> =
            op.parents.iter().map(|&p| (p, &presences[p])).collect();
        // Names as single digits, which order as the numbers they stand for.
        let kind = Kind {
            work: op.work.map(|k| k.to_string()),
            forgets: op.forgets.iter().map(u64::to_string).collect(),
            name: op.name.map(|n| n.to_string()),
            ..Kind::default()
        };
        let presence = Presence::merge(&parents, is_ancestor)
            .unwrap()
            .apply(&x, &kind);
        presences.push(presence);
    }
    presences
}

#[hegel::test(profile = "presence")]
fn conformance(tc: TestCase) {
    let ops = tc.draw(history());
    let computed = computed(&ops);
    let ops: Vec<Value> = ops
        .iter()
        .map(|op| {
            json!({"parents": op.parents, "work": op.work, "forgets": op.forgets, "name": op.name})
        })
        .collect();
    let rows = Oracle::rows(
        &json!({"op": "presence", "ops": ops}),
        "presence",
        ops.len(),
    );
    // Both sides enumerate copies and latest work in order. Compare the complete
    // rows so a missing name or a duplicate copy cannot disappear in decoding.
    assert_eq!(computed.len(), rows.len());
    for (x, (presence, row)) in computed.iter().zip(rows).enumerate() {
        let copies: Vec<_> = presence
            .copies()
            .map(|key| {
                json!({
                    "copy": key.parse::<u64>().unwrap(),
                    "latest": presence.latest(key).unwrap(),
                    "name": presence.recorded_name(key).map(|name| name.parse::<u64>().unwrap()),
                })
            })
            .collect();
        assert_eq!(Value::Array(copies), row, "at operation {x}");
    }
}
