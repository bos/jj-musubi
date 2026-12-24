//! Can two nodes keep disagreeing if each repeatedly gets to poll, take one
//! step and have the hub handle its request, even if the active node restarts
//! between turns and every push reply and notification is lost?

use std::collections::{HashMap, HashSet};

use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cut {
    LostPollReply,
    AfterPoll,
    BeforeDelivery,
    AfterDelivery,
}

#[derive(Clone, Copy, Debug)]
struct Turn {
    node: usize,
    cut: Cut,
}

impl Turn {
    fn run(self, world: &mut World) {
        let poll = world.net_len();
        world.poll(self.node);
        if self.cut == Cut::LostPollReply {
            world.deliver(poll);
        } else {
            world.round_trip(poll);
            if self.cut != Cut::AfterPoll {
                let next = world.net_len();
                world.node_step(self.node, 0);
                if self.cut == Cut::AfterDelivery && world.net_len() > next {
                    world.deliver(next);
                }
            }
        }
        world.check_invariants();
        world.crash_node(self.node);
        world.net.clear();
        world.check_invariants();
    }
}

// At each boundary both cores are fresh, with no private realization plan.
// No old messages can be delivered. Keep the graph, hub and every repository
// including its accepted base, which the Lean state alone doesn't capture.
fn key(world: &World) -> Value {
    let mut state = world.state_json();
    state["bases"] = json!(world.repos.iter().map(|r| r.base).collect::<Vec<_>>());
    state
}

fn agreed(world: &World) -> bool {
    let head = world.hub_head();
    if !(0..2).all(|n| *world.heads(n) == BTreeSet::from([head])) {
        return false;
    }
    let graph = world.univ.borrow();
    assert_eq!(graph.ancestors(head).len(), graph.parents.len());
    true
}

struct State {
    path: Vec<Turn>,
    edges: Vec<(Turn, usize)>,
    done: bool,
}

// Replay a shortest path from scratch to avoid copying shared stores or
// needing a test-only clone of NodeCore. A size limit fails the test.
fn explore(edits: &[(usize, Op)]) -> Vec<State> {
    let start = || {
        let mut w = World::new(2, None);
        for &(n, parent) in edits {
            w.user_op(n, parent, 1);
        }
        w
    };
    let mut ids = HashMap::from([(key(&start()), 0)]);
    let mut graph = vec![State {
        path: vec![],
        edges: vec![],
        done: false,
    }];
    let mut i = 0;
    while i < graph.len() {
        for node in 0..2 {
            use Cut::{AfterDelivery, AfterPoll, BeforeDelivery, LostPollReply};
            for cut in [LostPollReply, AfterPoll, BeforeDelivery, AfterDelivery] {
                let turn = Turn { node, cut };
                let mut path = graph[i].path.clone();
                path.push(turn);
                let mut world = start();
                for t in &path {
                    t.run(&mut world);
                }
                let done = agreed(&world);
                assert!(!graph[i].done || done, "agreement lost after {path:?}");
                let dest = *ids.entry(key(&world)).or_insert_with(|| {
                    assert!(graph.len() < 1000, "state limit reached at {path:?}");
                    graph.push(State {
                        path,
                        edges: vec![],
                        done,
                    });
                    graph.len() - 1
                });
                graph[i].edges.push((turn, dest));
            }
        }
        i += 1;
    }
    graph
}

// Search for a closed walk, not just a simple cycle. The two peers may get
// their turns on different loops through the same state.
fn cycle(graph: &[State], service: Cut) -> Option<(&[Turn], Vec<Turn>)> {
    for (start, state) in graph.iter().enumerate().filter(|(_, s)| !s.done) {
        let mut pending = vec![(start, 0u8, Vec::new())];
        let mut seen = HashSet::new();
        while let Some((at, served, path)) = pending.pop() {
            if !seen.insert((at, served)) {
                continue;
            }
            for &(turn, dest) in &graph[at].edges {
                if graph[dest].done {
                    continue;
                }
                let mut next = path.clone();
                next.push(turn);
                let mask = if turn.cut == service {
                    1 << turn.node
                } else {
                    0
                };
                if dest == start && (served | mask) == 3 {
                    return Some((&state.path, next));
                }
                pending.push((dest, served | mask, next));
            }
        }
    }
    None
}

#[test]
fn repeated_service_rules_out_disagreement_cycles() {
    for edits in [&[(0, 0)][..], &[(0, 0), (1, 0)], &[(0, 0), (0, 1), (1, 0)]] {
        let graph = explore(edits);
        // Negative control. Both peers can poll forever without pushing.
        assert!(cycle(&graph, Cut::AfterPoll).is_some());
        if let Some((prefix, repeating)) = cycle(&graph, Cut::AfterDelivery) {
            panic!("edits {edits:?}, prefix {prefix:?}, repeating {repeating:?}");
        }
        assert!(graph.iter().any(|s| s.done));
    }
}
