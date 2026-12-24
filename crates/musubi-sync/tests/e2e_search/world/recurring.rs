//! Keep losing messages while each machine gets opportunities to work. No fresh
//! edits or history rewrites after the initial commits. Each of those commits
//! must stay visible wherever it has been seen. Only an idle round ends the search.

use std::collections::BTreeSet;
use std::time::Instant;

use musubi_core::message::Head;
use musubi_core::message::HeadKind;
use musubi_core::message::Reply;
use musubi_core::message::Request;
use musubi_core::node::Step;

use super::Setup;
use super::World;
use crate::coverage;
use crate::coverage::fired;

enum Turn {
    LostPoll,
    LostAcceptance,
    Realized,
    Progress,
    Idle,
}

impl World {
    /// One poll and at most one policy step, including the daemon's idle maintenance.
    /// An unanswered request ends the turn. No other errors are expected here.
    fn try_turn(&mut self, m: usize, lose_poll: bool) -> anyhow::Result<Turn> {
        let member = &self.fx.hive.members[m];
        let poll = member.adapter.poll(&member.core)?;
        self.deliver(m, poll, lose_poll)?;
        if lose_poll {
            fired("lost:poll");
            return Ok(Turn::LostPoll);
        }
        let member = &mut self.fx.hive.members[m];
        member.adapter.before_sync()?;
        match member.core.step(&mut member.adapter)? {
            Step::Idle if !member.adapter.when_idle(&member.core)? => Ok(Turn::Idle),
            Step::Idle | Step::Advanced(_) | Step::Merged => Ok(Turn::Progress),
            Step::Realized(_) => Ok(Turn::Realized),
            Step::Send(request) => {
                let Request::Push { new, .. } = &request else {
                    self.deliver(m, request, false)?;
                    return Ok(Turn::Progress);
                };
                // No other writer between this poll and push. Check what the hub
                // actually published, then lose both the reply and every notification.
                let seq = self.hub_seq() + 1;
                let head = new.clone();
                let handled = self.fx.hive.handle(request)?;
                assert_eq!(
                    handled.publish,
                    Some(Head {
                        seq,
                        head: head.clone()
                    })
                );
                assert!(matches!(
                    handled.reply, Reply::Head { kind: HeadKind::Accepted, seq: s, head: h }
                        if s == seq && h == head
                ));
                assert_eq!(self.fx.hive.hub.store().head(), (seq, &head));
                fired("lost:reply");
                fired("lost:new_acceptance");
                fired("lost:notifications");
                Ok(Turn::LostAcceptance)
            }
        }
    }

    fn turn(&mut self, m: usize, lose_poll: bool) -> Turn {
        self.observe_operation_sources(m);
        let input = self.git_record_input(m);
        let result = self.try_turn(m, lose_poll);
        self.finish_git_record_input(m, input);
        let turn = result.unwrap_or_else(|err| {
            self.fail(&format!(
                "{}: partial sync failed: {err:#}",
                self.machine(m)
            ))
        });
        let what = match turn {
            Turn::LostPoll => "lost poll reply",
            Turn::LostAcceptance => "lost acceptance and notifications",
            Turn::Realized => "realized",
            Turn::Progress => "another step",
            Turn::Idle => "idle",
        };
        self.record(format!("{}: {what}", self.machine(m)));
        self.record_merges(m);
        turn
    }

    /// Read every native head without letting jj merge them. A commit becoming
    /// visible on another copy adds a retention obligation there too.
    fn retain_commits(&self, m: usize, commits: &BTreeSet<String>, seen: &mut BTreeSet<String>) {
        let visible: BTreeSet<_> = self
            .op_heads(m)
            .iter()
            .flat_map(|head| self.view_at(m, head).commits)
            .map(|commit| commit.id)
            .filter(|id| commits.contains(id))
            .collect();
        if let Some(id) = seen.difference(&visible).next() {
            self.fail(&format!("{} lost commit {id}", self.machine(m)));
        }
        *seen = visible;
    }
}

pub(crate) fn run(setup: Setup, schedule: &[(usize, usize)], count: usize, stopped: u64) {
    let started = Instant::now();
    let mut world = crate::begin_case(setup);
    let mut seen = vec![BTreeSet::new(); setup.nodes];
    for (m, mine) in seen.iter_mut().enumerate() {
        for _ in 0..count {
            world.commit(m, 0, m);
            let id = world.inspect_jj(m, &["log", "--no-graph", "-r", "@-", "-T", "commit_id"]);
            assert!(!id.is_empty() && mine.insert(id));
        }
    }
    let commits: BTreeSet<_> = seen.iter().flatten().cloned().collect();
    assert_eq!(commits.len(), setup.nodes * count);
    let set_up = started.elapsed();
    let mut crashed = vec![false; setup.nodes];
    let mut accepted = 0;
    let mut losses = 0;
    // Alternate a round with one lost poll and a round where every poll gets
    // through. Every peer gets at least 32 opportunities even in the worst case.
    // This is a test budget, not a bound on the protocol.
    for round in 0..64 {
        let mut idle = true;
        let (first, missed) = schedule[round / 2 % schedule.len()];
        for offset in 0..setup.nodes {
            let m = (first + offset) % setup.nodes;
            let lose_poll = round % 2 == 0 && m == missed;
            let turn = world.turn(m, lose_poll);
            match turn {
                Turn::LostPoll => losses += 1,
                Turn::LostAcceptance => accepted += 1,
                Turn::Realized if !crashed[m] => {
                    crashed[m] = true;
                    let pending = world.crash(m, true, (stopped >> m) & 1);
                    assert!(pending > 0, "no realization to interrupt");
                    fired("crash:writes_in_flight");
                }
                Turn::Realized | Turn::Progress | Turn::Idle => {}
            }
            idle &= matches!(turn, Turn::Idle);
            world.retain_commits(m, &commits, &mut seen[m]);
            world.check_imports(m);
        }
        if idle {
            let walked = started.elapsed();
            assert!(losses >= 2 && accepted >= 2);
            assert!(crashed.iter().all(|yes| *yes));
            assert!(coverage::reached("crash:cache_removed"));
            let (seq, head) = world.fx.hive.hub.store().head();
            for (m, member) in world.fx.hive.members.iter().enumerate() {
                let known = member.core.known();
                assert_eq!((known.seq, &known.head), (seq, head));
                assert_eq!(seen[m], commits);
            }
            world.check_before_clean_sync();
            crate::finish_case(setup, &world, started, set_up, walked);
            return;
        }
    }
    world.fail("no idle round in 64 rounds with recurring faults");
}
