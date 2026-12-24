//! An in-process network: what a hub's service and the connections it serves meet on, and,
//! with faults injected, what tests run nodes and hubs over.
//!
//! Faults are drawn from a seeded generator, so a failing run can be replayed from its seed.

use std::collections::HashMap;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering;
use std::time::Duration;

use async_trait::async_trait;
use bytes::Bytes;
use tokio::sync::mpsc;

use crate::Message;
use crate::Subscription;
use crate::Transport;
use crate::TransportError;
use crate::budget::{Budget, Reservation};
use crate::check_size;
use crate::subject_matches;

/// Per-message fault probabilities, in parts per million.
#[derive(Clone, Copy, Debug, Default)]
pub struct Faults {
    pub drop_ppm: u32,
    pub duplicate_ppm: u32,
    /// Chance that a message is held back by up to `max_delay`, reordering it with later
    /// ones.
    pub delay_ppm: u32,
    pub max_delay: Duration,
}

#[derive(Clone)]
struct Subscriber {
    budget: Budget,
    sender: mpsc::UnboundedSender<Message>,
}

// A bounded relay must also release the subject in the routing table when its
// subscription ends, even if nobody ever publishes again.
pub(super) struct Registration {
    state: Arc<Mutex<State>>,
    subject: String,
    sender: mpsc::UnboundedSender<Message>,
    _space: Reservation,
}

impl Drop for Registration {
    fn drop(&mut self) {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(subs) = state.subscriptions.get_mut(&self.subject) {
            subs.retain(|sub| !sub.sender.same_channel(&self.sender));
            if subs.is_empty() {
                state.subscriptions.remove(&self.subject);
            }
        }
    }
}

struct State {
    subscriptions: HashMap<String, Vec<Subscriber>>,
    faults: Faults,
    rng: u64,
}

impl State {
    /// xorshift64*: deterministic for a given seed, which is all tests need.
    fn next_ppm(&mut self) -> u32 {
        self.rng ^= self.rng >> 12;
        self.rng ^= self.rng << 25;
        self.rng ^= self.rng >> 27;
        (self.rng.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) as u32 % 1_000_000
    }
}

/// The shared medium that [`MemoryTransport`]s connect to.
#[derive(Clone)]
pub struct MemoryNetwork {
    state: Arc<Mutex<State>>,
    next_id: Arc<AtomicU64>,
    max_payload: usize,
}

impl MemoryNetwork {
    pub fn new(seed: u64, max_payload: usize) -> Self {
        Self {
            state: Arc::new(Mutex::new(State {
                subscriptions: HashMap::new(),
                faults: Faults::default(),
                rng: seed | 1,
            })),
            next_id: Arc::new(AtomicU64::new(1)),
            max_payload,
        }
    }

    pub fn set_faults(&self, faults: Faults) {
        self.state
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .faults = faults;
    }

    pub fn connect(&self) -> MemoryTransport {
        MemoryTransport {
            network: self.clone(),
            budget: Budget::default(),
            client: self.next_id.fetch_add(1, Ordering::Relaxed),
        }
    }

    fn deliver(&self, message: Message, source: &Budget) {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let faults = state.faults;
        // Subscriptions whose subscribers have gone away, as the inbox of a request given up
        // on does.
        state.subscriptions.retain(|_, subs| {
            subs.retain(|sub| !sub.sender.is_closed());
            !subs.is_empty()
        });
        let targets: Vec<Subscriber> = state
            .subscriptions
            .iter()
            .filter(|(pattern, _)| subject_matches(pattern, &message.subject))
            .flat_map(|(_, subs)| subs)
            .cloned()
            .collect();
        for target in targets {
            if state.next_ppm() < faults.drop_ppm {
                continue;
            }
            let copies = if state.next_ppm() < faults.duplicate_ppm {
                2
            } else {
                1
            };
            for _ in 0..copies {
                // Fan-out duplicates the strings and creates a queue entry per subscriber.
                // A reply originating on the hub also brings a new payload into the relay.
                let budget = if target.budget.limited() {
                    &target.budget
                } else {
                    source
                };
                let len = message.subject.len()
                    + message.reply.as_ref().map_or(0, String::len)
                    + if source.limited() {
                        0
                    } else {
                        message.payload.len()
                    };
                let Ok(space) = budget.reserve(len) else {
                    continue;
                };
                let mut copy = message.clone();
                copy.payload = space.attach(copy.payload);
                if state.next_ppm() < faults.delay_ppm && !faults.max_delay.is_zero() {
                    let delay = faults.max_delay.mul_f64(f64::from(state.next_ppm()) / 1e6);
                    let target = target.sender.clone();
                    tokio::spawn(async move {
                        tokio::time::sleep(delay).await;
                        // A receiver that has gone away just misses the message.
                        target.send(copy).ok();
                    });
                } else {
                    target.sender.send(copy).ok();
                }
            }
        }
    }

    fn has_subscribers(&self, subject: &str) -> bool {
        let state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state
            .subscriptions
            .iter()
            .filter(|(pattern, _)| subject_matches(pattern, subject))
            .any(|(_, subs)| subs.iter().any(|sub| !sub.sender.is_closed()))
    }
}

/// One client's connection to a [`MemoryNetwork`].
#[derive(Clone)]
pub struct MemoryTransport {
    pub(crate) budget: Budget,
    network: MemoryNetwork,
    client: u64,
}

impl MemoryTransport {
    /// Resolves once nothing that subscribes to `subject` now does any more: as when whoever
    /// sent a request, whose replies go to `subject`, has given up on it, or gone away with
    /// the connection it came over. At once, if nothing subscribes to it.
    pub fn unsubscribed(&self, subject: &str) -> impl Future<Output = ()> + Send + 'static {
        let senders: Vec<mpsc::UnboundedSender<Message>> = self
            .network
            .state
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .subscriptions
            .iter()
            .filter(|(pattern, _)| subject_matches(pattern, subject))
            .flat_map(|(_, subs)| subs.iter().map(|sub| sub.sender.clone()))
            .collect();
        async move {
            for sender in senders {
                sender.closed().await;
            }
        }
    }
}

#[async_trait]
impl Transport for MemoryTransport {
    fn max_payload(&self) -> usize {
        self.network.max_payload
    }

    async fn publish(&self, subject: &str, payload: Bytes) -> Result<(), TransportError> {
        check_size(&payload, self.network.max_payload)?;
        let message = Message {
            subject: subject.to_owned(),
            payload,
            reply: None,
            deadline: None,
        };
        self.network.deliver(message, &self.budget);
        Ok(())
    }

    async fn subscribe(&self, subject: &str) -> Result<Subscription, TransportError> {
        // Tokio allocates a block even for an idle channel (32 messages on 64-bit).
        // Include both copies of the subject, plus space for the task and registration.
        let space = self
            .budget
            .reserve(32 * size_of::<Message>() + 2 * subject.len() + 1024)
            .map_err(|_| TransportError::Disconnected)?;
        let (sender, receiver) = mpsc::unbounded_channel();
        let mut subscription = Subscription::new(receiver);
        if self.budget.limited() {
            subscription.registration = Some(Registration {
                state: self.network.state.clone(),
                subject: subject.to_owned(),
                sender: sender.clone(),
                _space: space,
            });
        }
        let mut state = self
            .network
            .state
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let subs = state.subscriptions.entry(subject.to_owned()).or_default();
        subs.retain(|sub| !sub.sender.is_closed());
        subs.push(Subscriber {
            sender,
            budget: self.budget.clone(),
        });
        Ok(subscription)
    }

    async fn request(
        &self,
        subject: &str,
        payload: Bytes,
        timeout: Duration,
    ) -> Result<Bytes, TransportError> {
        check_size(&payload, self.network.max_payload)?;
        if !self.network.has_subscribers(subject) {
            return Err(TransportError::NoResponders(subject.to_owned()));
        }
        let inbox = format!(
            "_INBOX.{}.{}",
            self.client,
            self.network.next_id.fetch_add(1, Ordering::Relaxed)
        );
        let mut replies = self.subscribe(&inbox).await?;
        let message = Message {
            subject: subject.to_owned(),
            payload,
            reply: Some(inbox.clone()),
            // On the real clock, which the threads that answer read: a test's paused Tokio
            // clock only ever runs ahead of it, so that a responder never lets go of a request
            // whose requester still waits.
            deadline: std::time::Instant::now().checked_add(timeout),
        };
        self.network.deliver(message, &self.budget);
        let reply = tokio::time::timeout(timeout, replies.next()).await;
        if replies.registration.is_none() {
            self.network
                .state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .subscriptions
                .remove(&inbox);
        }
        match reply {
            Ok(Some(message)) => Ok(message.payload),
            Ok(None) => Err(TransportError::Disconnected),
            Err(_) => Err(TransportError::Timeout),
        }
    }
}
