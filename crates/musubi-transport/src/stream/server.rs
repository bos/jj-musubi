//! Relaying one client's stream to the hub's transport.

use std::collections::HashSet;
use std::io;
use std::sync::Arc;
use std::time::Duration;

use bytes::Bytes;
use tokio::io::AsyncRead;
use tokio::io::AsyncReadExt as _;
use tokio::io::AsyncWrite;
use tokio::io::AsyncWriteExt as _;
use tokio::io::BufReader;
use tokio::sync::Notify;
use tokio::sync::Semaphore;
use tokio::sync::mpsc;
use tokio::sync::mpsc::error::TrySendError;
use tokio::task::JoinSet;

use super::MAX_QUEUED;
use super::MAX_REQUESTS;
use super::MAX_SUBSCRIPTIONS;
use super::frame::FRAME_OVERHEAD;
use super::frame::Frame;
use super::frame::NO_RESPONDERS;
use super::frame::OTHER;
use super::frame::TIMED_OUT;
use super::frame::invalid;
use super::frame::read_bounded;
use super::frame::write_frames;
use super::greeting::GREETING;
use super::greeting::GREETING_TIMEOUT;
use crate::MemoryTransport;
use crate::Transport;
use crate::TransportError;
use crate::budget::Budget;

/// The longest a request relayed for a client may take, whatever the client asked for.
const MAX_REQUEST_TIMEOUT: Duration = Duration::from_secs(3600);

enum Finished {
    Subscription(u64),
    Request(u64, Frame),
}

impl Finished {
    fn apply(
        self,
        subscriptions: &mut HashSet<u64>,
        requests: &mut HashSet<u64>,
        out: &mpsc::Sender<Bytes>,
        budget: &Budget,
        stopped_reading: &Notify,
    ) {
        match self {
            Self::Subscription(sid) => {
                subscriptions.remove(&sid);
            }
            Self::Request(id, frame) => {
                // The peer may send another call as soon as it reads this reply.
                requests.remove(&id);
                queue(out, budget, stopped_reading, &frame);
            }
        }
    }
}

/// All connections served by this relay share one byte allowance for frames,
/// subscriptions and messages in transit to or from the hub.
#[derive(Clone)]
pub struct BoundedRelay {
    transport: MemoryTransport,
    pool: Arc<Semaphore>,
}

impl BoundedRelay {
    pub fn new(transport: MemoryTransport, bytes: usize) -> Self {
        Self {
            transport,
            pool: Arc::new(Semaphore::new(bytes)),
        }
    }

    pub async fn serve(
        &self,
        reader: impl AsyncRead + Send + Unpin,
        writer: impl AsyncWrite + Send + Unpin,
    ) -> io::Result<()> {
        let mut transport = self.transport.clone();
        let (exhausted, mut signal) = tokio::sync::watch::channel(false);
        transport.budget = Budget::new(self.pool.clone(), exhausted);
        let budget = transport.budget.clone();
        let result = tokio::select! {
            result = relay(Arc::new(transport), reader, writer, budget) => result,
            _ = signal.changed() => Err(crate::budget::full()),
        };
        // A failed subscription can end the relay in the same poll as the signal.
        if *signal.borrow() {
            Err(crate::budget::full())
        } else {
            result
        }
    }
}

/// Serves one connection to the hub, relaying what the other side sends through
/// `transport`, which reaches the hub's service, until either side closes it. Requests are
/// relayed as they come, without waiting for earlier ones' replies.
pub async fn serve(
    transport: Arc<dyn Transport>,
    reader: impl AsyncRead + Send + Unpin,
    writer: impl AsyncWrite + Send + Unpin,
) -> io::Result<()> {
    relay(transport, reader, writer, Budget::default()).await
}

async fn relay(
    transport: Arc<dyn Transport>,
    reader: impl AsyncRead + Send + Unpin,
    mut writer: impl AsyncWrite + Send + Unpin,
    budget: Budget,
) -> io::Result<()> {
    let limit = transport.max_payload();
    writer.write_all(GREETING).await?;
    writer
        .write_u32(u32::try_from(limit).unwrap_or(u32::MAX))
        .await?;
    writer.flush().await?;
    let mut reader = BufReader::new(reader);
    let mut greeting = [0; GREETING.len()];
    tokio::time::timeout(GREETING_TIMEOUT, reader.read_exact(&mut greeting))
        .await
        .map_err(|_| io::Error::new(io::ErrorKind::TimedOut, "the client did not greet"))??;
    if &greeting != GREETING {
        return Err(invalid(
            "what connected is not a musubi client, or speaks another version of its protocol",
        ));
    }
    let (out, frames) = mpsc::channel(MAX_QUEUED);
    let stopped_reading = Arc::new(Notify::new());
    // Subscriptions and requests in progress, which end with the connection.
    let mut tasks = JoinSet::<Finished>::new();
    let mut subscriptions = HashSet::new();
    let mut requests = HashSet::new();
    let relay = async {
        loop {
            let frame = {
                // Keep partial reads alive while a call completes: recreating this future
                // could drop bytes already consumed by read_exact and misread the next frame.
                let reading = read_bounded(&mut reader, limit + FRAME_OVERHEAD, &budget);
                tokio::pin!(reading);
                loop {
                    tokio::select! {
                        frame = &mut reading => break frame?,
                        Some(done) = tasks.join_next(), if !tasks.is_empty() => {
                            done.map_err(io::Error::other)?.apply(
                                &mut subscriptions, &mut requests, &out, &budget, &stopped_reading,
                            );
                        }
                    }
                }
            };
            let Some(frame) = frame else { return Ok(()) };
            while let Some(done) = tasks.try_join_next() {
                done.map_err(io::Error::other)?.apply(
                    &mut subscriptions,
                    &mut requests,
                    &out,
                    &budget,
                    &stopped_reading,
                );
            }
            match frame {
                Frame::Sub { sid, subject } => {
                    if subscriptions.len() >= MAX_SUBSCRIPTIONS {
                        return Err(invalid(format!(
                            "the client exceeded {MAX_SUBSCRIPTIONS} subscriptions"
                        )));
                    }
                    if !subscriptions.insert(sid) {
                        return Err(invalid(format!("duplicate subscription id {sid}")));
                    }
                    let mut subscription = transport
                        .subscribe(&subject)
                        .await
                        .map_err(io::Error::other)?;
                    let budget = budget.clone();
                    let (out, stopped_reading) = (out.clone(), stopped_reading.clone());
                    tasks.spawn(async move {
                        while let Some(message) = subscription.next().await {
                            let frame = Frame::Msg {
                                sid,
                                subject: message.subject,
                                reply: message.reply,
                                payload: message.payload,
                            };
                            if !queue(&out, &budget, &stopped_reading, &frame) {
                                break;
                            }
                        }
                        Finished::Subscription(sid)
                    });
                }
                // Delivery is best effort: what can't be published is lost, as on the way.
                Frame::Pub { subject, payload } => {
                    transport.publish(&subject, payload).await.ok();
                }
                Frame::Req {
                    id,
                    timeout,
                    subject,
                    payload,
                } => {
                    if requests.len() >= MAX_REQUESTS {
                        return Err(invalid(format!(
                            "the client exceeded {MAX_REQUESTS} requests in flight"
                        )));
                    }
                    if !requests.insert(id) {
                        return Err(invalid(format!("duplicate request id {id}")));
                    }
                    let request = budget.reserve(subject.len() + 1024)?;
                    let transport = transport.clone();
                    tasks.spawn(async move {
                        let _request = request;
                        let timeout = timeout.min(MAX_REQUEST_TIMEOUT);
                        let frame = match transport.request(&subject, payload, timeout).await {
                            Ok(payload) => Frame::Reply { id, payload },
                            Err(err) => failure(id, err),
                        };
                        Finished::Request(id, frame)
                    });
                }
                frame => {
                    return Err(invalid(format!(
                        "a client sent the hub's frame, {}",
                        frame.kind()
                    )));
                }
            }
        }
    };
    tokio::select! {
        result = relay => result,
        result = write_frames(writer, frames) => result,
        () = stopped_reading.notified() => Err(io::Error::other(format!(
            "the client fell {MAX_QUEUED} frames behind; it may have vanished"
        ))),
    }
}

/// Queues `frame` for the client, returning whether the connection carries on: it doesn't
/// once it has closed, or once too many frames wait for the client.
fn queue(
    out: &mpsc::Sender<Bytes>,
    budget: &Budget,
    stopped_reading: &Notify,
    frame: &Frame,
) -> bool {
    let Ok(space) = budget.reserve(frame.encoded_len()) else {
        return false;
    };
    match out.try_send(space.attach(frame.encode())) {
        Ok(()) => true,
        Err(TrySendError::Full(_)) => {
            stopped_reading.notify_one();
            false
        }
        Err(TrySendError::Closed(_)) => false,
    }
}

fn failure(id: u64, err: TransportError) -> Frame {
    let (code, message) = match err {
        TransportError::Timeout => (TIMED_OUT, String::new()),
        TransportError::NoResponders(_) => (NO_RESPONDERS, String::new()),
        err => (OTHER, err.to_string()),
    };
    Frame::Fail { id, code, message }
}
