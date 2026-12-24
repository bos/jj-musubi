//! A byte allowance shared by a listener's relays. Never wait for space while holding
//! bytes that another relay might itself be waiting for. Close the connection on overflow.

use std::io;
use std::sync::Arc;

use bytes::Bytes;
use tokio::sync::{OwnedSemaphorePermit, Semaphore, watch};

struct Session {
    pool: Arc<Semaphore>,
    exhausted: watch::Sender<bool>,
}

/// Empty for transports without a shared allowance.
#[derive(Clone, Default)]
pub(crate) struct Budget(Option<Arc<Session>>);

impl Budget {
    pub fn new(pool: Arc<Semaphore>, exhausted: watch::Sender<bool>) -> Self {
        Self(Some(Arc::new(Session { pool, exhausted })))
    }

    pub fn limited(&self) -> bool {
        self.0.is_some()
    }

    pub fn reserve(&self, len: usize) -> io::Result<Reservation> {
        let Some(session) = &self.0 else {
            return Ok(Reservation(None));
        };
        // Even an empty message occupies a queue slot with its own metadata.
        let size = u32::try_from(len.saturating_add(256)).unwrap_or(u32::MAX);
        match session.pool.clone().try_acquire_many_owned(size) {
            Ok(permit) => Ok(Reservation(Some(permit))),
            Err(_) => {
                session.exhausted.send_replace(true);
                Err(full())
            }
        }
    }
}

pub(crate) fn full() -> io::Error {
    io::Error::new(io::ErrorKind::OutOfMemory, "hub relay buffer limit reached")
}

pub(crate) struct Reservation(Option<OwnedSemaphorePermit>);

impl Reservation {
    /// A request may outlive its sender in the hub's queues. Keep its charge until
    /// the last clone or slice of the payload has gone away, even on cancellation.
    pub fn attach<T: AsRef<[u8]> + Into<Bytes> + Send + 'static>(self, data: T) -> Bytes {
        match self.0 {
            None => data.into(),
            Some(permit) => Bytes::from_owner(Charged {
                data,
                _permit: permit,
            }),
        }
    }
}

struct Charged<T> {
    data: T,
    _permit: OwnedSemaphorePermit,
}

impl<T: AsRef<[u8]>> AsRef<[u8]> for Charged<T> {
    fn as_ref(&self) -> &[u8] {
        self.data.as_ref()
    }
}
