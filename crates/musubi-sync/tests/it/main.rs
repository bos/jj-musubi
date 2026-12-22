//! The crate's integration tests, in one binary: each would otherwise be linked with
//! everything the crate depends on, again after every change to it.

#[path = "../support/hive_fixture.rs"]
mod hive_fixture;

mod faults;
mod gc;
mod lies;
mod network;
mod publication;
mod serve;
mod server;
mod transfer;
