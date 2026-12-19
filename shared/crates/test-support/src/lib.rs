//! Test-fixture crate — dev-dependency only.
//!
//! Depends on `domain` and nothing else. It must never appear in a production (normal)
//! dependency graph.

pub mod time;

pub use time::*;
