//! LEAF test-fixture crate — dev-dependency only.
//!
//! Depends on `domain` (+ `rust_decimal`) and NOTHING else, so every crate in
//! the workspace can consume it as a `[dev-dependencies]` entry.
//! It holds the tiny literal helpers that were previously re-defined per test
//! file (`monthly_turns` alone had ~36 drifting copies): date/timestamp
//! literals, money/decimal literals, and plain-`f64` order-statistics.
//!
//! It must NEVER appear in a production (normal) dependency graph.

pub mod money;
pub mod stats;
pub mod time;

pub use money::*;
pub use stats::*;
pub use time::*;
