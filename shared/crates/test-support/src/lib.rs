//! LEAF test-fixture crate (ADR 0112) — dev-dependency only.
//!
//! Depends on `domain` (+ `rust_decimal`) and NOTHING else, so every crate in
//! the workspace — including `sim` and `strategy`, which sit *below* `testkit`
//! in the dependency graph — can consume it as a `[dev-dependencies]` entry.
//! It holds the tiny literal helpers that were previously re-defined per test
//! file (`monthly_turns` alone had ~36 drifting copies): date/timestamp
//! literals, money/decimal literals, and plain-`f64` order-statistics.
//!
//! `testkit` (the high-level fixture crate: households, chains, log builders,
//! runners) re-exports these, so testkit consumers see one namespace.
//!
//! It must NEVER appear in a production (normal) dependency graph.
//! Back-pointer: `docs/architecture/2026-05-10-rust-monorepo-design.md`
//! (testing discipline).

pub mod money;
pub mod stats;
pub mod time;

pub use money::*;
pub use stats::*;
pub use time::*;
