//! Time helpers: month-grain timestamps and turn schedules.
//!
//! `ts` / `monthly_turns` are re-exported from the leaf `test-support` crate
//! (ADR 0112) — one canonical definition workspace-wide.

use domain::time::Timestamp;
pub use test_support::{monthly_turns, ts};

use crate::{HORIZON, START};

/// The harness turn schedule — hard-bound to the harness `HORIZON`/`START`;
/// tests running a different horizon must call [`monthly_turns`] directly
/// (with strategies built on the parameterized `tpaw_with`/`spaw_with` cores).
pub fn horizon_turns() -> Vec<Timestamp> {
    monthly_turns(START, HORIZON)
}
