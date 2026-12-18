//! Planning strategies: the conditional plan, its TPAW arithmetic and the
//! withdrawal primitives it reads.
//!
//! - `withdrawal/` — strategy-agnostic withdrawal-domain primitives +
//!   recorded outputs (`MonthResult`, `RunResult`).
//! - `tpaw/` — selective port of `bengmathew/tpaw`'s withdrawal/allocation math
//!   (crate-private; the conditional plan is its only caller).
//! - `conditional_plan/` — the conditional controller.

pub mod conditional_plan;
pub(crate) mod tpaw;
pub mod withdrawal;
