//! Planning strategies: the conditional plan, its TPAW arithmetic, the withdrawal
//! primitives and the housing products they read.
//!
//! - `withdrawal/` — strategy-agnostic withdrawal-domain primitives +
//!   recorded outputs (`MonthResult`, `RunResult`).
//! - `tpaw/` — selective port of `bengmathew/tpaw`'s withdrawal/allocation math.
//! - `conditional_plan/` — the conditional controller.
//! - `housing/` — the housing product and mortgage arithmetic.

pub mod conditional_plan;
pub(crate) mod tpaw;
pub mod withdrawal;
