//! Strategy-agnostic withdrawal-domain primitives + result types.
//!
//! The leaf math (drain primitives, ceiling/floor,
//! contributions-and-withdrawals, allocation) and the recorded result records
//! (`MonthResult`, `RunResult`) live here, shared by the TPAW arithmetic and
//! the conditional plan. There is no `WithdrawalKernel` trait: each strategy
//! keeps its own per-turn function and the shared math stays as free
//! functions. Property tests of the primitives are at the bottom of
//! [`common`](common)`::tests`.

pub mod common;
pub mod result;
