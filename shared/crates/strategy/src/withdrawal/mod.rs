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
pub mod pooled;
pub mod result;

use cashflow::{MfnWindow, YearMonth};
use domain::time::Timestamp;

/// Months elapsed from `start_at` to turn `t`, asserting the turn falls within
/// `horizon_months`. The shared body of a withdrawal strategy's
/// `month_offset`.
pub fn month_offset(start_at: Timestamp, t: Timestamp, horizon_months: usize) -> usize {
    let m = t.months_since(start_at) as usize;
    assert!(
        m < horizon_months,
        "turn t is outside horizon (start_at={:?}, horizon_months={}, m={})",
        start_at,
        horizon_months,
        m
    );
    m
}

/// The single-month `MfnWindow` that, fed to `CashflowView::net_income_at_mfn`,
/// returns this turn's live net income at index `[0]` (v3.0.0 cashflow→score
/// seam). The window origin is the strategy's `start_at` year-month and the
/// offset is `m = month_offset(start_at, t, …)`, so `net_income_at_mfn(window)[0]`
/// reads month `m`'s income — the exact slot the frozen `income_by_mfn[m]` held.
/// On a hazard-free path the two are byte-identical (Pass-1 parity); on a hazard
/// path the live read reflects the in-path income change (a stopped salary, a
/// started EI / CPP-D stream), which the frozen array cannot.
pub fn single_month_window_at(start_at: Timestamp, m: usize) -> MfnWindow {
    MfnWindow {
        start_mfn: m,
        len: 1,
        origin: YearMonth::from_date(start_at.date()),
    }
}
