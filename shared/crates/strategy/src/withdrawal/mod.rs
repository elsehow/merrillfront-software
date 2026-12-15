//! Strategy-agnostic withdrawal-domain primitives + result types.
//!
//! Shared between concrete withdrawal strategies. Each strategy provides
//! its own precompute shape and per-turn orchestrator; the leaf math
//! (drain primitives, ceiling/floor, contributions-and-withdrawals,
//! allocation) and the recorded result records (`MonthResult`,
//! `RunResult`) live here.
//!
//! ## Why `withdrawal/`, not `common/`?
//!
//! The folder is named after its **action domain** so that future
//! action domains — `annuity/` (v0.11), `disability/` (v0.12),
//! `insurance/` etc. — sit as parallel siblings rather than being
//! absorbed into a generic "common" bucket. The naming also makes
//! the boundary explicit: `withdrawal/` primitives are consumed by
//! strategies that emit `WithdrawalDecision` / allocation `Action`s;
//! cross-domain modifiers (e.g. `GuyttonKlingerGuardrails`, which
//! adjusts withdrawal targets) live alongside concrete withdrawal
//! strategies, not under another domain folder.
//!
//! ## Phase 1d.9 — leaf-hoist only, no trait
//!
//! 1d.9 hoists `run_common.rs` + the recorded-output structs out of
//! `tpaw/` into this folder. It does **not** introduce a
//! `WithdrawalKernel` trait that abstracts over per-turn orchestrators.
//! Rationale: with one concrete strategy (TPAW) in tree, the trait
//! would be designed for a hypothetical second consumer; with two
//! (post-1d.10), the trait can be designed against concrete
//! duplication. Defer the decision to 1d.10.
//!
//! Direct property tests at the `withdrawal/` layer are also deferred
//! to 1d.10, when two consumers are visible and the right specification
//! surface is obvious. The proptest blocks that already live in
//! `common.rs::tests` (relocated from `tpaw/run_common.rs::tests`)
//! continue to gate these primitives until then.
//!
//! ## Phase 1d.10 — deferral close-out
//!
//! The two deferrals captured above are now resolved:
//!
//! - **`WithdrawalKernel` trait:** declined. See
//!   [ADR 0008](../../../../docs/architecture/decisions/0008-no-withdrawal-kernel-trait.md).
//!   Each strategy keeps its own per-turn function; the shared math
//!   stays as free functions here.
//! - **Direct primitive proptests on `withdrawal/common`:** landed in
//!   1d.10 Task 6. Proptest blocks at the bottom of
//!   [`common`](common)`::tests` cover
//!   `apply_contributions_and_withdrawals`, `apply_allocation`,
//!   `apply_withdrawal_ceiling_and_floor` against randomized inputs.
//!
//! ## Upstream provenance
//!
//! See [`SYNC.md`](SYNC.md).

pub mod common;
pub mod pooled;
pub mod result;

use cashflow::{MfnWindow, YearMonth};
use domain::time::Timestamp;

/// Months elapsed from `start_at` to turn `t`, asserting the turn falls within
/// `horizon_months`. The shared body of every withdrawal strategy's
/// `month_offset` (TPAW / SPAW / PlanScheduleWithdrawal).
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
