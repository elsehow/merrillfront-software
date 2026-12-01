//! Per-month and full-run result records.
//!
//! Strategy-agnostic: both TPAW (today) and SPAW (Phase 1d.10) emit
//! these shapes from their `single_month_with_rate_recovery` /
//! `run_*_expected` / `run_*_normal` functions.
//!
//! Selective port from upstream `~/Projects/tpaw/src/lib/simulate/run/run_result.rs`:
//! `MonthResult` + `RunResult` only. Upstream's `percentile_index` and
//! `collect_to_result_arrays` are *not* ported — see `SYNC.md`
//! "Omitted from the port" (consciously divergent aggregation per the
//! arch doc; canonical Rockafellar–Uryasev ES lands in Phase 2).
//!
//! `SingleMonthOutcomePublic` is the public-API return of the per-turn
//! orchestrator; it pairs the recorded `MonthResult` with the ending
//! balance + insufficient-funds flag.
//!
//! Field renames from upstream applied:
//!
//! | Upstream                              | Ours                              |
//! |---------------------------------------|-----------------------------------|
//! | `withdrawals_discretionary` (bucket)  | `withdrawals_flexible`            |
//! | `withdrawals_general` (bucket)        | `withdrawals_discretionary`       |
//!
//! Upstream provenance + SHA pin: see [`SYNC.md`](SYNC.md).

/// Output of one month's simulation. Public API: `act` translates
/// these into `Action::Withdrawal` + `Action::Allocation` emissions
/// for the path log.
#[derive(Clone, Copy, Debug)]
pub struct MonthResult {
    pub balance_start: f64,
    pub withdrawals_essential: f64,
    pub withdrawals_flexible: f64,
    pub withdrawals_discretionary: f64,
    /// The discretionary the plan *prescribed* — the pre-clamp `target.discretionary`
    /// fed into `apply_withdrawal_ceiling_and_floor`, before the clamp (and any
    /// funding shortfall) produced the realized `withdrawals_discretionary` above
    /// (uvzl.11 / Big-Study Design §5.2). A binding ceiling makes this exceed the
    /// realized value (the surplus the cap hides); a binding floor makes it fall
    /// below (the floor spends above the NPV-sustainable target). The strategy
    /// `act` lifts this onto `WithdrawalDecision::prescribed_discretionary` for
    /// the upside surplus-capacity axis.
    pub prescribed_discretionary: f64,
    pub withdrawals_total: f64,
    pub from_savings_portfolio_rate: f32,
    pub after_withdrawals_allocation_savings_portfolio: f32,
    pub after_withdrawals_allocation_total_portfolio: f32,
    pub spending_tilt: f32,
}

#[derive(Clone, Debug)]
pub struct RunResult {
    pub months: Vec<MonthResult>,
    pub ending_balance: f64,
    pub num_insufficient_fund_months: u32,
}

/// Public-API view of a single month's outcome — pairs the recorded
/// `MonthResult` with the ending balance + insufficient-funds flag.
/// Kept separate from each strategy's internal `SingleMonthOutcome` so
/// we can evolve the internal shape (e.g., adding debug telemetry)
/// without changing the public surface.
#[derive(Clone, Copy, Debug)]
pub struct SingleMonthOutcomePublic {
    pub balance_ending: f64,
    pub month_result: MonthResult,
    pub insufficient_funds: bool,
}
