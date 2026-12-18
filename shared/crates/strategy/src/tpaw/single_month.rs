//! Per-turn TPAW math: takes balance + returns + precompute, returns the
//! month's outcome (balance ending, withdrawals, stock allocation).
//!
//! Verbatim port from upstream `~/Projects/tpaw/src/lib/simulate/run/run_tpaw.rs`
//! (the helper functions + `run_tpaw_expected` + `run_tpaw_normal`). Rename
//! is applied throughout — every reference to upstream's "discretionary"
//! (in the per-bucket sense) becomes "flexible"; every "general" becomes
//! "discretionary":
//!
//! | Upstream TPAW                                            | Ours                                       |
//! |----------------------------------------------------------|--------------------------------------------|
//! | `ExpensesScale.discretionary`                            | `ExpensesScale.flexible`                   |
//! | `NpvSpendingScaledAndConstrainedToWealth.discretionary`  | `flexible`                                 |
//! | `NpvSpendingScaledAndConstrainedToWealth.general`        | `discretionary`                            |
//! | `MonthResult.withdrawals_discretionary`                  | `withdrawals_flexible`                     |
//! | `MonthResult.withdrawals_general`                        | `withdrawals_discretionary`                |
//! | `TpawExpectedRunData.elasticity_of_extra_withdrawal_goals_wrt_wealth` | `elasticity_of_flexible_goals_wrt_wealth` |
//! | parameter `current_month_discretionary_expense`          | `current_month_flexible_expense`           |
//!
//! Upstream's debug-snapshot instrumentation (CSV dump scaffolding) is
//! omitted; that's upstream tooling, not strategy logic.

use super::precompute::{TpawNpvApprox, TpawPerMonthEntry};
use crate::withdrawal::common::{
    AccountForWithdrawal, TargetWithdrawals, apply_allocation, apply_contributions_and_withdrawals,
    apply_withdrawal_ceiling_and_floor,
};
#[cfg(test)]
use crate::withdrawal::result::RunResult;
use crate::withdrawal::result::{MonthResult, SingleMonthOutcomePublic};

#[derive(Clone, Copy, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct TpawExpectedRunData {
    pub(crate) wealth_starting: f64,
    /// Elasticity of flexible-goal spending (= upstream `extra_withdrawal_goals`)
    /// with respect to total wealth. Drives normal-run scaling.
    pub(crate) elasticity_of_flexible_goals_wrt_wealth: f32,
    pub(crate) elasticity_of_legacy_goals_wrt_wealth: f32,
}

/// Output of [`compute_tpaw_expected_run_data`]: the per-month expected-run
/// anchor data.
pub(crate) struct TpawExpectedRunOutput {
    /// Per-month expected-run data (wealth + elasticities) consumed by every
    /// normal run.
    pub(crate) expected_data: Vec<TpawExpectedRunData>,
}

#[derive(Clone, Copy, Debug)]
struct ExpensesScale {
    flexible: f32,
    legacy: f32,
}

#[derive(Clone, Copy, Debug)]
struct NpvSpendingScaledAndConstrainedToWealth {
    flexible: f64,
    legacy: f64,
    discretionary: f64,
}

#[derive(Clone, Copy, Debug)]
struct PrecomputationAtStart {
    wealth: f64,
    expenses_scale: ExpensesScale,
    npv_constrained: NpvSpendingScaledAndConstrainedToWealth,
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn precomputation_at_start(
    balance_starting: f64,
    npv: &TpawNpvApprox,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
) -> PrecomputationAtStart {
    let wealth = balance_starting + npv.income_without_current_month + current_month_income;

    let expenses_scale = if is_expected_run {
        ExpensesScale {
            flexible: 1.0,
            legacy: 1.0,
        }
    } else {
        let erd = expected_run_data.expect("normal-run TPAW requires expected-run data");
        let pct_increase = if erd.wealth_starting == 0.0 {
            0.0_f32
        } else {
            (wealth / erd.wealth_starting) as f32 - 1.0
        };
        ExpensesScale {
            flexible: (1.0 + pct_increase * erd.elasticity_of_flexible_goals_wrt_wealth).max(0.0),
            legacy: (1.0 + pct_increase * erd.elasticity_of_legacy_goals_wrt_wealth).max(0.0),
        }
    };

    let mut account = AccountForWithdrawal::new(wealth);
    // Essential first — discarded result, just consumes budget.
    account
        .withdraw(npv.essential_expenses_without_current_month + current_month_essential_expense);
    let scaled_flexible_pv = (npv.flexible_expenses_without_current_month
        + current_month_flexible_expense)
        * (expenses_scale.flexible as f64);
    let flexible_constrained = account.withdraw(scaled_flexible_pv);
    let legacy_constrained = account.withdraw(npv.legacy_exact * (expenses_scale.legacy as f64));
    let discretionary_constrained = account.balance;

    PrecomputationAtStart {
        wealth,
        expenses_scale,
        npv_constrained: NpvSpendingScaledAndConstrainedToWealth {
            flexible: flexible_constrained,
            legacy: legacy_constrained,
            discretionary: discretionary_constrained,
        },
    }
}

#[inline]
fn get_expected_run_data(
    stock_allocation: f32,
    legacy_stock_allocation: f32,
    wealth_at_start: f64,
    npv_constrained: &NpvSpendingScaledAndConstrainedToWealth,
) -> TpawExpectedRunData {
    let elasticity_of_wealth_wrt_stocks: f32 = if wealth_at_start == 0.0 {
        // Degenerate-case fallback: average of the three α values
        // (flexible/legacy/discretionary all weighted equally). Matches
        // upstream run_tpaw.cu lines 337-339.
        (legacy_stock_allocation + stock_allocation + stock_allocation) / 3.0
    } else {
        let legacy_in_stocks = npv_constrained.legacy * (legacy_stock_allocation as f64);
        let flex_and_legacy =
            npv_constrained.flexible * (stock_allocation as f64) + legacy_in_stocks;
        let all_in_stocks =
            npv_constrained.discretionary * (stock_allocation as f64) + flex_and_legacy;
        (all_in_stocks / wealth_at_start) as f32
    };

    let elasticity_flexible = if elasticity_of_wealth_wrt_stocks == 0.0 {
        0.0
    } else {
        stock_allocation / elasticity_of_wealth_wrt_stocks
    };
    let elasticity_legacy = if elasticity_of_wealth_wrt_stocks == 0.0 {
        0.0
    } else {
        legacy_stock_allocation / elasticity_of_wealth_wrt_stocks
    };

    TpawExpectedRunData {
        wealth_starting: wealth_at_start,
        elasticity_of_flexible_goals_wrt_wealth: elasticity_flexible,
        elasticity_of_legacy_goals_wrt_wealth: elasticity_legacy,
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn get_target_withdrawals(
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    cumulative_1_plus_g_over_1_plus_r: f32,
    expenses_scale_flexible: f32,
    npv_constrained_discretionary: f64,
) -> TargetWithdrawals {
    TargetWithdrawals {
        essential: current_month_essential_expense,
        flexible: current_month_flexible_expense * (expenses_scale_flexible as f64),
        discretionary: npv_constrained_discretionary / (cumulative_1_plus_g_over_1_plus_r as f64),
    }
}

#[inline]
fn get_stock_allocation(
    stock_allocation_total_portfolio: f32,
    legacy_stock_allocation: f32,
    npv: &TpawNpvApprox,
    expenses_scale: ExpensesScale,
    balance_after_contributions_and_withdrawals: f64,
) -> f32 {
    // Mirrors run_tpaw.cu::_get_stock_allocation::fn.
    let savings_portfolio_balance = balance_after_contributions_and_withdrawals.max(0.00001);
    let mut account =
        AccountForWithdrawal::new(savings_portfolio_balance + npv.income_without_current_month);
    account.withdraw(npv.essential_expenses_without_current_month);
    let flexible = account
        .withdraw(npv.flexible_expenses_without_current_month * (expenses_scale.flexible as f64));
    let legacy = account.withdraw(npv.legacy_exact * (expenses_scale.legacy as f64));
    let discretionary = account.balance;

    let stocks_target = legacy * (legacy_stock_allocation as f64)
        + flexible * (stock_allocation_total_portfolio as f64)
        + discretionary * (stock_allocation_total_portfolio as f64);

    ((stocks_target / savings_portfolio_balance) as f32).clamp(0.0, 1.0)
}

#[derive(Clone, Copy, Debug)]
struct SingleMonthOutcome {
    balance_ending: f64,
    month_result: MonthResult,
    insufficient_funds: bool,
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn single_month(
    balance_starting: f64,
    ceiling_in: Option<f64>,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &TpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
    record_balance_start: f64,
    savings_stock_allocation: Option<f32>,
    planned: bool,
) -> (SingleMonthOutcome, Option<f64>) {
    let pre = precomputation_at_start(
        balance_starting,
        &precompute.npv_approx,
        current_month_income,
        current_month_essential_expense,
        current_month_flexible_expense,
        is_expected_run,
        expected_run_data,
    );

    let target_pre = get_target_withdrawals(
        current_month_essential_expense,
        current_month_flexible_expense,
        precompute.cumulative_1_plus_g_over_1_plus_r,
        pre.expenses_scale.flexible,
        pre.npv_constrained.discretionary,
    );

    let settle = |ceiling| {
        let target = apply_withdrawal_ceiling_and_floor(
            target_pre,
            current_month_flexible_expense,
            ceiling,
            None,
            true,
        );
        apply_contributions_and_withdrawals(balance_starting, current_month_income, target)
    };
    let ceiling = if planned {
        let allowance = settle(ceiling_in);
        Some(super::spending_policy::planned_ceiling(
            current_month_flexible_expense,
            allowance.withdrawals.flexible,
            ceiling_in,
        ))
    } else {
        ceiling_in
    };
    let acw = settle(ceiling);

    let stock_allocation = savings_stock_allocation.unwrap_or_else(|| {
        get_stock_allocation(
            precompute.stock_allocation_total_portfolio,
            precompute.legacy_stock_allocation,
            &precompute.npv_approx,
            pre.expenses_scale,
            acw.balance,
        )
    });

    let alloc = apply_allocation(
        stock_allocation,
        returns_stocks,
        returns_bonds,
        acw.balance,
        precompute.npv_approx.income_without_current_month,
    );

    let outcome = SingleMonthOutcome {
        balance_ending: alloc.balance,
        month_result: MonthResult {
            balance_start: record_balance_start,
            withdrawals_essential: acw.withdrawals.essential,
            withdrawals_flexible: acw.withdrawals.flexible,
            withdrawals_discretionary: acw.withdrawals.discretionary,
            // Pre-clamp prescribed discretionary (uvzl.11): the target BEFORE
            // `apply_withdrawal_ceiling_and_floor`. `TargetWithdrawals` is `Copy`,
            // so `target_pre` is still readable after the clamp consumed a copy.
            prescribed_discretionary: target_pre.discretionary,
            withdrawals_total: acw.withdrawals.total,
            from_savings_portfolio_rate: acw.withdrawals.from_savings_portfolio_rate,
            after_withdrawals_allocation_savings_portfolio: alloc.stock_allocation_percent,
            after_withdrawals_allocation_total_portfolio: alloc.stock_allocation_on_total_portfolio,
            spending_tilt: precompute.spending_tilt,
        },
        insufficient_funds: acw.insufficient_funds,
    };
    (outcome, ceiling)
}

/// Same spending and accounting step with an optional ACCOUNT/savings stock
/// share. This is not the precompute's total economic-portfolio weight: income
/// and essential reserves must not transform a declared account allocation.
/// The override enters before return application, including rate recovery.
#[cfg(test)]
#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn single_month_with_savings_allocation(
    balance_starting: f64,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &TpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
    savings_stock_allocation: Option<f32>,
) -> SingleMonthOutcomePublic {
    single_month_with_spending(
        balance_starting,
        current_month_income,
        current_month_essential_expense,
        current_month_flexible_expense,
        returns_stocks,
        returns_bonds,
        precompute,
        is_expected_run,
        expected_run_data,
        savings_stock_allocation,
        false,
    )
}

/// Decide spending and allocation together. Planned spending uses the first
/// settlement to set a ceiling for the final settlement.
#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn single_month_with_spending(
    balance_starting: f64,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &TpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
    savings_stock_allocation: Option<f32>,
    planned: bool,
) -> SingleMonthOutcomePublic {
    let (outer, ceiling) = single_month(
        balance_starting,
        None,
        current_month_income,
        current_month_essential_expense,
        current_month_flexible_expense,
        returns_stocks,
        returns_bonds,
        precompute,
        is_expected_run,
        expected_run_data,
        balance_starting,
        savings_stock_allocation,
        planned,
    );
    let final_outcome = if outer.month_result.from_savings_portfolio_rate.is_finite() {
        outer
    } else {
        // Rate recovery keeps the ceiling decided from the actual balance.
        let (inner, _) = single_month(
            0.000001,
            ceiling,
            current_month_income,
            current_month_essential_expense,
            current_month_flexible_expense,
            returns_stocks,
            returns_bonds,
            precompute,
            is_expected_run,
            expected_run_data,
            balance_starting,
            savings_stock_allocation,
            false,
        );
        SingleMonthOutcome {
            balance_ending: outer.balance_ending,
            month_result: MonthResult {
                from_savings_portfolio_rate: inner.month_result.from_savings_portfolio_rate,
                ..outer.month_result
            },
            insufficient_funds: outer.insufficient_funds,
        }
    };

    SingleMonthOutcomePublic {
        balance_ending: final_outcome.balance_ending,
        month_result: final_outcome.month_result,
        insufficient_funds: final_outcome.insufficient_funds,
    }
}

/// The opening snapshot of one expected month. Keeping this in the same core
/// lets conditional continuations change their cashflows/allocation at dated
/// forks without independently reimplementing TPAW's wealth or elasticity math.
pub(crate) fn expected_month_data(
    balance: f64,
    income: f64,
    essential: f64,
    flexible: f64,
    precompute: &TpawPerMonthEntry,
) -> TpawExpectedRunData {
    let pre = precomputation_at_start(
        balance,
        &precompute.npv_approx,
        income,
        essential,
        flexible,
        true,
        None,
    );
    get_expected_run_data(
        precompute.stock_allocation_total_portfolio,
        precompute.legacy_stock_allocation,
        pre.wealth,
        &pre.npv_constrained,
    )
}

/// Per-month `TpawExpectedRunData` (elasticity scaling factors) used by every
/// normal run: a deterministic run at the declared expected returns.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_tpaw_expected_run_data(
    current_portfolio_balance: f64,
    income_by_mfn: &[f64],
    essential_expenses_by_mfn: &[f64],
    flexible_expenses_by_mfn: &[f64],
    expected_returns_monthly_stocks: f32,
    expected_returns_monthly_bonds: f32,
    precompute: &[TpawPerMonthEntry],
) -> TpawExpectedRunOutput {
    let num_months = precompute.len();
    let mut expected_data: Vec<TpawExpectedRunData> = Vec::with_capacity(num_months);
    let mut balance = current_portfolio_balance;

    for m in 0..num_months {
        expected_data.push(expected_month_data(
            balance,
            income_by_mfn[m],
            essential_expenses_by_mfn[m],
            flexible_expenses_by_mfn[m],
            &precompute[m],
        ));

        let outcome = single_month_with_spending(
            balance,
            income_by_mfn[m],
            essential_expenses_by_mfn[m],
            flexible_expenses_by_mfn[m],
            expected_returns_monthly_stocks,
            expected_returns_monthly_bonds,
            &precompute[m],
            true,
            None,
            None,
            false,
        );
        balance = outcome.balance_ending;
    }

    TpawExpectedRunOutput { expected_data }
}

/// Run TPAW with constant expected returns. Produces `Vec<TpawExpectedRunData>`
/// (one per month) consumed by every normal run, plus the `RunResult`
/// (for diagnostics + tests).
/// Wraps `single_month` to recover from non-finite from_savings_portfolio_rate
/// (occurs when balance_starting == 0 — yields 0/0 = NaN or X/0 = Inf).
/// When non-finite, recompute the month using a tiny synthetic balance to
/// obtain a meaningful rate; keep all other outputs from the real call.
#[cfg(test)]
#[inline]
#[allow(clippy::too_many_arguments)]
fn single_month_with_rate_recovery(
    balance_starting: f64,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &TpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
) -> SingleMonthOutcomePublic {
    single_month_with_savings_allocation(
        balance_starting,
        current_month_income,
        current_month_essential_expense,
        current_month_flexible_expense,
        returns_stocks,
        returns_bonds,
        precompute,
        is_expected_run,
        expected_run_data,
        None,
    )
}

/// Run TPAW for one normal (Monte Carlo) path. Reads `expected_run_data`
/// produced by `run_tpaw_expected` to scale flexible/legacy spending.
///
/// `returns_by_month` is `&[(stocks, bonds)]` — paired monthly returns;
/// the caller chooses how to sample them (block bootstrap, etc.).
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_tpaw_normal(
    current_portfolio_balance: f64,
    income_by_mfn: &[f64],
    essential_expenses_by_mfn: &[f64],
    flexible_expenses_by_mfn: &[f64],
    returns_by_month: &[(f32, f32)],
    precompute: &[TpawPerMonthEntry],
    expected_run_data: &[TpawExpectedRunData],
) -> RunResult {
    let num_months = returns_by_month.len();
    debug_assert!(precompute.len() >= num_months);
    debug_assert!(expected_run_data.len() >= num_months);

    let mut months: Vec<MonthResult> = Vec::with_capacity(num_months);
    let mut balance = current_portfolio_balance;
    let mut num_insufficient_fund_months: u32 = 0;

    for m in 0..num_months {
        let balance_start_this_month = balance;
        let (rs, rb) = returns_by_month[m];
        let outcome = single_month_with_rate_recovery(
            balance,
            income_by_mfn[m],
            essential_expenses_by_mfn[m],
            flexible_expenses_by_mfn[m],
            rs,
            rb,
            &precompute[m],
            false,
            Some(&expected_run_data[m]),
        );
        balance = outcome.balance_ending;
        if outcome.insufficient_funds {
            num_insufficient_fund_months += 1;
        }
        let mut mr = outcome.month_result;
        mr.balance_start = balance_start_this_month;
        months.push(mr);
    }

    RunResult {
        months,
        ending_balance: balance,
        num_insufficient_fund_months,
    }
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_tpaw_expected(
    current_portfolio_balance: f64,
    income_by_mfn: &[f64],
    essential_expenses_by_mfn: &[f64],
    flexible_expenses_by_mfn: &[f64],
    expected_returns_monthly_stocks: f32,
    expected_returns_monthly_bonds: f32,
    precompute: &[TpawPerMonthEntry],
) -> (RunResult, Vec<TpawExpectedRunData>) {
    let num_months = precompute.len();
    let mut months: Vec<MonthResult> = Vec::with_capacity(num_months);
    let mut expected_data: Vec<TpawExpectedRunData> = Vec::with_capacity(num_months);
    let mut balance = current_portfolio_balance;
    let mut num_insufficient_fund_months: u32 = 0;

    for m in 0..num_months {
        let balance_start_this_month = balance;
        let pre = precomputation_at_start(
            balance,
            &precompute[m].npv_approx,
            income_by_mfn[m],
            essential_expenses_by_mfn[m],
            flexible_expenses_by_mfn[m],
            true,
            None,
        );
        expected_data.push(get_expected_run_data(
            precompute[m].stock_allocation_total_portfolio,
            precompute[m].legacy_stock_allocation,
            pre.wealth,
            &pre.npv_constrained,
        ));

        let outcome = single_month_with_rate_recovery(
            balance,
            income_by_mfn[m],
            essential_expenses_by_mfn[m],
            flexible_expenses_by_mfn[m],
            expected_returns_monthly_stocks,
            expected_returns_monthly_bonds,
            &precompute[m],
            true,
            None,
        );
        balance = outcome.balance_ending;
        if outcome.insufficient_funds {
            num_insufficient_fund_months += 1;
        }
        let mut mr = outcome.month_result;
        mr.balance_start = balance_start_this_month;
        months.push(mr);
    }

    (
        RunResult {
            months,
            ending_balance: balance,
            num_insufficient_fund_months,
        },
        expected_data,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::tpaw::precompute::{
        TpawByMfn, TpawPrecomputeRunInputs, TpawPrecomputeShared, precompute_tpaw_for_run,
    };

    #[allow(clippy::type_complexity)]
    fn make_inputs(
        num_months: usize,
        gamma: f32,
    ) -> (
        TpawPrecomputeShared,
        TpawPrecomputeRunInputs,
        Vec<TpawByMfn>,
        Vec<f64>,
        Vec<f64>,
        Vec<f64>,
    ) {
        let shared = TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: 0.04,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: gamma,
            legacy_target: 0.0,
        };
        let ri = TpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            expected_annual_stocks: 0.05,
            expected_annual_bonds: 0.02,
        };
        let pp: Vec<TpawByMfn> = (0..num_months)
            .map(|_| TpawByMfn {
                income: 0.0,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                consumption_gamma: gamma,
            })
            .collect();
        let zero = vec![0.0_f64; num_months];
        (shared, ri, pp, zero.clone(), zero.clone(), zero)
    }

    // ---- Ported unit tests from upstream run_tpaw::tests (with renames) ----

    // ---- Property tests ----

    use proptest::prelude::*;

    #[test]
    fn finite_outputs_for_typical_inputs() {
        let num_months = 12;
        let (shared, ri, pp, income, essential, flex) = make_inputs(num_months, 2.0);
        let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
        let (result, expected_data) = run_tpaw_expected(
            100_000.0,
            &income,
            &essential,
            &flex,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        assert_eq!(expected_data.len(), num_months);
        assert_eq!(result.months.len(), num_months);
        assert!(result.ending_balance.is_finite());
        for mr in &result.months {
            assert!(mr.balance_start.is_finite() && mr.balance_start >= 0.0);
            assert!(mr.withdrawals_total.is_finite() && mr.withdrawals_total >= 0.0);
            assert!(mr.after_withdrawals_allocation_savings_portfolio >= 0.0);
            assert!(mr.after_withdrawals_allocation_savings_portfolio <= 1.0 + 1e-5);
        }
    }

    #[test]
    fn normal_run_round_trip_matches_expected_when_returns_match() {
        // When the normal run uses the SAME returns as the expected run,
        // the output should match the expected run path closely.
        let num_months = 6;
        let (shared, ri, pp, income, essential, flex) = make_inputs(num_months, 2.0);
        let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
        let (expected_result, expected_data) = run_tpaw_expected(
            100_000.0,
            &income,
            &essential,
            &flex,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        let returns = vec![(ri.expected_monthly_stocks, ri.expected_monthly_bonds); num_months];
        let normal_result = run_tpaw_normal(
            100_000.0,
            &income,
            &essential,
            &flex,
            &returns,
            &pc,
            &expected_data,
        );
        let rel = (normal_result.ending_balance - expected_result.ending_balance).abs()
            / expected_result.ending_balance.abs().max(1.0);
        assert!(
            rel < 1e-4,
            "expected={} normal={}",
            expected_result.ending_balance,
            normal_result.ending_balance
        );
    }

    proptest! {
        // Balance ≥ 0 after every month of an expected-returns run with
        // non-negative inputs.
        #[test]
        fn balance_non_negative_post_month(
            num_months in 1usize..24,
            gamma in 1.0_f32..10.0,
            initial in 0.0_f64..1_000_000.0,
        ) {
            let (shared, ri, pp, income, essential, flex) = make_inputs(num_months, gamma);
            let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
            let (result, _) = run_tpaw_expected(
            initial,
                &income,
                &essential,
                &flex,
                ri.expected_monthly_stocks,
                ri.expected_monthly_bonds,
                &pc,
            );
            prop_assert!(result.ending_balance >= 0.0);
            for mr in &result.months {
                prop_assert!(mr.withdrawals_total >= 0.0);
            }
        }

        // Stock allocation always in [0, 1] across every month.
        #[test]
        fn stock_allocation_in_unit_interval(
            num_months in 1usize..24,
            gamma in 1.0_f32..10.0,
        ) {
            let (shared, ri, pp, income, essential, flex) = make_inputs(num_months, gamma);
            let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
            let (result, _) = run_tpaw_expected(
            100_000.0,
                &income,
                &essential,
                &flex,
                ri.expected_monthly_stocks,
                ri.expected_monthly_bonds,
                &pc,
            );
            for mr in &result.months {
                prop_assert!(
                    mr.after_withdrawals_allocation_savings_portfolio >= 0.0
                        && mr.after_withdrawals_allocation_savings_portfolio <= 1.0 + 1e-6
                );
            }
        }

        // Determinism: same inputs → same outputs across two runs.
        #[test]
        fn run_tpaw_expected_deterministic(
            num_months in 1usize..24,
            gamma in 1.0_f32..10.0,
        ) {
            let (shared, ri, pp, income, essential, flex) = make_inputs(num_months, gamma);
            let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
            let (r1, e1) = run_tpaw_expected(
            100_000.0,
                &income,
                &essential,
                &flex,
                ri.expected_monthly_stocks,
                ri.expected_monthly_bonds,
                &pc,
            );
            let (r2, e2) = run_tpaw_expected(
            100_000.0,
                &income,
                &essential,
                &flex,
                ri.expected_monthly_stocks,
                ri.expected_monthly_bonds,
                &pc,
            );
            prop_assert_eq!(r1.ending_balance, r2.ending_balance);
            prop_assert_eq!(e1.len(), e2.len());
            for (a, b) in e1.iter().zip(e2.iter()) {
                prop_assert_eq!(a.wealth_starting, b.wealth_starting);
                prop_assert_eq!(
                    a.elasticity_of_flexible_goals_wrt_wealth,
                    b.elasticity_of_flexible_goals_wrt_wealth
                );
            }
        }
    }
}
