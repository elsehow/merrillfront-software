//! Per-turn SPAW math: takes balance + returns + precompute, returns
//! the month's outcome. Plus the `#[cfg(test)]`-gated per-run drivers
//! (`run_spaw_expected`, `run_spaw_normal`) used by intra-crate tests.
//!
//! Verbatim port from upstream `~/Projects/tpaw/src/lib/simulate/run/run_spaw.rs`
//! with our vocabulary mapping applied (`discretionary` (bucket) →
//! `flexible`; `general` (bucket) → `discretionary`).
//!
//! ## Runtime/test-scope split
//!
//! - **Runtime, in src/:** `precomputation_at_start`, `get_target_withdrawals`,
//!   `single_month`, `single_month_with_rate_recovery`,
//!   `compute_spaw_expected_run_data`. Consumed by `SpawStrategy::act`,
//!   `fold_portfolio`, and `init_path`.
//! - **`#[cfg(test)]`-gated:** `run_spaw_expected`, `run_spaw_normal`.
//!   Used only by intra-crate per-run tests; default builds don't carry
//!   them. (Previously also gated behind the now-retired
//!   `upstream-cross-check` Cargo feature.)
//!
//! Upstream provenance + SHA pin: see [`SYNC.md`](SYNC.md).

use super::precompute::{SpawNpvApprox, SpawPerMonthEntry};
use crate::withdrawal::common::{
    TargetWithdrawals, apply_allocation, apply_contributions_and_withdrawals,
    apply_withdrawal_ceiling_and_floor,
};
#[cfg(test)]
use crate::withdrawal::result::RunResult;
use crate::withdrawal::result::{MonthResult, SingleMonthOutcomePublic};

#[derive(Clone, Copy, Debug)]
pub struct SpawExpectedRunData {
    pub wealth_minus_npv_essential_at_start: f64,
}

pub struct SpawRunParams {
    pub withdrawal_start_month: usize,
    pub discretionary_spending_ceiling: Option<f64>,
    pub discretionary_spending_floor: Option<f64>,
    pub stock_allocation_by_mfn: Vec<f32>,
}

#[derive(Clone, Copy, Debug)]
struct PrecomputationAtStart {
    npv_approx_flexible_with_current: f64,
    wealth_minus_npv_essential_at_start: f64,
}

#[inline]
fn precomputation_at_start(
    balance_starting: f64,
    npv: &SpawNpvApprox,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
) -> PrecomputationAtStart {
    // wealth_minus_npv_essential uses portfolio-rate income (see upstream run_spaw.cu line 95).
    let npv_income_portfolio_with =
        npv.income_portfolio_rate_without_current_month + current_month_income;
    let npv_essential_with =
        npv.essential_expenses_without_current_month + current_month_essential_expense;
    let npv_flexible_with =
        npv.flexible_expenses_without_current_month + current_month_flexible_expense;
    PrecomputationAtStart {
        npv_approx_flexible_with_current: npv_flexible_with,
        wealth_minus_npv_essential_at_start: balance_starting + npv_income_portfolio_with
            - npv_essential_with,
    }
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn get_target_withdrawals(
    withdrawal_started: bool,
    cumulative_1_plus_g_over_1_plus_r: f32,
    wealth_minus_npv_essential_at_start: f64,
    npv_approx_flexible_with_current: f64,
    npv_approx_legacy: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    is_expected_run: bool,
    expected_run_data: Option<&SpawExpectedRunData>,
) -> TargetWithdrawals {
    let scale: f64 = if is_expected_run {
        1.0
    } else {
        let erd = expected_run_data.expect("normal-run SPAW requires expected-run data");
        if erd.wealth_minus_npv_essential_at_start == 0.0 {
            1.0
        } else {
            wealth_minus_npv_essential_at_start / erd.wealth_minus_npv_essential_at_start
        }
    };

    // upstream's `general` is our `discretionary`
    let discretionary = if !withdrawal_started {
        0.0
    } else {
        let numerator = wealth_minus_npv_essential_at_start
            - (npv_approx_flexible_with_current + npv_approx_legacy) * scale;
        (numerator / (cumulative_1_plus_g_over_1_plus_r as f64)).max(0.0)
    };

    TargetWithdrawals {
        essential: current_month_essential_expense,
        flexible: (current_month_flexible_expense * scale).max(0.0),
        discretionary,
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn single_month(
    month_index: usize,
    balance_starting: f64,
    params: &SpawRunParams,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &SpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&SpawExpectedRunData>,
    record_balance_start: f64,
) -> SingleMonthOutcomePublic {
    let withdrawal_started = month_index >= params.withdrawal_start_month;

    let pre = precomputation_at_start(
        balance_starting,
        &precompute.npv_approx,
        current_month_income,
        current_month_essential_expense,
        current_month_flexible_expense,
    );

    let target_pre = get_target_withdrawals(
        withdrawal_started,
        precompute.cumulative_1_plus_g_over_1_plus_r,
        pre.wealth_minus_npv_essential_at_start,
        pre.npv_approx_flexible_with_current,
        precompute.npv_approx.legacy,
        current_month_essential_expense,
        current_month_flexible_expense,
        is_expected_run,
        expected_run_data,
    );

    let target = apply_withdrawal_ceiling_and_floor(
        target_pre,
        // NOT the scaled flexible — see upstream run_spaw.cu line 274.
        current_month_flexible_expense,
        params.discretionary_spending_ceiling,
        params.discretionary_spending_floor,
        withdrawal_started,
    );

    let acw = apply_contributions_and_withdrawals(balance_starting, current_month_income, target);

    let stock_allocation = params.stock_allocation_by_mfn[month_index];

    let alloc = apply_allocation(
        stock_allocation,
        returns_stocks,
        returns_bonds,
        acw.balance,
        // SPAW passes the BOND-rate income NPV as the "future income" used
        // by apply_allocation for the stock_allocation_on_total_portfolio
        // statistic — see upstream run_spaw.cu line 337.
        precompute.npv_approx.income_bond_rate_without_current_month,
    );

    SingleMonthOutcomePublic {
        balance_ending: alloc.balance,
        month_result: MonthResult {
            balance_start: record_balance_start,
            withdrawals_essential: acw.withdrawals.essential,
            withdrawals_flexible: acw.withdrawals.flexible,
            withdrawals_discretionary: acw.withdrawals.discretionary,
            // Pre-clamp prescribed discretionary (uvzl.11): SPAW shares the
            // floor/ceiling clamp, so `target_pre` (a `Copy` of the pre-clamp
            // target) carries the prescribed value the realized one may clamp.
            prescribed_discretionary: target_pre.discretionary,
            withdrawals_total: acw.withdrawals.total,
            from_savings_portfolio_rate: acw.withdrawals.from_savings_portfolio_rate,
            after_withdrawals_allocation_savings_portfolio: alloc.stock_allocation_percent,
            after_withdrawals_allocation_total_portfolio: alloc.stock_allocation_on_total_portfolio,
            // SPAW does not produce a Merton spending tilt (the tilt is
            // baked into the precompute schedule via params_by_mfn).
            // Mirror upstream CUDA write_result line 380.
            spending_tilt: 0.0,
        },
        insufficient_funds: acw.insufficient_funds,
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub fn single_month_with_rate_recovery(
    month_index: usize,
    balance_starting: f64,
    params: &SpawRunParams,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &SpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&SpawExpectedRunData>,
) -> SingleMonthOutcomePublic {
    let outer = single_month(
        month_index,
        balance_starting,
        params,
        current_month_income,
        current_month_essential_expense,
        current_month_flexible_expense,
        returns_stocks,
        returns_bonds,
        precompute,
        is_expected_run,
        expected_run_data,
        balance_starting,
    );
    if outer.month_result.from_savings_portfolio_rate.is_finite() {
        return outer;
    }
    // Recovery: re-run with epsilon balance to derive a finite rate.
    let inner = single_month(
        month_index,
        0.000001,
        params,
        current_month_income,
        current_month_essential_expense,
        current_month_flexible_expense,
        returns_stocks,
        returns_bonds,
        precompute,
        is_expected_run,
        expected_run_data,
        balance_starting,
    );
    SingleMonthOutcomePublic {
        balance_ending: outer.balance_ending,
        month_result: MonthResult {
            from_savings_portfolio_rate: inner.month_result.from_savings_portfolio_rate,
            ..outer.month_result
        },
        insufficient_funds: outer.insufficient_funds,
    }
}

/// Runtime helper consumed by `SpawStrategy::init_path`. Produces the
/// per-month `SpawExpectedRunData` (wealth-minus-NPV-essential at start)
/// used by normal-run `single_month_with_rate_recovery` calls.
///
/// Same per-turn math as the cfg-gated `run_spaw_expected`; this version
/// omits the `RunResult` accumulation so the runtime path doesn't
/// allocate a `Vec<MonthResult>` per path.
#[allow(clippy::too_many_arguments)]
pub fn compute_spaw_expected_run_data(
    params: &SpawRunParams,
    current_portfolio_balance: f64,
    income_by_mfn: &[f64],
    essential_expenses_by_mfn: &[f64],
    flexible_expenses_by_mfn: &[f64],
    expected_returns_monthly_stocks: f32,
    expected_returns_monthly_bonds: f32,
    precompute: &[SpawPerMonthEntry],
) -> Vec<SpawExpectedRunData> {
    let num_months = precompute.len();
    let mut expected_data: Vec<SpawExpectedRunData> = Vec::with_capacity(num_months);
    let mut balance = current_portfolio_balance;

    for m in 0..num_months {
        let pre = precomputation_at_start(
            balance,
            &precompute[m].npv_approx,
            income_by_mfn[m],
            essential_expenses_by_mfn[m],
            flexible_expenses_by_mfn[m],
        );
        expected_data.push(SpawExpectedRunData {
            wealth_minus_npv_essential_at_start: pre.wealth_minus_npv_essential_at_start,
        });

        let outcome = single_month_with_rate_recovery(
            m,
            balance,
            params,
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
    }

    expected_data
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn run_spaw_expected(
    params: &SpawRunParams,
    current_portfolio_balance: f64,
    income_by_mfn: &[f64],
    essential_expenses_by_mfn: &[f64],
    flexible_expenses_by_mfn: &[f64],
    expected_returns_monthly_stocks: f32,
    expected_returns_monthly_bonds: f32,
    precompute: &[SpawPerMonthEntry],
) -> (RunResult, Vec<SpawExpectedRunData>) {
    let num_months = precompute.len();
    let mut months: Vec<MonthResult> = Vec::with_capacity(num_months);
    let mut expected_data: Vec<SpawExpectedRunData> = Vec::with_capacity(num_months);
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
        );
        expected_data.push(SpawExpectedRunData {
            wealth_minus_npv_essential_at_start: pre.wealth_minus_npv_essential_at_start,
        });

        let outcome = single_month_with_rate_recovery(
            m,
            balance,
            params,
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
#[allow(clippy::too_many_arguments)]
pub fn run_spaw_normal(
    params: &SpawRunParams,
    current_portfolio_balance: f64,
    income_by_mfn: &[f64],
    essential_expenses_by_mfn: &[f64],
    flexible_expenses_by_mfn: &[f64],
    returns_by_month: &[(f32, f32)],
    precompute: &[SpawPerMonthEntry],
    expected_run_data: &[SpawExpectedRunData],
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
            m,
            balance,
            params,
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
mod tests {
    use super::*;
    use crate::spaw::precompute::{
        SpawByMfn, SpawPrecomputeRunInputs, SpawPrecomputeShared, precompute_spaw_for_run,
    };

    #[allow(clippy::type_complexity)]
    fn make_inputs(
        num_months: usize,
        withdrawal_start_month: usize,
    ) -> (
        SpawRunParams,
        SpawPrecomputeShared,
        SpawPrecomputeRunInputs,
        Vec<SpawByMfn>,
        Vec<f64>,
        Vec<f64>,
        Vec<f64>,
    ) {
        let stock_alloc = 0.6_f32;
        let params = SpawRunParams {
            withdrawal_start_month,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            stock_allocation_by_mfn: vec![stock_alloc; num_months],
        };
        let shared = SpawPrecomputeShared { legacy_target: 0.0 };
        let ri = SpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
        };
        let pp: Vec<SpawByMfn> = (0..num_months)
            .map(|_| SpawByMfn {
                income: 0.0,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                stock_allocation_savings_portfolio: stock_alloc,
                spending_tilt: 0.0,
            })
            .collect();
        let zero = vec![0.0_f64; num_months];
        (params, shared, ri, pp, zero.clone(), zero.clone(), zero)
    }

    #[test]
    fn structural_correctness() {
        let num_months = 12;
        let (params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, 3);
        let pc = precompute_spaw_for_run(&shared, &ri, &pp);
        let (result, expected_data) = run_spaw_expected(
            &params,
            50_000.0,
            &income,
            &essential,
            &flex,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        assert_eq!(result.months.len(), num_months);
        assert_eq!(expected_data.len(), num_months);
        // Pre-retirement: discretionary spending = 0 (ours `discretionary` = upstream `general`)
        for m in 0..3 {
            assert_eq!(result.months[m].withdrawals_discretionary, 0.0);
        }
        // Post-retirement: discretionary spending >= 0
        for m in 3..num_months {
            assert!(result.months[m].withdrawals_discretionary >= 0.0);
        }
        assert!(result.ending_balance.is_finite());
    }

    #[test]
    fn normal_matches_expected_when_returns_match() {
        let num_months = 12;
        let (params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, 0);
        let pc = precompute_spaw_for_run(&shared, &ri, &pp);
        let (expected_result, expected_data) = run_spaw_expected(
            &params,
            50_000.0,
            &income,
            &essential,
            &flex,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        let returns: Vec<(f32, f32)> =
            vec![(ri.expected_monthly_stocks, ri.expected_monthly_bonds); num_months];
        let normal_result = run_spaw_normal(
            &params,
            50_000.0,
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

    #[test]
    fn compute_expected_run_data_matches_run_expected_data() {
        // Sanity: the runtime helper's Vec<SpawExpectedRunData> must equal
        // the cfg-gated run_spaw_expected's second tuple element.
        let num_months = 24;
        let (params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, 0);
        let pc = precompute_spaw_for_run(&shared, &ri, &pp);
        let (_full, full_expected) = run_spaw_expected(
            &params,
            50_000.0,
            &income,
            &essential,
            &flex,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        let runtime_expected = compute_spaw_expected_run_data(
            &params,
            50_000.0,
            &income,
            &essential,
            &flex,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        assert_eq!(full_expected.len(), runtime_expected.len());
        for (m, (a, b)) in full_expected
            .iter()
            .zip(runtime_expected.iter())
            .enumerate()
        {
            assert_eq!(
                a.wealth_minus_npv_essential_at_start.to_bits(),
                b.wealth_minus_npv_essential_at_start.to_bits(),
                "expected-run-data diverged at m={m}"
            );
        }
    }
}
