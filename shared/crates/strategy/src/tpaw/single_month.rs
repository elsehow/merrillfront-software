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

/// Which dial drives flexible-goal scaling.
///
/// `Dial` is the canonical upstream TPAW wealth-relative dial (a faithful port;
/// sacred). `Goals` (ADR 0085) drives the dial from *risky financial
/// surplus* only — human capital is excluded from the surprise ratio, and the
/// per-month flexible draw is throttled to the surplus above immunized
/// essentials — fixing the two characterization puzzles (a flexible goal
/// breaching the essential floor; a richer household funding a divisible goal
/// less). `Dial` stays byte-identical. No registered strategy uses `Goals`
/// since the `tpawg` family was retired.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FundingRule {
    #[default]
    Dial,
    Goals,
}

#[derive(Clone, Copy, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TpawExpectedRunData {
    pub wealth_starting: f64,
    /// Expected FINANCIAL wealth (portfolio balance only, income NPV excluded)
    /// at this month's start. The `Goals` funding rule (ADR 0085)
    /// normalizes the realized-vs-expected surprise by this instead of total
    /// wealth, so deterministic human capital does not dilute the dial. Unused
    /// by `Dial`.
    pub financial_wealth_starting: f64,
    /// Elasticity of flexible-goal spending (= upstream `extra_withdrawal_goals`)
    /// with respect to total wealth. Drives normal-run scaling.
    pub elasticity_of_flexible_goals_wrt_wealth: f32,
    pub elasticity_of_legacy_goals_wrt_wealth: f32,
}

/// Output of [`compute_tpaw_expected_run_data`]: the per-month expected-run
/// anchor data plus the ADR 0092 per-priority normalizer baselines.
pub struct TpawExpectedRunOutput {
    /// Per-month expected-run data (wealth + elasticities) consumed by every
    /// normal run.
    pub expected_data: Vec<TpawExpectedRunData>,
    /// ADR 0092: `fw_by_tranche[m][k]` = the expected FINANCIAL wealth at month
    /// `m`'s start of the baseline spending essentials + flex goals
    /// **senior-or-equal to tranche `k`** (senior-first; the last column is the
    /// all-goals main trajectory). The normal run normalizes tranche `k`'s dial
    /// scale by this column, making a senior goal's funding junior-independent
    /// while keeping it calibrated against its own cohort. `None` ⇒ no
    /// per-priority flex goals (the goal-blind / `Dial` / no-goal path), in which
    /// case the normal run uses the single ADR 0091 dial scale (byte-identical).
    pub fw_by_tranche: Option<Vec<Vec<f64>>>,
}

pub struct TpawRunParams {
    pub withdrawal_start_month: usize,
    pub discretionary_spending_ceiling: Option<f64>,
    pub discretionary_spending_floor: Option<f64>,
    /// ADR 0085: which dial drives flexible scaling. `Dial` is canonical and
    /// byte-identical; `Goals` is the risk-wealth variant.
    pub funding_rule: FundingRule,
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
    /// ADR 0091 attempt-2: the **floor-safe** base for the priority-aware flexible
    /// budget — `min(wealth_after_essentials, balance_starting)`. Capping at the
    /// current portfolio balance excludes the human-capital income NPV that
    /// `wealth_after_essentials` carries, so flex is never pre-committed against
    /// future income that may not arrive (the leak that made attempt 1 breach the
    /// floor). Income still funds flex as it is *realized* (it raises next month's
    /// balance), but it is not part of *this* month's flex reserve. Goal-set
    /// independent (neither term depends on the flex goal set), so it preserves
    /// goal-set monotonicity. The `Goals` rule throttles it by the dial
    /// `scale` and fills it across the priority tranches.
    flex_budget_base: f64,
    expenses_scale: ExpensesScale,
    npv_constrained: NpvSpendingScaledAndConstrainedToWealth,
    /// ADR 0085: fraction of the SCALED flexible PV that survives after the
    /// essential reserve is taken off the top — `flexible_constrained /
    /// (flex_PV × scale)`, clamped to `[0, 1]`. `1.0` when flex is fully
    /// affordable. The `Goals` rule multiplies the per-month scheduled
    /// flexible draw by this so flex is throttled to the surplus above
    /// essentials (and self-throttles to 0 as the balance approaches the
    /// reserve) — preserving per-month timing instead of amortizing. Always
    /// `1.0` for `Dial` (unused there).
    flexible_affordability: f64,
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
    funding_rule: FundingRule,
) -> PrecomputationAtStart {
    let wealth = balance_starting + npv.income_without_current_month + current_month_income;

    let expenses_scale = if is_expected_run {
        ExpensesScale {
            flexible: 1.0,
            legacy: 1.0,
        }
    } else {
        let erd = expected_run_data.expect("normal-run TPAW requires expected-run data");
        let pct_increase = match funding_rule {
            FundingRule::Dial => {
                if erd.wealth_starting == 0.0 {
                    0.0_f32
                } else {
                    (wealth / erd.wealth_starting) as f32 - 1.0
                }
            }
            // ADR 0085: normalize the realized-vs-expected surprise by FINANCIAL
            // wealth only (income NPV is in both `wealth` and the total-wealth
            // anchor, so it cancels in the numerator but dilutes the denominator
            // — puzzle B). Using `balance_starting / financial_wealth_starting`
            // removes that dilution: human capital still funds spending as it is
            // realized, but is not part of the risk-scaling ratio.
            FundingRule::Goals => {
                if erd.financial_wealth_starting == 0.0 {
                    0.0_f32
                } else {
                    (balance_starting / erd.financial_wealth_starting) as f32 - 1.0
                }
            }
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
    // ADR 0091: the post-essential wealth flex has first claim on — the
    // goal-set-independent budget the priority-aware flexible withdrawal fills.
    let wealth_after_essentials = account.balance;
    // ADR 0091 attempt-2: cap the flex budget base at the current portfolio so
    // flex never draws against the human-capital income NPV in `wealth_after_
    // essentials` (the income-NPV leak that breached the floor in attempt 1).
    let flex_budget_base = wealth_after_essentials.min(balance_starting);
    let scaled_flexible_pv = (npv.flexible_expenses_without_current_month
        + current_month_flexible_expense)
        * (expenses_scale.flexible as f64);
    let flexible_constrained = account.withdraw(scaled_flexible_pv);
    let legacy_constrained = account.withdraw(npv.legacy_exact * (expenses_scale.legacy as f64));
    let discretionary_constrained = account.balance;

    // ADR 0085: what fraction of the scaled flexible PV the portfolio can fund
    // after reserving essentials. `account.withdraw` already caps the draw at
    // the remaining budget, so this is `<= 1`; `1.0` (fully affordable) when
    // nothing was clipped. `Goals` uses it to throttle the per-month flex.
    let flexible_affordability = if scaled_flexible_pv > 0.0 {
        (flexible_constrained / scaled_flexible_pv).clamp(0.0, 1.0)
    } else {
        1.0
    };

    PrecomputationAtStart {
        wealth,
        flex_budget_base,
        expenses_scale,
        npv_constrained: NpvSpendingScaledAndConstrainedToWealth {
            flexible: flexible_constrained,
            legacy: legacy_constrained,
            discretionary: discretionary_constrained,
        },
        flexible_affordability,
    }
}

#[inline]
fn get_expected_run_data(
    stock_allocation: f32,
    legacy_stock_allocation: f32,
    wealth_at_start: f64,
    // ADR 0085: the expected portfolio balance at this month's start (income
    // NPV excluded), used as the `Goals` surprise normalizer. Ignored by
    // `Dial`.
    financial_wealth_at_start: f64,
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
        financial_wealth_starting: financial_wealth_at_start,
        elasticity_of_flexible_goals_wrt_wealth: elasticity_flexible,
        elasticity_of_legacy_goals_wrt_wealth: elasticity_legacy,
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn get_target_withdrawals(
    withdrawal_started: bool,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    cumulative_1_plus_g_over_1_plus_r: f32,
    expenses_scale_flexible: f32,
    flexible_affordability: f64,
    flex_budget_base: f64,
    npv_constrained_discretionary: f64,
    funding_rule: FundingRule,
    // ADR 0091 goal-set monotonicity: this month's flexible demand split into
    // priority tranches (senior-first), each `(demand_this_month,
    // remaining_flex_pv)` where `remaining_flex_pv` is the goal's flex PV at
    // months > m (raw, unscaled — discounted at the same portfolio rate as the
    // aggregate `flexible_expenses_without_current_month`). `None` ⇒ the
    // goal-blind aggregate path (byte-identical to the pre-0091 Goals dial);
    // a single tranche `[(curr_demand, agg_remaining_pv)]` also reduces exactly
    // to it. Only `Goals` consumes it; `Dial` is untouched.
    flex_priority: Option<&[(f64, f64)]>,
    // ADR 0092 per-priority normalizer: a fully junior-independent **per-tranche**
    // dial `scale_k = clamp(1 + (shadow_realized_k / fw_expected_k − 1)·η)`.
    //   - `flex_fw_expected_by_tranche[k]` (denominator) = the EXPECTED financial
    //     wealth at this month's start of the baseline spending essentials + flex
    //     goals **senior-or-equal to tranche k** (the cohort baseline; expected
    //     returns), computed once in `compute_tpaw_expected_run_data`.
    //   - `flex_shadow_realized_by_tranche[k]` (numerator) = the REALIZED twin —
    //     a per-path shadow portfolio spending the SAME senior cohort but advanced
    //     with realized returns. Because both sides spend the same junior-free
    //     cohort, the spending cancels and the ratio is **pure market surprise**:
    //     junior goals affect neither term, so a senior goal's scale (and funding)
    //     is junior-independent in BOTH the baseline AND the realized balance (the
    //     2nd channel was a one-sided fix that left the realized-balance coupling).
    // `elasticity_flexible` = the normal-run `erd.elasticity_of_flexible_goals_
    // wrt_wealth`. When the slices are `None` (expected run / no per-priority
    // baseline) the Some arm falls back to the single ADR 0091 dial scale,
    // byte-identical; `balance_starting` is the realized-balance fallback for any
    // tranche whose shadow is absent (the most-junior tranche, whose cohort IS the
    // main path, passes the main balance here).
    balance_starting: f64,
    elasticity_flexible: f32,
    flex_fw_expected_by_tranche: Option<&[f64]>,
    flex_shadow_realized_by_tranche: Option<&[f64]>,
) -> TargetWithdrawals {
    let scaled_flexible = current_month_flexible_expense * (expenses_scale_flexible as f64);
    TargetWithdrawals {
        essential: current_month_essential_expense,
        flexible: match funding_rule {
            FundingRule::Dial => scaled_flexible,
            // ADR 0091 (goal-set monotonicity). When goal priority tranches are
            // supplied, a **junior-independent** budget — the ADR 0085
            // financial-wealth dial `scale` applied to the goal-blind
            // post-essential wealth — is filled across the flex goals **in strict
            // priority order**: each senior goal draws its full (raw) remaining PV
            // before any junior goal, the marginal goal gets the partial residual,
            // goals past the budget get 0. So deleting a junior goal cannot shrink
            // what a senior goal draws (the defect). The dial `scale` keeps the
            // essential floor (it cuts flex in bad states, ADR 0085); making the
            // budget goal-set-independent stops junior demand inflating a senior
            // goal's funding via the scorer's re-waterfall of one pooled lump. The
            // diagnosis (the throttle that mattered was the dial, not budget
            // scarcity) was ground-truthed by the seed-3 `--trace_csv`, not derived;
            // the budget's exact form is tuned against the `ess_es` floor gate.
            // `None` (no goals) keeps the exact pre-0091 `scaled_flexible ×
            // affordability` dial, so no-goal configs stay byte-identical.
            FundingRule::Goals => match flex_priority {
                None => scaled_flexible * flexible_affordability,
                Some(tranches) => {
                    // ATTEMPT 2 (ADR 0091): a floor-safe, junior-independent
                    // budget filled in strict priority order. Each senior goal
                    // draws its full (raw) remaining PV before any junior goal, the
                    // marginal goal gets the partial residual, goals past the budget
                    // get nothing — so deleting a junior goal cannot shrink what a
                    // senior goal draws (goal-set monotonicity).
                    //
                    // The budget is `scale_k × flex_budget_base`, where
                    // `flex_budget_base = min(wealth_after_essentials,
                    // balance_starting)`:
                    //   - **junior-independent** — neither the dial `scale` nor the
                    //     budget base depends on the flex goal SET, so the senior
                    //     prefix it funds is immune to junior goals (the defect).
                    //   - **floor-safe** — two layers. (1) the budget base caps at the
                    //     current portfolio `balance_starting`, excluding the
                    //     human-capital income NPV that `wealth_after_essentials`
                    //     carries — so flex is never pre-committed against future
                    //     income that may not arrive (the leak that breached the floor
                    //     in attempt 1: $40–100k ess_es). (2) it re-applies the ADR
                    //     0085 financial-wealth dial `scale` (the realized-vs-expected
                    //     *portfolio* surprise); in a bad market scale → 0, so the
                    //     budget → 0 and flex is cut.
                    // Clamped at 1: in good markets (scale > 1) the per-tranche
                    // afford cap and the downstream ceiling already hold flex at
                    // demand, so a larger budget is inert — clamping keeps the
                    // budget from exceeding the goal-blind base.
                    match flex_fw_expected_by_tranche {
                        // ADR 0091 path (single dial `scale` for every tranche):
                        // the iterated-budget loop, kept verbatim so the expected
                        // run + any normal run without a per-priority baseline stay
                        // byte-identical to ADR 0091.
                        None => {
                            let scale = (expenses_scale_flexible as f64).clamp(0.0, 1.0);
                            let mut budget = scale * flex_budget_base;
                            let mut realized = 0.0_f64;
                            for &(demand_p, remaining_pv_p) in tranches {
                                let pv_p = remaining_pv_p + demand_p;
                                if pv_p <= 0.0 {
                                    continue;
                                }
                                let afford = (budget / pv_p).clamp(0.0, 1.0);
                                realized += demand_p * afford;
                                budget = (budget - pv_p).max(0.0);
                            }
                            realized
                        }
                        // ADR 0092 path: a **per-priority** dial `scale_k`. The ADR
                        // 0091 budget is still junior-independent, but its single
                        // `scale` was normalized against the expected balance that
                        // spends ALL flex goals — so a junior goal's planned spend
                        // lowered that baseline, raised `scale`, and inflated a
                        // SENIOR goal's funding (the 2nd goal-set-monotonicity
                        // channel). Here each tranche `k` is normalized against
                        // `flex_fw_by_tranche[k]` = the expected financial wealth of
                        // the baseline spending essentials + goals senior-or-equal to
                        // `k` (blind to juniors), so a senior goal's scale — and
                        // hence its funding — is immune to junior goals while staying
                        // calibrated against its own cohort (not the over-throttling
                        // essentials-only baseline the prototype tried). The frontier
                        // still fills senior-first: `available_k = max(scale_k ×
                        // base − Σ_{i<k} pv_i, 0)`; with a uniform `scale` this is
                        // exactly the ADR 0091 iterated budget.
                        Some(fw) => {
                            let single_scale = (expenses_scale_flexible as f64).clamp(0.0, 1.0);
                            let eta = elasticity_flexible as f64;
                            let mut cum_senior_pv = 0.0_f64;
                            let mut realized = 0.0_f64;
                            for (k, &(demand_p, remaining_pv_p)) in tranches.iter().enumerate() {
                                let pv_p = remaining_pv_p + demand_p;
                                if pv_p <= 0.0 {
                                    continue;
                                }
                                // Numerator: the realized senior-cohort shadow
                                // balance (junior-free). The most-junior tranche's
                                // cohort IS the main path, so its shadow is the main
                                // `balance_starting` (passed by the caller); a
                                // missing shadow also falls back to it.
                                let realized_k = flex_shadow_realized_by_tranche
                                    .and_then(|sr| sr.get(k).copied())
                                    .unwrap_or(balance_starting);
                                let scale_k = match fw.get(k) {
                                    Some(&fw_k) if fw_k > 0.0 => {
                                        (1.0 + (realized_k / fw_k - 1.0) * eta).clamp(0.0, 1.0)
                                    }
                                    // Degenerate cohort baseline (≤ 0 expected
                                    // wealth) → fall back to the single dial scale.
                                    _ => single_scale,
                                };
                                let available =
                                    (scale_k * flex_budget_base - cum_senior_pv).max(0.0);
                                let afford = (available / pv_p).clamp(0.0, 1.0);
                                realized += demand_p * afford;
                                cum_senior_pv += pv_p;
                            }
                            realized
                        }
                    }
                }
            },
        },
        discretionary: if !withdrawal_started {
            0.0
        } else {
            npv_constrained_discretionary / (cumulative_1_plus_g_over_1_plus_r as f64)
        },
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
    month_index: usize,
    balance_starting: f64,
    params: &TpawRunParams,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &TpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
    record_balance_start: f64,
    // ADR 0091: this month's per-priority flex demand tranches (see
    // `get_target_withdrawals`). `None` ⇒ goal-blind, byte-identical.
    flex_priority: Option<&[(f64, f64)]>,
    // ADR 0092: this month's per-tranche EXPECTED senior-cohort baselines
    // (denominator) and the per-path REALIZED senior-cohort shadow balances
    // (numerator) for the per-priority dial scale. `None` ⇒ the ADR 0091
    // single-scale path (expected run, no-goal, byte-identical).
    fw_expected_by_tranche: Option<&[f64]>,
    shadow_realized_by_tranche: Option<&[f64]>,
    savings_stock_allocation: Option<f32>,
    planned: bool,
) -> (SingleMonthOutcome, Option<f64>) {
    let withdrawal_started = month_index >= params.withdrawal_start_month;

    let pre = precomputation_at_start(
        balance_starting,
        &precompute.npv_approx,
        current_month_income,
        current_month_essential_expense,
        current_month_flexible_expense,
        is_expected_run,
        expected_run_data,
        params.funding_rule,
    );

    let target_pre = get_target_withdrawals(
        withdrawal_started,
        current_month_essential_expense,
        current_month_flexible_expense,
        precompute.cumulative_1_plus_g_over_1_plus_r,
        pre.expenses_scale.flexible,
        pre.flexible_affordability,
        pre.flex_budget_base,
        pre.npv_constrained.discretionary,
        params.funding_rule,
        flex_priority,
        balance_starting,
        // ADR 0092: the flexible-goal elasticity drives the per-tranche scale.
        // 0.0 on the expected run (`expected_run_data` is `None` there) — unused,
        // since `fw_by_tranche` is also `None` on the expected run.
        expected_run_data
            .map(|erd| erd.elasticity_of_flexible_goals_wrt_wealth)
            .unwrap_or(0.0),
        fw_expected_by_tranche,
        shadow_realized_by_tranche,
    );

    let settle = |ceiling| {
        let target = apply_withdrawal_ceiling_and_floor(
            target_pre,
            current_month_flexible_expense,
            ceiling,
            params.discretionary_spending_floor,
            withdrawal_started,
        );
        apply_contributions_and_withdrawals(balance_starting, current_month_income, target)
    };
    let ceiling = if planned {
        let allowance = settle(params.discretionary_spending_ceiling);
        Some(super::spending_policy::planned_ceiling(
            current_month_flexible_expense,
            allowance.withdrawals.flexible,
            params.discretionary_spending_ceiling,
        ))
    } else {
        params.discretionary_spending_ceiling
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

/// Wraps `single_month` to recover from non-finite from_savings_portfolio_rate
/// (occurs when balance_starting == 0 — yields 0/0 = NaN or X/0 = Inf).
/// When non-finite, recompute the month using a tiny synthetic balance to
/// obtain a meaningful rate; keep all other outputs from the real call.
#[inline]
#[allow(clippy::too_many_arguments)]
pub fn single_month_with_rate_recovery(
    month_index: usize,
    balance_starting: f64,
    params: &TpawRunParams,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &TpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
    // ADR 0091: this month's per-priority flex demand tranches. `None` ⇒
    // goal-blind, byte-identical to the pre-0091 dial.
    flex_priority: Option<&[(f64, f64)]>,
    // ADR 0092: per-tranche EXPECTED senior-cohort baselines (denominator) +
    // per-path REALIZED senior-cohort shadow balances (numerator). `None` ⇒ the
    // ADR 0091 single-scale path (byte-identical).
    fw_expected_by_tranche: Option<&[f64]>,
    shadow_realized_by_tranche: Option<&[f64]>,
) -> SingleMonthOutcomePublic {
    single_month_with_savings_allocation(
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
        flex_priority,
        fw_expected_by_tranche,
        shadow_realized_by_tranche,
        None,
    )
}

/// Same spending and accounting step with an optional ACCOUNT/savings stock
/// share. This is not the precompute's total economic-portfolio weight: income
/// and essential reserves must not transform a declared account allocation.
/// The override enters before return application, including rate recovery.
#[inline]
#[allow(clippy::too_many_arguments)]
pub fn single_month_with_savings_allocation(
    month_index: usize,
    balance_starting: f64,
    params: &TpawRunParams,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &TpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
    // ADR 0091: this month's per-priority flex demand tranches. `None` ⇒
    // goal-blind, byte-identical to the pre-0091 dial.
    flex_priority: Option<&[(f64, f64)]>,
    // ADR 0092: per-tranche EXPECTED senior-cohort baselines (denominator) +
    // per-path REALIZED senior-cohort shadow balances (numerator). `None` ⇒ the
    // ADR 0091 single-scale path (byte-identical).
    fw_expected_by_tranche: Option<&[f64]>,
    shadow_realized_by_tranche: Option<&[f64]>,
    savings_stock_allocation: Option<f32>,
) -> SingleMonthOutcomePublic {
    single_month_with_spending(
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
        flex_priority,
        fw_expected_by_tranche,
        shadow_realized_by_tranche,
        savings_stock_allocation,
        false,
    )
}

/// Decide spending and allocation together. Planned spending uses the first
/// settlement to set a ceiling for the final settlement.
#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn single_month_with_spending(
    month_index: usize,
    balance_starting: f64,
    params: &TpawRunParams,
    current_month_income: f64,
    current_month_essential_expense: f64,
    current_month_flexible_expense: f64,
    returns_stocks: f32,
    returns_bonds: f32,
    precompute: &TpawPerMonthEntry,
    is_expected_run: bool,
    expected_run_data: Option<&TpawExpectedRunData>,
    flex_priority: Option<&[(f64, f64)]>,
    fw_expected_by_tranche: Option<&[f64]>,
    shadow_realized_by_tranche: Option<&[f64]>,
    savings_stock_allocation: Option<f32>,
    planned: bool,
) -> SingleMonthOutcomePublic {
    let (outer, ceiling) = single_month(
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
        flex_priority,
        fw_expected_by_tranche,
        shadow_realized_by_tranche,
        savings_stock_allocation,
        planned,
    );
    let final_outcome = if outer.month_result.from_savings_portfolio_rate.is_finite() {
        outer
    } else {
        // Rate recovery keeps the ceiling decided from the actual balance.
        let recovery_params = TpawRunParams {
            withdrawal_start_month: params.withdrawal_start_month,
            discretionary_spending_ceiling: ceiling,
            discretionary_spending_floor: params.discretionary_spending_floor,
            funding_rule: params.funding_rule,
        };
        let (inner, _) = single_month(
            month_index,
            0.000001,
            &recovery_params,
            current_month_income,
            current_month_essential_expense,
            current_month_flexible_expense,
            returns_stocks,
            returns_bonds,
            precompute,
            is_expected_run,
            expected_run_data,
            balance_starting,
            flex_priority,
            fw_expected_by_tranche,
            shadow_realized_by_tranche,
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
pub fn expected_month_data(
    balance: f64,
    income: f64,
    essential: f64,
    flexible: f64,
    precompute: &TpawPerMonthEntry,
    funding_rule: FundingRule,
) -> TpawExpectedRunData {
    let pre = precomputation_at_start(
        balance,
        &precompute.npv_approx,
        income,
        essential,
        flexible,
        true,
        None,
        funding_rule,
    );
    get_expected_run_data(
        precompute.stock_allocation_total_portfolio,
        precompute.legacy_stock_allocation,
        pre.wealth,
        balance,
        &pre.npv_constrained,
    )
}

/// Runtime helper consumed by `TpawStrategy::init_path`. Produces the
/// per-month `TpawExpectedRunData` (elasticity scaling factors) used
/// by normal-run `single_month_with_rate_recovery` calls.
///
/// Same per-turn math as `run_tpaw_expected` (which is now cfg-gated
/// for cross-check use); this version omits the `RunResult` accumulation
/// so the runtime path doesn't allocate a `Vec<MonthResult>` per path.
#[allow(clippy::too_many_arguments)]
pub fn compute_tpaw_expected_run_data(
    params: &TpawRunParams,
    current_portfolio_balance: f64,
    income_by_mfn: &[f64],
    essential_expenses_by_mfn: &[f64],
    flexible_expenses_by_mfn: &[f64],
    expected_returns_monthly_stocks: f32,
    expected_returns_monthly_bonds: f32,
    precompute: &[TpawPerMonthEntry],
    // ADR 0080: per-month expected investment tax (USD). When `Some`, each
    // month's tax is subtracted from the expected balance as it advances, so
    // the anchor `wealth_starting[m]` is net of the predictable investment-tax
    // bill — making the flex-scale dial compare post-tax realized wealth to a
    // post-tax expectation. `None` ⇒ legacy tax-free anchor, byte-identical.
    expected_investment_tax_by_mfn: Option<&[f64]>,
    // ADR 0091: per-month per-priority flex demand tranches (`flex_priority[m]`
    // = senior-first `(demand_this_month, remaining_flex_pv)` per goal). `None`
    // ⇒ goal-blind expected run, byte-identical to the pre-0091 dial. The
    // expected run must use the SAME flex rule as the normal run so the wealth
    // anchor it produces is consistent with realized withdrawals.
    flex_priority: Option<&[Vec<(f64, f64)>]>,
) -> TpawExpectedRunOutput {
    compute_tpaw_expected_run_data_with_savings_allocation(
        params,
        current_portfolio_balance,
        income_by_mfn,
        essential_expenses_by_mfn,
        flexible_expenses_by_mfn,
        expected_returns_monthly_stocks,
        expected_returns_monthly_bonds,
        precompute,
        expected_investment_tax_by_mfn,
        flex_priority,
        None,
    )
}

/// Expected trajectory and goal baselines using a declared savings allocation.
/// The optional allocation also enters the balance recovery calculation.
#[allow(clippy::too_many_arguments)]
pub fn compute_tpaw_expected_run_data_with_savings_allocation(
    params: &TpawRunParams,
    current_portfolio_balance: f64,
    income_by_mfn: &[f64],
    essential_expenses_by_mfn: &[f64],
    flexible_expenses_by_mfn: &[f64],
    expected_returns_monthly_stocks: f32,
    expected_returns_monthly_bonds: f32,
    precompute: &[TpawPerMonthEntry],
    // ADR 0080: per-month expected investment tax (USD). When `Some`, each
    // month's tax is subtracted from the expected balance as it advances, so
    // the anchor `wealth_starting[m]` is net of the predictable investment-tax
    // bill — making the flex-scale dial compare post-tax realized wealth to a
    // post-tax expectation. `None` ⇒ legacy tax-free anchor, byte-identical.
    expected_investment_tax_by_mfn: Option<&[f64]>,
    // ADR 0091: per-month per-priority flex demand tranches (`flex_priority[m]`
    // = senior-first `(demand_this_month, remaining_flex_pv)` per goal). `None`
    // ⇒ goal-blind expected run, byte-identical to the pre-0091 dial. The
    // expected run must use the SAME flex rule as the normal run so the wealth
    // anchor it produces is consistent with realized withdrawals.
    flex_priority: Option<&[Vec<(f64, f64)>]>,
    savings_stock_allocation: Option<f32>,
) -> TpawExpectedRunOutput {
    let num_months = precompute.len();
    let mut expected_data: Vec<TpawExpectedRunData> = Vec::with_capacity(num_months);
    let mut balance = current_portfolio_balance;

    // ADR 0092 per-priority normalizer. The normal-run dial scale for tranche
    // `k` is normalized against the expected financial wealth of the baseline
    // spending essentials + flex goals **senior-or-equal to k**. The most-junior
    // cohort (all goals) IS the main `balance` trajectory above, so we compute
    // only the `K-1` strictly-senior cohorts separately (`balance_cohort[k]`
    // spends essentials + tranches `0..=k`) and reuse the main balance for the
    // last column — making the most-junior goal byte-identical to ADR 0091.
    let n_tranches = match flex_priority {
        Some(tr) if !tr.is_empty() => tr[0].len(),
        _ => 0,
    };
    let n_senior_cohorts = n_tranches.saturating_sub(1);
    let mut balance_cohort = vec![current_portfolio_balance; n_senior_cohorts];
    let mut fw_by_tranche: Option<Vec<Vec<f64>>> = if n_tranches > 0 {
        Some(Vec::with_capacity(num_months))
    } else {
        None
    };

    for m in 0..num_months {
        expected_data.push(expected_month_data(
            balance,
            income_by_mfn[m],
            essential_expenses_by_mfn[m],
            flexible_expenses_by_mfn[m],
            &precompute[m],
            params.funding_rule,
        ));

        // ADR 0092: record the start-of-month per-tranche baselines (the senior
        // cohorts, then the all-goals main balance as the most-junior column),
        // then advance each senior cohort one expected month with its OWN senior
        // sub-slice of the priority tranches.
        if let (Some(tr), Some(rows)) = (flex_priority, fw_by_tranche.as_mut()) {
            let mut row = Vec::with_capacity(n_tranches);
            row.extend_from_slice(&balance_cohort);
            row.push(balance);
            rows.push(row);
            for (k, bal) in balance_cohort.iter_mut().enumerate() {
                let oc = single_month_with_savings_allocation(
                    m,
                    *bal,
                    params,
                    income_by_mfn[m],
                    essential_expenses_by_mfn[m],
                    flexible_expenses_by_mfn[m],
                    expected_returns_monthly_stocks,
                    expected_returns_monthly_bonds,
                    &precompute[m],
                    true,
                    None,
                    Some(&tr[m][0..=k]),
                    None,
                    None,
                    savings_stock_allocation,
                );
                *bal = oc.balance_ending;
                if let Some(tax) = expected_investment_tax_by_mfn {
                    *bal = (*bal - tax[m]).max(0.0);
                }
            }
        }

        let outcome = single_month_with_savings_allocation(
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
            flex_priority.map(|f| f[m].as_slice()),
            None,
            None,
            savings_stock_allocation,
        );
        balance = outcome.balance_ending;
        // ADR 0080: net the predictable investment-tax bill from the expected
        // trajectory. Clamp at 0 (tax can never exceed the balance it is
        // levied on; the clamp only guards a degenerate near-zero anchor).
        if let Some(tax) = expected_investment_tax_by_mfn {
            balance = (balance - tax[m]).max(0.0);
        }
    }

    TpawExpectedRunOutput {
        expected_data,
        fw_by_tranche,
    }
}

/// Run TPAW with constant expected returns. Produces `Vec<TpawExpectedRunData>`
/// (one per month) consumed by every normal run, plus the `RunResult`
/// (for diagnostics + tests).
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn run_tpaw_expected(
    params: &TpawRunParams,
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
            params.funding_rule,
        );
        expected_data.push(get_expected_run_data(
            precompute[m].stock_allocation_total_portfolio,
            precompute[m].legacy_stock_allocation,
            pre.wealth,
            balance,
            &pre.npv_constrained,
        ));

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
            None,
            None,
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

/// Run TPAW for one normal (Monte Carlo) path. Reads `expected_run_data`
/// produced by `run_tpaw_expected` to scale flexible/legacy spending.
///
/// `returns_by_month` is `&[(stocks, bonds)]` — paired monthly returns;
/// the caller chooses how to sample them (block bootstrap, etc.).
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn run_tpaw_normal(
    params: &TpawRunParams,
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
            None,
            None,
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

    RunResult {
        months,
        ending_balance: balance,
        num_insufficient_fund_months,
    }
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
        TpawRunParams,
        TpawPrecomputeShared,
        TpawPrecomputeRunInputs,
        Vec<TpawByMfn>,
        Vec<f64>,
        Vec<f64>,
        Vec<f64>,
    ) {
        let params = TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        };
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
        (params, shared, ri, pp, zero.clone(), zero.clone(), zero)
    }

    #[test]
    fn planned_month_matches_the_two_pass_decision_bit_for_bit() {
        fn bits(outcome: SingleMonthOutcomePublic) -> [u64; 12] {
            let m = outcome.month_result;
            [
                outcome.balance_ending.to_bits(),
                u64::from(outcome.insufficient_funds),
                m.balance_start.to_bits(),
                m.withdrawals_essential.to_bits(),
                m.withdrawals_flexible.to_bits(),
                m.withdrawals_discretionary.to_bits(),
                m.prescribed_discretionary.to_bits(),
                m.withdrawals_total.to_bits(),
                u64::from(m.from_savings_portfolio_rate.to_bits()),
                u64::from(m.after_withdrawals_allocation_savings_portfolio.to_bits()),
                u64::from(m.after_withdrawals_allocation_total_portfolio.to_bits()),
                u64::from(m.spending_tilt.to_bits()),
            ]
        }

        let (_, shared, ri, pp, _, _, _) = make_inputs(24, 3.);
        let pre = precompute_tpaw_for_run(&shared, &ri, &pp)[2];
        for rule in [FundingRule::Dial, FundingRule::Goals] {
            let expected = expected_month_data(20_000., 125., 300., 200., &pre, rule);
            for balance in [0., 325., 20_000., 100_000.] {
                for (start, ceiling, floor) in [(0, None, None), (6, Some(50.), Some(30.))] {
                    let params = TpawRunParams {
                        withdrawal_start_month: start,
                        discretionary_spending_ceiling: ceiling,
                        discretionary_spending_floor: floor,
                        funding_rule: rule,
                    };
                    let run = |params: &TpawRunParams, planned| {
                        single_month_with_spending(
                            2,
                            balance,
                            params,
                            125.,
                            300.,
                            200.,
                            -0.02,
                            0.01,
                            &pre,
                            false,
                            Some(&expected),
                            None,
                            None,
                            None,
                            None,
                            planned,
                        )
                    };
                    let previous = super::super::spending_policy::spending_decision(
                        true,
                        200.,
                        &params,
                        |params| run(params, false),
                    );
                    assert_eq!(bits(run(&params, true)), bits(previous));
                }
            }
        }
    }

    #[test]
    fn fixed_allocation_expected_goal_baselines_follow_account_returns() {
        use super::super::precompute::precompute_tpaw_for_run_with_horizon_pinned;
        let n = 24;
        let (mut params, shared, ri, mut pp, _, essential, flexible) = make_inputs(n, 2.);
        params.funding_rule = FundingRule::Goals;
        params.discretionary_spending_ceiling = Some(0.);
        for month in &mut pp {
            month.income = 1000.;
        }
        let income = vec![1000.; n];
        let pre = precompute_tpaw_for_run_with_horizon_pinned(&shared, &ri, &pp, None, Some(0.8));
        let goals = vec![vec![(0., 0.), (0., 0.)]; n];
        let result = compute_tpaw_expected_run_data_with_savings_allocation(
            &params,
            10000.,
            &income,
            &essential,
            &flexible,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pre,
            None,
            Some(&goals),
            Some(0.8),
        );
        let cohorts = result.fw_by_tranche.unwrap();
        let mut expected = 10000.;
        for (m, baseline) in result.expected_data.iter().enumerate() {
            assert!((baseline.financial_wealth_starting - expected).abs() < 1e-6);
            for cohort in &cohorts[m] {
                assert!((*cohort - expected).abs() < 1e-6);
            }
            expected = apply_allocation(
                0.8,
                ri.expected_monthly_stocks,
                ri.expected_monthly_bonds,
                expected + 1000.,
                0.,
            )
            .balance;
        }
    }

    // ---- Ported unit tests from upstream run_tpaw::tests (with renames) ----

    #[test]
    fn finite_outputs_for_typical_inputs() {
        let num_months = 12;
        let (params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, 2.0);
        let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
        let (result, expected_data) = run_tpaw_expected(
            &params,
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
    fn pre_retirement_discretionary_withdrawal_zero() {
        // Pre-retirement (month < withdrawal_start_month), the discretionary
        // bucket (our `discretionary` = upstream `general`) is forced to 0
        // by get_target_withdrawals.
        let num_months = 6;
        let (mut params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, 2.0);
        params.withdrawal_start_month = 3;
        let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
        let (result, _expected_data) = run_tpaw_expected(
            &params,
            100_000.0,
            &income,
            &essential,
            &flex,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        for mr in result.months.iter().take(3) {
            assert_eq!(mr.withdrawals_discretionary, 0.0);
        }
    }

    #[test]
    fn normal_run_round_trip_matches_expected_when_returns_match() {
        // When the normal run uses the SAME returns as the expected run,
        // the output should match the expected run path closely.
        let num_months = 6;
        let (params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, 2.0);
        let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
        let (expected_result, expected_data) = run_tpaw_expected(
            &params,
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
            &params,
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

    // ---- Human-capital dilution characterization (tk ky49me) ----
    //
    // These tests pin a deliberately counterintuitive property of TPAW's
    // wealth-relative discretionary dial. They are CHARACTERIZATION tests:
    // they document what the (faithful upstream) dial does, not a desired
    // change. The dial is `scale_flex = (1 + (W/W_anchor - 1) * eta)` where
    // `W = balance + income_NPV` (single_month.rs `wealth`, line ~77) and
    // `W_anchor` is the same quantity on the constant-expected-return run.
    // Because the income NPV (human capital) is bond-like — it sits in BOTH
    // the realized `W` and the forecast `W_anchor` and does not move with the
    // market — it DILUTES the percentage by which a given market surplus puts
    // the household ahead of its own forecast. So a household WITH a salary
    // reads as "less far ahead of plan" than the same portfolio WITHOUT one,
    // and funds the (identically-specified, amply-affordable) flexible goal
    // LESS in good markets, even though it is strictly richer.

    /// Run one TPAW household over a deterministic market and return the
    /// per-month `RunResult`.
    ///
    /// `monthly_income` is the salary credited every month (0.0 = no job).
    /// `monthly_flex` / `monthly_essential` are per-month spending targets —
    /// held identical across the with-job / without-job households so that the
    /// ONLY difference between the two runs is the salary (the human capital).
    /// `stock_ret` is the realized monthly stock return fed to EVERY month; the
    /// expected-run anchor always uses the fixed 5%/2% expected returns
    /// (`make_inputs`), so `stock_ret` above expected is a deterministic
    /// SURPLUS and below expected a deterministic SHORTFALL.
    #[allow(clippy::too_many_arguments)]
    fn run_household_with_rule(
        starting_balance: f64,
        monthly_income: f64,
        monthly_flex: f64,
        monthly_essential: f64,
        num_months: usize,
        gamma: f32,
        stock_ret: f32,
        funding_rule: FundingRule,
    ) -> RunResult {
        let (mut params, shared, ri, mut pp, mut income, mut essential, mut flex) =
            make_inputs(num_months, gamma);
        params.funding_rule = funding_rule;
        for m in 0..num_months {
            pp[m].income = monthly_income;
            pp[m].essential_expense = monthly_essential;
            pp[m].flexible_expense = monthly_flex;
            income[m] = monthly_income;
            essential[m] = monthly_essential;
            flex[m] = monthly_flex;
        }
        // The income schedule (`pp`) flows into the precompute's income NPV
        // (`npv.income_without_current_month`), which is exactly the bond-like
        // human capital that enters `wealth` and the anchor.
        let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
        let (_expected, expected_data) = run_tpaw_expected(
            &params,
            starting_balance,
            &income,
            &essential,
            &flex,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        let returns = vec![(stock_ret, ri.expected_monthly_bonds); num_months];
        run_tpaw_normal(
            &params,
            starting_balance,
            &income,
            &essential,
            &flex,
            &returns,
            &pc,
            &expected_data,
        )
    }

    /// `run_household_with_rule` pinned to the canonical `Dial` — the helper the
    /// existing characterization tests use unchanged.
    fn run_household(
        starting_balance: f64,
        monthly_income: f64,
        monthly_flex: f64,
        monthly_essential: f64,
        num_months: usize,
        gamma: f32,
        stock_ret: f32,
    ) -> RunResult {
        run_household_with_rule(
            starting_balance,
            monthly_income,
            monthly_flex,
            monthly_essential,
            num_months,
            gamma,
            stock_ret,
            FundingRule::Dial,
        )
    }

    // Pathological-by-design knobs. A modest $1M portfolio against a large
    // $2M/yr salary makes the bond-like human capital dominate total wealth,
    // so the dilution is large and unmistakable. $60k/yr discretionary goal;
    // zero essential (the essential floor is funded off-the-top, orthogonal to
    // the flex dial, and identical across the two households regardless).
    const DIL_MONTHS: usize = 120;
    const DIL_GAMMA: f32 = 2.0;
    const DIL_BALANCE: f64 = 1_000_000.0;
    const DIL_SALARY_MO: f64 = 2_000_000.0 / 12.0;
    const DIL_FLEX_MO: f64 = 60_000.0 / 12.0;
    const DIL_ESSENTIAL_MO: f64 = 0.0;

    /// The with-job and without-job households at a given realized monthly
    /// stock return — identical in every input except the salary.
    fn job_and_nojob(stock_ret: f32) -> (RunResult, RunResult) {
        let job = run_household(
            DIL_BALANCE,
            DIL_SALARY_MO,
            DIL_FLEX_MO,
            DIL_ESSENTIAL_MO,
            DIL_MONTHS,
            DIL_GAMMA,
            stock_ret,
        );
        let nojob = run_household(
            DIL_BALANCE,
            0.0,
            DIL_FLEX_MO,
            DIL_ESSENTIAL_MO,
            DIL_MONTHS,
            DIL_GAMMA,
            stock_ret,
        );
        (job, nojob)
    }

    /// `job_and_nojob` under an explicit funding rule — lets the ADR 0085 test
    /// run the SAME pathological fixture through `Goals`.
    fn job_and_nojob_with_rule(
        stock_ret: f32,
        funding_rule: FundingRule,
    ) -> (RunResult, RunResult) {
        let job = run_household_with_rule(
            DIL_BALANCE,
            DIL_SALARY_MO,
            DIL_FLEX_MO,
            DIL_ESSENTIAL_MO,
            DIL_MONTHS,
            DIL_GAMMA,
            stock_ret,
            funding_rule,
        );
        let nojob = run_household_with_rule(
            DIL_BALANCE,
            0.0,
            DIL_FLEX_MO,
            DIL_ESSENTIAL_MO,
            DIL_MONTHS,
            DIL_GAMMA,
            stock_ret,
            funding_rule,
        );
        (job, nojob)
    }

    #[test]
    fn risk_wealth_dial_makes_an_extra_asset_fund_a_divisible_goal_at_least_as_much() {
        // ADR 0085 — the FLIP of `an_extra_asset_funds_a_divisible_goal_less`.
        // Same pathological fixture (human capital dominates wealth) and the
        // same GOOD market that exposes the dominance violation under the dial.
        // Under the risk-wealth dial the surprise is normalized by FINANCIAL
        // wealth only, so the deterministic salary no longer dilutes the
        // boom-time response: the strictly-richer household funds the identical
        // divisible goal AT LEAST AS MUCH, restoring dominance.
        let surplus = 1.20_f32.powf(1.0 / 12.0) - 1.0;
        let (with_asset, without_asset) = job_and_nojob_with_rule(surplus, FundingRule::Goals);

        let m = 60;
        // Still strictly richer (the salary is real wealth; only its role in the
        // dial changed).
        assert!(
            with_asset.months[m].balance_start > without_asset.months[m].balance_start,
            "with={:.0} without={:.0}",
            with_asset.months[m].balance_start,
            without_asset.months[m].balance_start,
        );
        // The dominance violation is gone: richer funds the goal at least as much
        // (a tiny f32 tolerance guards the boundary).
        assert!(
            with_asset.months[m].withdrawals_flexible
                >= without_asset.months[m].withdrawals_flexible - 1.0,
            "richer must fund the divisible goal at least as much under Goals: \
             with={:.2} without={:.2}",
            with_asset.months[m].withdrawals_flexible,
            without_asset.months[m].withdrawals_flexible,
        );
    }

    #[test]
    fn an_extra_asset_funds_a_divisible_goal_less() {
        // THE behavior, minimal and mechanism-free. Two households identical in
        // every way EXCEPT one additionally holds a (large, bond-like) asset — so
        // it is strictly richer. Yet it funds the identical, divisible goal LESS.
        // That is the whole weirdness: more wealth buys LESS of a normal good — a
        // violation of "more wealth ⇒ at least as much of every normal good in
        // every state." We assert only that: richer, yet funds less. Not why (the
        // dial), not the bust-side mirror — just the dominance violation.
        //
        // Two preconditions, both behavioral (not mechanism leakage):
        //  - A GOOD market: the violation only appears when ahead of forecast; in
        //    a bad market the richer household funds MORE, which is not weird.
        //  - A LARGE extra asset: makes "strictly richer" unambiguous, so funding
        //    less is maximally counterintuitive (a small asset → a small, noisy
        //    gap that blunts the point).
        let surplus = 1.20_f32.powf(1.0 / 12.0) - 1.0;
        let (with_asset, without_asset) = job_and_nojob(surplus);

        let m = 60;
        assert!(
            with_asset.months[m].balance_start > without_asset.months[m].balance_start,
            "the household with the extra asset must be strictly richer: \
             with={:.0} without={:.0}",
            with_asset.months[m].balance_start,
            without_asset.months[m].balance_start,
        );
        assert!(
            with_asset.months[m].withdrawals_flexible
                < without_asset.months[m].withdrawals_flexible,
            "yet it funds the identical divisible goal LESS: with={:.0} without={:.0}",
            with_asset.months[m].withdrawals_flexible,
            without_asset.months[m].withdrawals_flexible,
        );
    }

    #[test]
    fn resource_monotonicity_holds_under_risk_wealth_but_the_dial_breaks_it_tax_free() {
        // THE AXIOM: weakly more resources ⇒ weakly more of a
        // divisible (normal) good, in EVERY market state. There is NO tax engine in
        // `single_month` math, so any violation here is a FUNDING-RULE defect — it
        // has nothing to do with the tax-routing artifact (rtc6sq), which lives in
        // the sequencer. This is the named invariant the two single-point behavior
        // tests each pin one corner of:
        //   - `an_extra_asset_funds_a_divisible_goal_less`              (Dial VIOLATES)
        //   - `risk_wealth_dial_makes_an_extra_asset_fund_..._as_much`  (Goals holds)
        // asserted here as a SWEEP so it cannot pass vacuously. The resource added is
        // the salary (human capital) of `job_and_nojob`'s richer household.
        let m = 60;
        let to_monthly = |annual_mult: f32| annual_mult.powf(1.0 / 12.0) - 1.0;
        // GOOD markets only — that is where the dilution violation lives and where
        // "strictly richer" is unambiguous in FINANCIAL wealth. (In a bust TPAW
        // amortizes consumption against the salary's human capital, drawing the
        // portfolio DOWN, so the with-salary household is no longer richer in
        // balance — a different, consumption-smoothing regime covered by
        // `human_capital_smooths_flex_spending_rather_than_penalizing_a_job`.)
        let booms = [1.10_f32, 1.15, 1.20, 1.30];

        // --- Goals: the axiom MUST hold across the whole boom sweep. ---
        for mult in booms {
            let (rich, poor) = job_and_nojob_with_rule(to_monthly(mult), FundingRule::Goals);
            assert!(
                rich.months[m].balance_start > poor.months[m].balance_start,
                "fixture invariant: the with-salary household must be strictly richer \
                 in a boom (annual x{mult})",
            );
            assert!(
                rich.months[m].withdrawals_flexible >= poor.months[m].withdrawals_flexible - 1.0,
                "Goals must satisfy resource monotonicity at annual x{mult}: \
                 richer funded {:.0} < poorer {:.0}",
                rich.months[m].withdrawals_flexible,
                poor.months[m].withdrawals_flexible,
            );
        }

        // --- Dial: characterize the TAX-FREE breach (boom-only). The strictly
        // richer household funds the identical divisible goal STRICTLY LESS in every
        // boom — the funding-rule layer's axiom violation, fixed by ADR 0085. (In a
        // bust the dilution cushions, so monotonicity is not at issue there.) ---
        for mult in booms {
            let (rich, poor) = job_and_nojob(to_monthly(mult));
            assert!(
                rich.months[m].withdrawals_flexible < poor.months[m].withdrawals_flexible,
                "the canonical dial is expected to BREAK resource monotonicity tax-free \
                 at annual x{mult}: richer funded {:.0}, poorer {:.0}",
                rich.months[m].withdrawals_flexible,
                poor.months[m].withdrawals_flexible,
            );
        }
    }

    #[test]
    fn human_capital_smooths_flex_spending_rather_than_penalizing_a_job() {
        // The completing half, so the finding above is read correctly. The
        // same dilution that SUPPRESSES the goal in booms CUSHIONS it in busts:
        // the steady salary makes flexible spending less responsive to the
        // market in BOTH directions. It is consumption-smoothing, not a penalty
        // on having a job — which is why "bug vs by-design" is a preference
        // call (which goals should flex with the market vs be funded when
        // affordable, ADR 0078), not a correctness bug in the dial.
        let surplus = 1.20_f32.powf(1.0 / 12.0) - 1.0;
        let shortfall = 0.88_f32.powf(1.0 / 12.0) - 1.0; // -12%/yr vs 5% expected
        let (job_up, nojob_up) = job_and_nojob(surplus);
        let (job_dn, nojob_dn) = job_and_nojob(shortfall);

        // No depletion either way, so the comparison is purely the dial — not a
        // jobless-household-ran-out-of-money confound.
        assert_eq!(nojob_up.num_insufficient_fund_months, 0);
        assert_eq!(nojob_dn.num_insufficient_fund_months, 0);

        // Boom => worker funds LESS; bust => worker funds MORE. Both robust
        // across the whole horizon once the path has diverged from plan.
        for m in 12..DIL_MONTHS {
            assert!(
                job_up.months[m].withdrawals_flexible < nojob_up.months[m].withdrawals_flexible,
                "boom: worker funded >= jobless at m={m}"
            );
            assert!(
                job_dn.months[m].withdrawals_flexible > nojob_dn.months[m].withdrawals_flexible,
                "bust: worker funded <= jobless at m={m}"
            );
        }
    }

    #[test]
    fn typing_the_goal_essential_removes_the_dilution_gap() {
        // The lever a goal-typing layer pulls: move a goal OUT of the
        // wealth-relative flexible bucket. An ESSENTIAL goal is funded
        // off-the-top (`get_target_withdrawals`: `essential =
        // current_month_essential_expense`, NOT scaled by the dial), so it is
        // funded at exactly target by BOTH households in every market — the
        // dilution gap pinned by the two tests above vanishes entirely.
        //
        // This pins the TARGET behavior a fund-when-affordable goal type must
        // produce ON THIS FIXTURE. It is a faithful proxy precisely because
        // the goal is always amply affordable here: a conditionally-essential
        // goal's fundability gate (ADR 0078) would always pass, so it would
        // fund at target with no dilution, exactly like the essential case.
        // (The essential vs conditionally-essential distinction only shows up
        // when the goal is NOT affordable, which these households never hit.)
        let surplus = 1.20_f32.powf(1.0 / 12.0) - 1.0;

        // The same $60k/yr goal, now in the ESSENTIAL slot rather than flexible.
        let job = run_household(
            DIL_BALANCE,
            DIL_SALARY_MO,
            0.0,         // flexible: none
            DIL_FLEX_MO, // essential: the goal
            DIL_MONTHS,
            DIL_GAMMA,
            surplus,
        );
        let nojob = run_household(
            DIL_BALANCE,
            0.0,
            0.0,
            DIL_FLEX_MO,
            DIL_MONTHS,
            DIL_GAMMA,
            surplus,
        );

        // No gap in ANY month: both fund the goal at exactly target, regardless
        // of job, wealth, or how far ahead of forecast each household sits.
        for m in 0..DIL_MONTHS {
            let (ej, en) = (
                job.months[m].withdrawals_essential,
                nojob.months[m].withdrawals_essential,
            );
            assert!(
                (ej - en).abs() < 1e-9,
                "essential goal should be gap-free at m={m}: job={ej} nojob={en}"
            );
            assert!(
                (ej - DIL_FLEX_MO).abs() < 1e-9,
                "essential goal should be funded at target at m={m}: {ej}"
            );
        }
    }

    /// Run one household over an arbitrary realized return PATH (not the single
    /// constant return `run_household` uses), so a boom-then-bust sequence can be
    /// expressed. The expected-run anchor still uses the fixed expected returns.
    fn run_path(
        balance: f64,
        income: f64,
        flex: f64,
        essential: f64,
        gamma: f32,
        returns: &[(f32, f32)],
    ) -> RunResult {
        run_path_with_rule(
            balance,
            income,
            flex,
            essential,
            gamma,
            returns,
            FundingRule::Dial,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn run_path_with_rule(
        balance: f64,
        income: f64,
        flex: f64,
        essential: f64,
        gamma: f32,
        returns: &[(f32, f32)],
        funding_rule: FundingRule,
    ) -> RunResult {
        let n = returns.len();
        let (mut params, shared, ri, mut pp, mut inc, mut ess, mut fx) = make_inputs(n, gamma);
        params.funding_rule = funding_rule;
        for m in 0..n {
            pp[m].income = income;
            pp[m].essential_expense = essential;
            pp[m].flexible_expense = flex;
            inc[m] = income;
            ess[m] = essential;
            fx[m] = flex;
        }
        let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
        let (_e, ed) = run_tpaw_expected(
            &params,
            balance,
            &inc,
            &ess,
            &fx,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
        );
        run_tpaw_normal(&params, balance, &inc, &ess, &fx, returns, &pc, &ed)
    }

    #[test]
    fn adding_a_flexible_goal_breaches_the_essential_floor_with_no_income() {
        // CHARACTERIZATION of an UNEXPECTED behavior (surfaced 2026-06-17 in the
        // lifelong-donation study): adding a *flexible* goal — nominally
        // SUBORDINATE to essentials (drained only AFTER them each month,
        // `withdrawal/common.rs`) — can MANUFACTURE an essential-floor breach in a
        // household with NO income. Two households identical in every input except
        // one also funds a flexible goal: same starting wealth, same essential
        // floor, same market. The essentials-only household funds its floor every
        // month; the one with the flexible goal does not.
        //
        // Mechanism: the monthly flex draw is `target × wealth-vs-forecast scale`
        // (`get_target_withdrawals`), NOT an amount reserved against future
        // essentials. With no income that draw depletes the portfolio; and because
        // the expected-run ANCHOR assumes the same spending, realized wealth tracks
        // it, so the dial never reads "behind plan" and never trims flex in time.
        // The portfolio runs dry and the essential floor goes unfunded in later
        // months. The essentials-only household never breaches — its floor is
        // reserved by the amortization (and TPAW spends the rest down as
        // discretionary, so it too ends at ~0, but always funds the floor first).
        //
        // Constant EXPECTED returns (realized == anchor ⇒ flex dial ≈ 1) keep the
        // path minimal: the breach is pure depletion, not a boom/bust sequence.
        let months = 120;
        let stock = 1.05_f32.powf(1.0 / 12.0) - 1.0;
        let bonds = 1.02_f32.powf(1.0 / 12.0) - 1.0;
        let returns = vec![(stock, bonds); months];

        let balance = 300_000.0;
        let essential = 1_000.0; // $12k/yr floor — comfortably sustainable ALONE
        let flex = 8_000.0; // the ambitious added flexible goal

        let with_flex = run_path(balance, 0.0, flex, essential, 2.0, &returns);
        let without_flex = run_path(balance, 0.0, 0.0, essential, 2.0, &returns);

        let essential_breach_months = |r: &RunResult| {
            r.months
                .iter()
                .filter(|m| m.withdrawals_essential < essential - 1.0)
                .count()
        };

        // The essentials-only household funds its floor in EVERY month.
        assert_eq!(
            essential_breach_months(&without_flex),
            0,
            "essentials-only household must never breach its floor"
        );
        // Adding the flexible goal manufactures an essential breach across many
        // later months (~85 on this fixture; assert >> 0 to stay platform-robust).
        assert!(
            essential_breach_months(&with_flex) > 12,
            "the added flexible goal must breach the essential floor: breached {} months",
            essential_breach_months(&with_flex)
        );
    }

    #[test]
    fn risk_wealth_dial_keeps_a_flexible_goal_from_breaching_the_essential_floor() {
        // ADR 0085 — the FLIP of
        // `adding_a_flexible_goal_breaches_the_essential_floor_with_no_income`.
        // Identical no-income fixture (the floor is comfortably sustainable
        // ALONE; the ambitious flexible goal is what manufactures the breach
        // under the dial). Under the risk-wealth dial the flexible draw is
        // amortized from the affordability-constrained PV — net of the essential
        // reserve — so it can never deplete the floor: ZERO essential breaches,
        // exactly like the essentials-only household.
        let months = 120;
        let stock = 1.05_f32.powf(1.0 / 12.0) - 1.0;
        let bonds = 1.02_f32.powf(1.0 / 12.0) - 1.0;
        let returns = vec![(stock, bonds); months];

        let balance = 300_000.0;
        let essential = 1_000.0;
        let flex = 8_000.0;

        let with_flex = run_path_with_rule(
            balance,
            0.0,
            flex,
            essential,
            2.0,
            &returns,
            FundingRule::Goals,
        );

        let essential_breach_months = with_flex
            .months
            .iter()
            .filter(|m| m.withdrawals_essential < essential - 1.0)
            .count();

        assert_eq!(
            essential_breach_months, 0,
            "Goals must fund the essential floor in every month even with the \
             added flexible goal: breached {essential_breach_months} months"
        );
        // And the flexible goal is still funded from the surplus (sanity: the
        // fix is not "fund zero flex"). Early months, before the surplus is
        // exhausted, draw a positive flexible amount.
        assert!(
            with_flex.months[0].withdrawals_flexible > 0.0,
            "Goals should still fund flex from the surplus above essentials: m0={:.2}",
            with_flex.months[0].withdrawals_flexible
        );
    }

    #[test]
    fn risk_wealth_dial_matches_the_dial_when_flex_is_affordable() {
        // ADR 0085 identity guard: when the flexible goal is comfortably
        // affordable (large portfolio, modest flex, essentials covered), the
        // risk-wealth dial funds flex IDENTICALLY to the canonical dial — the
        // affordability ratio is 1.0 so the throttle is a no-op, and with no
        // income the financial-wealth ratio equals the total-wealth ratio.
        // Pins the ADR claim and would have caught the amortization bug that
        // gutted affordable flex to ~0 across the whole goal stack.
        let balance = 5_000_000.0; // funds essentials + flex many times over
        let flex = 1_000.0; // $12k/yr — trivially affordable here
        let essential = 1_000.0; // $12k/yr floor
        let stock = 1.05_f32.powf(1.0 / 12.0) - 1.0; // realized == expected ⇒ scale ≈ 1
        let dial = run_household_with_rule(
            balance,
            0.0,
            flex,
            essential,
            120,
            2.0,
            stock,
            FundingRule::Dial,
        );
        let rw = run_household_with_rule(
            balance,
            0.0,
            flex,
            essential,
            120,
            2.0,
            stock,
            FundingRule::Goals,
        );
        for m in 0..120 {
            let (d, r) = (
                dial.months[m].withdrawals_flexible,
                rw.months[m].withdrawals_flexible,
            );
            assert!(
                d > 0.0,
                "affordable flex must be funded by the dial at m={m}: {d}"
            );
            assert!(
                (d - r).abs() <= d.abs() * 1e-6 + 1e-6,
                "risk-wealth must match the dial when flex is affordable at m={m}: dial={d} rw={r}"
            );
        }
    }

    // ---- ADR 0092: per-priority normalizer (goal-set monotonicity, 2nd channel) ----

    #[test]
    fn per_priority_baseline_makes_a_senior_cohort_junior_independent() {
        // ADR 0092 forcing case at the MATH layer. The `Goals` dial scale
        // for a flex tranche is normalized against an expected-financial-wealth
        // baseline. ADR 0091 used ONE baseline that spends ALL flex goals, so a
        // junior goal's planned spend lowered it and inflated a SENIOR goal's
        // funding (the 2nd goal-set-monotonicity channel). ADR 0092 normalizes
        // each tranche against the baseline spending essentials + goals
        // senior-or-equal to it.
        //
        // This pins the fix at its source: the senior cohort baseline
        // (`fw_by_tranche[m][0]`) is IDENTICAL whether or not a junior goal
        // exists, while the all-goals baseline (the last column) is strictly
        // LOWER when the junior goal spends — i.e. the coupling lives only in the
        // junior-inclusive column, never in the senior's.
        let num_months = 24;
        let gamma = 2.0_f32;
        let (mut params, shared, ri, mut pp, income, essential_v, _flex) =
            make_inputs(num_months, gamma);
        // Canonical default: discretionary ceiling 0, so the expected baseline's
        // residual (general) bucket is not spent — the cohort trajectories differ
        // ONLY by the flex goals their priority sub-slice funds.
        params.discretionary_spending_ceiling = Some(0.0);
        params.funding_rule = FundingRule::Goals;

        let balance = 5_000_000.0; // huge ⇒ every tranche is fully affordable
        let ess = 1_000.0;
        let senior = 2_000.0;
        let junior = 3_000.0;
        let mut essential = essential_v;
        let mut flex_full = vec![0.0_f64; num_months];
        for m in 0..num_months {
            essential[m] = ess;
            flex_full[m] = senior + junior;
            pp[m].essential_expense = ess;
            pp[m].flexible_expense = senior + junior; // SHARED precompute (full flex)
        }
        // ONE shared precompute (built with the full flex schedule) is passed to
        // BOTH configs, so the senior cohort's trajectory cannot differ via the
        // NPV/allocation path — isolating the spending coupling the fix targets.
        let pc = precompute_tpaw_for_run(&shared, &ri, &pp);

        // Tranches: senior-first `(demand, remaining_pv)`. With a 5M portfolio
        // and tiny demands every tranche is fully affordable, so `remaining_pv`
        // is non-binding; 0.0 keeps the fixture minimal.
        let with_junior: Vec<Vec<(f64, f64)>> = (0..num_months)
            .map(|_| vec![(senior, 0.0), (junior, 0.0)])
            .collect();
        let senior_only: Vec<Vec<(f64, f64)>> =
            (0..num_months).map(|_| vec![(senior, 0.0)]).collect();

        let out_with = compute_tpaw_expected_run_data(
            &params,
            balance,
            &income,
            &essential,
            &flex_full,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
            None,
            Some(&with_junior),
        );
        let out_without = compute_tpaw_expected_run_data(
            &params,
            balance,
            &income,
            &essential,
            &flex_full,
            ri.expected_monthly_stocks,
            ri.expected_monthly_bonds,
            &pc,
            None,
            Some(&senior_only),
        );

        let fw_with = out_with
            .fw_by_tranche
            .expect("with-junior produces baselines");
        let fw_without = out_without
            .fw_by_tranche
            .expect("senior-only produces baselines");

        for m in 0..num_months {
            // Senior cohort (column 0) is byte-identical with or without the
            // junior goal — the defect (junior demand inflating senior funding)
            // is gone at its source.
            assert_eq!(
                fw_with[m][0], fw_without[m][0],
                "senior cohort baseline must be junior-independent at m={m}: \
                 with={} without={}",
                fw_with[m][0], fw_without[m][0],
            );
        }
        // And the coupling genuinely exists in the all-goals column: spending the
        // junior goal lowers the last (most-junior) baseline below the senior
        // cohort once it has drawn for a while.
        let last = fw_with[num_months - 1].len() - 1;
        assert!(
            fw_with[num_months - 1][last] < fw_with[num_months - 1][0] - 1.0,
            "the all-goals baseline must be lower than the senior cohort once the \
             junior goal has spent: all-goals={} senior={}",
            fw_with[num_months - 1][last],
            fw_with[num_months - 1][0],
        );
    }

    // ---- Property tests ----

    use proptest::prelude::*;

    proptest! {
        // Balance ≥ 0 after every month of an expected-returns run with
        // non-negative inputs.
        #[test]
        fn balance_non_negative_post_month(
            num_months in 1usize..24,
            gamma in 1.0_f32..10.0,
            initial in 0.0_f64..1_000_000.0,
        ) {
            let (params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, gamma);
            let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
            let (result, _) = run_tpaw_expected(
                &params,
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
            let (params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, gamma);
            let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
            let (result, _) = run_tpaw_expected(
                &params,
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
            let (params, shared, ri, pp, income, essential, flex) = make_inputs(num_months, gamma);
            let pc = precompute_tpaw_for_run(&shared, &ri, &pp);
            let (r1, e1) = run_tpaw_expected(
                &params,
                100_000.0,
                &income,
                &essential,
                &flex,
                ri.expected_monthly_stocks,
                ri.expected_monthly_bonds,
                &pc,
            );
            let (r2, e2) = run_tpaw_expected(
                &params,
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
