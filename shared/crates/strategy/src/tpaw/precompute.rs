//! Per-(run, month) precomputation for TPAW: backward NPV scan with
//! per-month Merton allocation and spending tilt.
//!
//! Verbatim port from upstream `~/Projects/tpaw/src/lib/simulate/run/tpaw_precompute.rs`
//! with our vocabulary rename applied:
//!
//! | Upstream TPAW                                                | Ours                                      |
//! |--------------------------------------------------------------|-------------------------------------------|
//! | `TpawNpvApprox.discretionary_expenses_without_current_month` | `flexible_expenses_without_current_month` |
//! | `TpawByMfn.discretionary_expense`                            | `flexible_expense`                        |
//!
//! (The upstream type name `TpawNpvApprox` is preserved as `TpawNpvApprox`
//! for proximity to the rest of the math; only the discretionary↔flexible
//! field rename applies. The "general" bucket lives in `single_month.rs`,
//! not here — precompute is about cashflow NPV, not the policy lever.)
//!
//! ## Algorithm
//!
//! For each month index m in [0, num_months), compute:
//! - `income_without_current_month` — NPV of income at months > m (bond rate)
//! - `essential_expenses_without_current_month` — NPV of essentials at months > m (bond rate)
//! - `flexible_expenses_without_current_month` — NPV of flexibles at months > m (portfolio rate)
//! - `legacy_exact` — `legacy_target / (1 + r_legacy_portfolio)^(h - m)`, where
//!   `h` is the plan-end (spending-planning) horizon (= `num_months` by default,
//!   so this is `num_months - m` unless a shorter plan-end horizon is supplied)
//! - `stock_allocation_total_portfolio` — Merton α at month m's γ
//! - `legacy_stock_allocation` — Merton α at bequest_gamma (constant)
//! - `spending_tilt` — Merton's spending tilt at month m's γ
//! - `cumulative_1_plus_g_over_1_plus_r` — backward sum used for discretionary → withdrawal conversion
//!
//! Implemented as a single backward scan with O(N) cost.
//!
//! Upstream's `precompute_tpaw_parallel` (rayon-driven multi-run version)
//! and `extract_stock_allocation_total_portfolio_for_month_0_by_mfn` are
//! omitted: the `TpawStrategy` impl calls `precompute_tpaw_for_run`
//! directly per path, and the planner-UI helper isn't a Phase 1d.5
//! consumer.

use super::mertons::{
    EffectiveClosure, MertonsResult, effective_mertons_formula, get_effective_closure,
};

#[derive(Clone, Copy, Debug)]
pub(crate) struct TpawNpvApprox {
    pub(crate) income_without_current_month: f64,
    pub(crate) essential_expenses_without_current_month: f64,
    pub(crate) flexible_expenses_without_current_month: f64,
    pub(crate) legacy_exact: f64,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct TpawPerMonthEntry {
    pub(crate) npv_approx: TpawNpvApprox,
    /// Merton's α for THIS month (savings-portfolio stock fraction at the
    /// total-portfolio level, before the run-loop's constrained reweighting).
    pub(crate) stock_allocation_total_portfolio: f32,
    /// Merton's α for the bequest_gamma (constant across months for a given run).
    pub(crate) legacy_stock_allocation: f32,
    /// Merton's spending tilt for THIS month.
    pub(crate) spending_tilt: f32,
    /// Backward sum of `(1 + spending_tilt[j]) / (1 + r_portfolio[j])` from
    /// month_index onward — the PV factor used to convert the constrained
    /// discretionary-spending budget into a per-month withdrawal target.
    pub(crate) cumulative_1_plus_g_over_1_plus_r: f32,
}

/// Per-month plan-params snapshot consumed by the precompute scan.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TpawByMfn {
    pub(crate) income: f64,
    pub(crate) essential_expense: f64,
    pub(crate) flexible_expense: f64,
    pub(crate) consumption_gamma: f32,
}

/// Per-run scalar inputs for the TPAW precompute.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TpawPrecomputeRunInputs {
    pub(crate) expected_monthly_stocks: f32,
    pub(crate) expected_monthly_bonds: f32,
    pub(crate) expected_annual_stocks: f32,
    pub(crate) expected_annual_bonds: f32,
}

/// Annualized log-variance of stock returns + global preference inputs.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TpawPrecomputeShared {
    pub(crate) annual_empirical_log_variance_stocks: f32,
    pub(crate) time_preference: f32,
    pub(crate) annual_additional_spending_tilt: f32,
    pub(crate) bequest_gamma: f32,
    pub(crate) legacy_target: f64,
}

/// Compute the precompute table for a single run, num_months entries.
/// Returns a Vec of length `params_by_mfn.len()`, one entry per month index.
///
/// Amortizes the general/discretionary bucket over the full schedule — the
/// pre-ADR-0081 behavior. Thin wrapper over
/// [`precompute_tpaw_for_run_with_horizon`] with no spending-planning horizon.
pub(crate) fn precompute_tpaw_for_run(
    shared: &TpawPrecomputeShared,
    run_inputs: &TpawPrecomputeRunInputs,
    params_by_mfn: &[TpawByMfn],
) -> Vec<TpawPerMonthEntry> {
    precompute_tpaw_for_run_with_horizon(shared, run_inputs, params_by_mfn, None)
}

/// As [`precompute_tpaw_for_run`], but the discretionary-withdrawal amortization
/// factor `cumulative_1_plus_g_over_1_plus_r` is summed only over the first
/// `spending_planning_horizon_months` months instead of the full schedule
/// (ADR 0081 Decision 1).
///
/// This decouples TPAW's *spending* horizon from the *simulation* horizon. The
/// NPV accumulations (income / essential / flexible / legacy) still run over the
/// full schedule — essentials and income stay reserved to the sim's forced-death
/// horizon (the longevity-safe floor) — and only the GENERAL spend-down is
/// re-amortized over the household's realistic spending horizon (its expected
/// lifespan, supplied by the runner). Months at or beyond the horizon are past
/// the spending plan: each is its own terminal month (`cumulative = 1.0`) and is
/// not carried into the `[0, h)` accumulation, so the surplus is planned to be
/// spent down by `h` rather than by age 111. `None` ⇒ the full schedule
/// (byte-identical to the pre-0081 behavior).
pub(crate) fn precompute_tpaw_for_run_with_horizon(
    shared: &TpawPrecomputeShared,
    run_inputs: &TpawPrecomputeRunInputs,
    params_by_mfn: &[TpawByMfn],
    spending_planning_horizon_months: Option<usize>,
) -> Vec<TpawPerMonthEntry> {
    precompute_tpaw_for_run_with_horizon_pinned(
        shared,
        run_inputs,
        params_by_mfn,
        spending_planning_horizon_months,
        None,
    )
}

/// As [`precompute_tpaw_for_run_with_horizon`], but with the per-month Merton
/// stock allocation PINNED to a fixed weight (the flat-optimum study's fixed-W
/// arms). The pin replaces the allocation everywhere it prices the
/// portfolio — the flexible-NPV discount rate, the amortization factor, the
/// legacy discount, and the emitted `stock_allocation_total_portfolio` — so
/// the spending budget is consistent with actually holding W rather than the
/// Merton share. `spending_tilt` stays γ-derived on purpose: the pin fixes the
/// allocation dial, not the household's spending-shape preferences. `None` ⇒
/// byte-identical to the unpinned scan.
pub(crate) fn precompute_tpaw_for_run_with_horizon_pinned(
    shared: &TpawPrecomputeShared,
    run_inputs: &TpawPrecomputeRunInputs,
    params_by_mfn: &[TpawByMfn],
    spending_planning_horizon_months: Option<usize>,
    pinned_stock_allocation: Option<f32>,
) -> Vec<TpawPerMonthEntry> {
    let num_months = params_by_mfn.len();
    let horizon = spending_planning_horizon_months
        .unwrap_or(num_months)
        .min(num_months);

    let annual_equity_premium =
        run_inputs.expected_annual_stocks - run_inputs.expected_annual_bonds;
    let closure: EffectiveClosure = get_effective_closure(
        run_inputs.expected_annual_bonds,
        annual_equity_premium,
        shared.annual_empirical_log_variance_stocks,
        shared.time_preference,
        shared.annual_additional_spending_tilt,
    );

    let legacy_merton: MertonsResult = effective_mertons_formula(closure, shared.bequest_gamma);
    let legacy_stock_allocation = pinned_stock_allocation.unwrap_or(legacy_merton.stock_allocation);

    let monthly_equity_premium =
        run_inputs.expected_monthly_stocks - run_inputs.expected_monthly_bonds;
    let one_over_1p_bonds = 1.0_f32 / (1.0_f32 + run_inputs.expected_monthly_bonds);

    let r_legacy_monthly_portfolio =
        monthly_equity_premium * legacy_stock_allocation + run_inputs.expected_monthly_bonds;

    let mut out: Vec<TpawPerMonthEntry> = Vec::with_capacity(num_months);

    // Backward scan: accumulate NPV from month num_months-1 down to 0.
    // For each m, snapshot the "_without_current_month" values BEFORE
    // applying j == m's contribution. This mirrors upstream's per-(run, month)
    // independent backward-loop semantics with a single scan.
    let mut npv_income_with: f64 = 0.0;
    let mut npv_essential_with: f64 = 0.0;
    let mut npv_flexible_with: f64 = 0.0;
    let mut cumulative_g_over_r: f32 = 0.0;
    let mut previous_gamma = shared.bequest_gamma.to_bits();
    let mut merton = legacy_merton;

    for m in (0..num_months).rev() {
        let p = params_by_mfn[m];

        let gamma = p.consumption_gamma.to_bits();
        if gamma != previous_gamma {
            merton = effective_mertons_formula(closure, p.consumption_gamma);
            previous_gamma = gamma;
        }
        let stock_allocation = pinned_stock_allocation.unwrap_or(merton.stock_allocation);
        let one_plus_r_portfolio =
            1.0_f32 + monthly_equity_premium * stock_allocation + run_inputs.expected_monthly_bonds;
        let one_over_one_plus_r_portfolio = 1.0_f32 / one_plus_r_portfolio;

        // Backward NPV recurrence: acc = acc * factor + cashflow
        // (mirrors upstream's `CURRENCY_NPV_MA = fma`). Income and
        // essentials discount at the bond rate; flexibles discount at
        // the portfolio rate.
        npv_income_with = npv_income_with * (one_over_1p_bonds as f64) + p.income;
        npv_essential_with = npv_essential_with * (one_over_1p_bonds as f64) + p.essential_expense;
        npv_flexible_with =
            npv_flexible_with * (one_over_one_plus_r_portfolio as f64) + p.flexible_expense;

        let one_plus_g_over_1_plus_r = (1.0_f32 + merton.spending_tilt) / one_plus_r_portfolio;
        // ADR 0081 D1: accumulate the general-bucket amortization factor only
        // within the spending-planning window `[0, horizon)`. Months at/after
        // the horizon are terminal (cumulative = 1.0) and do not carry into the
        // window — the backward scan reaches `m == horizon - 1` with the
        // accumulator still 0, so it restarts there exactly as a plan ending at
        // `horizon` would. With `horizon == num_months` this is the original
        // unconditional recurrence (byte-identical).
        let cumulative_entry = if m < horizon {
            cumulative_g_over_r = cumulative_g_over_r * one_plus_g_over_1_plus_r + 1.0_f32;
            cumulative_g_over_r
        } else {
            1.0_f32
        };

        // Parameter disconnection (NOT a formula change): the legacy bequest is
        // discounted to the PLAN-END horizon, like every other plan-bound slot —
        // not the SIM horizon. These were one number; D1 already split the
        // amortization slot off the sim horizon, and this splits the legacy slot
        // the same way (tk generalizes both). `horizon == num_months` (the
        // default, and every no-D1 / zero-bequest path) ⇒ `horizon - m`
        // identically equals `num_months - m`, so all existing goldens are
        // byte-identical; only the ADR 0083 annuitize-the-floor strategy (plan-end
        // horizon < sim horizon AND a positive `legacy_target` = the priced
        // annuity premium) sees the difference — there the premium is reserved AT
        // the annuity date instead of at its near-zero PV at age 111. Past
        // plan-end the exponent clamps at 0 (bequest due / overdue); that branch
        // is unreachable when the horizons coincide, so it never moves a golden.
        let exponent = horizon.saturating_sub(m) as f32;
        let legacy_denominator = (1.0_f32 + r_legacy_monthly_portfolio).powf(exponent);
        let legacy_npv = (shared.legacy_target as f32) / legacy_denominator;

        out.push(TpawPerMonthEntry {
            npv_approx: TpawNpvApprox {
                income_without_current_month: npv_income_with - p.income,
                essential_expenses_without_current_month: npv_essential_with - p.essential_expense,
                flexible_expenses_without_current_month: npv_flexible_with - p.flexible_expense,
                legacy_exact: legacy_npv as f64,
            },
            stock_allocation_total_portfolio: stock_allocation,
            legacy_stock_allocation,
            spending_tilt: merton.spending_tilt,
            cumulative_1_plus_g_over_1_plus_r: cumulative_entry,
        });
    }

    out.reverse();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shared() -> TpawPrecomputeShared {
        TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: 0.04,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: 4.0,
            legacy_target: 0.0,
        }
    }

    fn run_inputs() -> TpawPrecomputeRunInputs {
        TpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            expected_annual_stocks: 0.05,
            expected_annual_bonds: 0.02,
        }
    }

    /// ADR 0081 D1: the spending-planning horizon caps the discretionary
    /// amortization without touching the NPVs; `None` is byte-identical to the
    /// full schedule; a shorter horizon amortizes the surplus faster.
    #[test]
    fn spending_horizon_caps_amortization_only() {
        let params: Vec<TpawByMfn> = (0..36)
            .map(|_| TpawByMfn {
                income: 100.0,
                essential_expense: 10.0,
                flexible_expense: 5.0,
                consumption_gamma: 2.0,
            })
            .collect();
        let full = precompute_tpaw_for_run(&shared(), &run_inputs(), &params);
        let none = precompute_tpaw_for_run_with_horizon(&shared(), &run_inputs(), &params, None);
        // `None` ⇒ byte-identical to the full-schedule wrapper.
        for (a, b) in none.iter().zip(full.iter()) {
            assert_eq!(
                a.cumulative_1_plus_g_over_1_plus_r,
                b.cumulative_1_plus_g_over_1_plus_r
            );
        }

        let h = 12usize;
        let capped =
            precompute_tpaw_for_run_with_horizon(&shared(), &run_inputs(), &params, Some(h));
        // Months at/after the horizon are terminal (spend remaining over 1 month).
        for entry in &capped[h..] {
            assert_eq!(entry.cumulative_1_plus_g_over_1_plus_r, 1.0);
        }
        // The last in-window month restarts the accumulation at exactly 1.0.
        assert!((capped[h - 1].cumulative_1_plus_g_over_1_plus_r - 1.0).abs() < 1e-5);
        // A shorter spending horizon ⇒ smaller amortization factor at month 0 ⇒
        // a larger monthly discretionary withdrawal (the dying-rich fix).
        assert!(
            capped[0].cumulative_1_plus_g_over_1_plus_r < full[0].cumulative_1_plus_g_over_1_plus_r,
            "capped[0] {} should be < full[0] {}",
            capped[0].cumulative_1_plus_g_over_1_plus_r,
            full[0].cumulative_1_plus_g_over_1_plus_r
        );
        // The NPV liabilities are unchanged by the spending-horizon cap.
        for (a, b) in capped.iter().zip(full.iter()) {
            assert_eq!(
                a.npv_approx.essential_expenses_without_current_month,
                b.npv_approx.essential_expenses_without_current_month
            );
            assert_eq!(
                a.npv_approx.income_without_current_month,
                b.npv_approx.income_without_current_month
            );
        }
        // In-window cumulative equals a fresh run truncated to `h` months — the
        // per-month factors don't depend on `num_months`, only on the schedule.
        let truncated = precompute_tpaw_for_run(&shared(), &run_inputs(), &params[..h]);
        for m in 0..h {
            assert!(
                (capped[m].cumulative_1_plus_g_over_1_plus_r
                    - truncated[m].cumulative_1_plus_g_over_1_plus_r)
                    .abs()
                    < 1e-5,
                "m={m}: capped {} vs truncated {}",
                capped[m].cumulative_1_plus_g_over_1_plus_r,
                truncated[m].cumulative_1_plus_g_over_1_plus_r
            );
        }
    }

    // ---- Ported unit tests from upstream tpaw_precompute.rs::tests ----

    #[test]
    fn npv_zero_when_all_amounts_zero() {
        let params: Vec<TpawByMfn> = (0..12)
            .map(|_| TpawByMfn {
                income: 0.0,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                consumption_gamma: 2.0,
            })
            .collect();
        let out = precompute_tpaw_for_run(&shared(), &run_inputs(), &params);
        assert_eq!(out.len(), 12);
        for entry in &out {
            assert_eq!(entry.npv_approx.income_without_current_month, 0.0);
            assert_eq!(
                entry.npv_approx.essential_expenses_without_current_month,
                0.0
            );
            assert_eq!(
                entry.npv_approx.flexible_expenses_without_current_month,
                0.0
            );
            assert_eq!(entry.npv_approx.legacy_exact, 0.0);
        }
    }

    #[test]
    fn cumulative_g_over_r_decreases_at_later_months() {
        // With same RRA and same returns, the backward sum is largest at
        // month 0 (covers all future months) and 1 at month num_months-1.
        let params: Vec<TpawByMfn> = (0..24)
            .map(|_| TpawByMfn {
                income: 0.0,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                consumption_gamma: 2.0,
            })
            .collect();
        let out = precompute_tpaw_for_run(&shared(), &run_inputs(), &params);
        assert!(
            out[0].cumulative_1_plus_g_over_1_plus_r > out[12].cumulative_1_plus_g_over_1_plus_r
        );
        assert!(
            out[12].cumulative_1_plus_g_over_1_plus_r > out[23].cumulative_1_plus_g_over_1_plus_r
        );
        // Last month: cumulative is exactly the contribution from that single month
        // ((1+g)/(1+r) factor times zero plus 1.0).
        assert!((out[23].cumulative_1_plus_g_over_1_plus_r - 1.0).abs() < 1e-5);
    }

    #[test]
    fn legacy_npv_matches_formula() {
        // legacy_target = 1000, num_months = 12, all RRA = 4.
        // legacy_npv at month_index m = 1000 / (1 + r_legacy)^(num_months - m)
        let mut s = shared();
        s.legacy_target = 1000.0;
        s.bequest_gamma = 4.0;
        let params: Vec<TpawByMfn> = (0..12)
            .map(|_| TpawByMfn {
                income: 0.0,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                consumption_gamma: 4.0,
            })
            .collect();
        let ri = run_inputs();
        let out = precompute_tpaw_for_run(&s, &ri, &params);
        let monthly_equity_premium = ri.expected_monthly_stocks - ri.expected_monthly_bonds;
        let alpha_legacy = out[0].legacy_stock_allocation;
        let r_legacy = monthly_equity_premium * alpha_legacy + ri.expected_monthly_bonds;
        for (m, entry) in out.iter().enumerate() {
            let expected = 1000.0_f32 / (1.0_f32 + r_legacy).powf((12 - m) as f32);
            let actual = entry.npv_approx.legacy_exact as f32;
            let rel = (actual - expected).abs() / expected.abs().max(1e-6);
            assert!(rel < 1e-4, "m={m} expected={expected} actual={actual}");
        }
    }

    /// ADR 0083 / parameter disconnection: with a plan-end horizon
    /// SHORTER than the sim horizon and a positive `legacy_target`, the bequest
    /// discounts to the plan-end horizon `h` (so it is reserved IN FULL at `h`,
    /// not at its near-zero PV at the sim end), and the exponent clamps at 0 past
    /// `h`. With `h == num_months` (the `None`/default case) it is byte-identical
    /// to the sim-horizon discounting — the existing `legacy_npv_matches_formula`
    /// test pins that branch.
    #[test]
    fn legacy_discounts_to_plan_end_horizon_when_shorter() {
        let mut s = shared();
        s.legacy_target = 1000.0;
        s.bequest_gamma = 4.0;
        let num_months = 24;
        let h = 6; // plan-end (annuity date) well before the sim horizon
        let params: Vec<TpawByMfn> = (0..num_months)
            .map(|_| TpawByMfn {
                income: 0.0,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                consumption_gamma: 4.0,
            })
            .collect();
        let ri = run_inputs();
        let out = precompute_tpaw_for_run_with_horizon(&s, &ri, &params, Some(h));
        let monthly_equity_premium = ri.expected_monthly_stocks - ri.expected_monthly_bonds;
        let r_legacy =
            monthly_equity_premium * out[0].legacy_stock_allocation + ri.expected_monthly_bonds;

        // At the plan-end horizon the full bequest is reserved (exponent 0).
        let at_h = out[h].npv_approx.legacy_exact as f32;
        assert!(
            (at_h - 1000.0).abs() / 1000.0 < 1e-4,
            "legacy at plan-end horizon should be the full target, got {at_h}"
        );
        // Before the horizon it is discounted to `h` (NOT to num_months=24).
        let at_0 = out[0].npv_approx.legacy_exact as f32;
        let expected_0 = 1000.0_f32 / (1.0_f32 + r_legacy).powf(h as f32);
        assert!(
            (at_0 - expected_0).abs() / expected_0 < 1e-4,
            "m=0 legacy should discount to h={h}, got {at_0} expected {expected_0}"
        );
        // The sim-horizon discounting would have reserved strictly less (the old
        // `num_months - m` exponent): the split moves the reserve UP toward the
        // full target at the (nearer) plan-end horizon.
        let sim_horizon_pv = 1000.0_f32 / (1.0_f32 + r_legacy).powf(num_months as f32);
        assert!(
            at_0 > sim_horizon_pv,
            "plan-end reserve {at_0} must exceed the sim-horizon PV {sim_horizon_pv}"
        );
        // Past the plan-end horizon the exponent clamps at 0 (no growth).
        for (m, entry) in out.iter().enumerate().skip(h + 1) {
            let v = entry.npv_approx.legacy_exact as f32;
            assert!(
                (v - 1000.0).abs() / 1000.0 < 1e-4,
                "m={m} past plan-end should clamp at the full target, got {v}"
            );
        }
    }

    #[test]
    fn merton_allocation_present_when_gamma_finite() {
        let params: Vec<TpawByMfn> = (0..3)
            .map(|_| TpawByMfn {
                income: 0.0,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                consumption_gamma: 2.0,
            })
            .collect();
        let out = precompute_tpaw_for_run(&shared(), &run_inputs(), &params);
        for entry in &out {
            assert!(
                entry.stock_allocation_total_portfolio > 0.0,
                "got {}",
                entry.stock_allocation_total_portfolio
            );
            assert!(entry.stock_allocation_total_portfolio <= 1.0 + 1e-6);
        }
    }

    // Regression: the income/essential/flexible NPV scan must use the
    // backward-NPV recurrence `acc = acc * factor + cashflow`, not
    // `acc += factor * cashflow` (which discounts every cashflow by a single
    // period regardless of month index, and inflates per-month NPV table
    // values 30%+ on long horizons with non-trivial rates). Mirrors upstream's
    // `CURRENCY_NPV_MA = fma` semantics. Surfaced by f03 cross-check
    // bisection 2026-05-08; see upstream's `tpaw-cross-check/PHASE6_PLAN.md`.
    #[test]
    fn income_npv_uses_backward_compounding_recurrence() {
        let s = TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: 0.04,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: 1e10,
            legacy_target: 0.0,
        };
        let ri = TpawPrecomputeRunInputs {
            expected_monthly_bonds: 0.10,
            expected_monthly_stocks: 0.10,
            expected_annual_bonds: 1.10_f32.powi(12) - 1.0,
            expected_annual_stocks: 1.10_f32.powi(12) - 1.0,
        };
        let n = 12usize;
        let income = 100.0_f64;
        let params: Vec<TpawByMfn> = (0..n)
            .map(|_| TpawByMfn {
                income,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                consumption_gamma: f32::INFINITY,
            })
            .collect();
        let out = precompute_tpaw_for_run(&s, &ri, &params);

        // Analytical NPV at m=0 INCLUDING m=0's income:
        //   sum_{j=0}^{n-1} income * factor^j  with factor = 1/(1+r_bonds)
        let factor = 1.0_f64 / 1.10_f64;
        let geom_with_m0 = income * (1.0 - factor.powi(n as i32)) / (1.0 - factor);
        let expected_without_m0 = geom_with_m0 - income;

        let actual = out[0].npv_approx.income_without_current_month;
        let rel = (actual - expected_without_m0).abs() / expected_without_m0.abs();
        assert!(
            rel < 1e-6,
            "income_without_current_month at m=0 = {actual:.4}, expected ≈ {expected_without_m0:.4}, rel={rel:.3e}"
        );

        // Sanity that the buggy `acc += factor * income` would clearly fail
        // this test — gives `factor * n * income - income` ≈ $990.91 (vs
        // correct ≈ $703.61). >$200 absolute spread vs <0.001 tolerance.
        let buggy = factor * (n as f64) * income - income;
        assert!(
            (buggy - expected_without_m0).abs() > 100.0,
            "test design: buggy={buggy:.4} vs correct={expected_without_m0:.4} must differ enough to catch regression"
        );
    }

    // ---- Property tests ----

    use proptest::prelude::*;

    proptest! {
        // For non-negative cashflows the per-month NPV components are
        // non-negative.
        #[test]
        fn npv_non_negative_for_non_negative_cashflows(
            income in 0.0_f64..10_000.0,
            essential in 0.0_f64..10_000.0,
            flexible in 0.0_f64..10_000.0,
            gamma in 1.0_f32..10.0,
            n in 1usize..36,
        ) {
            let s = shared();
            let ri = run_inputs();
            let params: Vec<TpawByMfn> = (0..n)
                .map(|_| TpawByMfn {
                    income,
                    essential_expense: essential,
                    flexible_expense: flexible,
                    consumption_gamma: gamma,
                })
                .collect();
            let out = precompute_tpaw_for_run(&s, &ri, &params);
            for entry in &out {
                prop_assert!(entry.npv_approx.income_without_current_month >= 0.0);
                prop_assert!(entry.npv_approx.essential_expenses_without_current_month >= 0.0);
                prop_assert!(entry.npv_approx.flexible_expenses_without_current_month >= 0.0);
            }
        }

        // cumulative_1_plus_g_over_1_plus_r is monotonically non-increasing
        // with month index (later months cover fewer future months).
        #[test]
        fn cumulative_factor_monotonic(
            gamma in 1.0_f32..10.0,
            n in 2usize..36,
        ) {
            let s = shared();
            let ri = run_inputs();
            let params: Vec<TpawByMfn> = (0..n)
                .map(|_| TpawByMfn {
                    income: 0.0,
                    essential_expense: 0.0,
                    flexible_expense: 0.0,
                    consumption_gamma: gamma,
                })
                .collect();
            let out = precompute_tpaw_for_run(&s, &ri, &params);
            for win in out.windows(2) {
                prop_assert!(
                    win[0].cumulative_1_plus_g_over_1_plus_r + 1e-6
                        >= win[1].cumulative_1_plus_g_over_1_plus_r,
                    "cumulative not monotonic: {} -> {}",
                    win[0].cumulative_1_plus_g_over_1_plus_r,
                    win[1].cumulative_1_plus_g_over_1_plus_r
                );
            }
        }

        // legacy NPV is strictly positive when legacy_target > 0 and finite.
        #[test]
        fn legacy_npv_positive_when_target_positive(
            target in 1.0_f64..1_000_000.0,
            gamma in 1.0_f32..10.0,
            n in 1usize..36,
        ) {
            let mut s = shared();
            s.legacy_target = target;
            let ri = run_inputs();
            let params: Vec<TpawByMfn> = (0..n)
                .map(|_| TpawByMfn {
                    income: 0.0,
                    essential_expense: 0.0,
                    flexible_expense: 0.0,
                    consumption_gamma: gamma,
                })
                .collect();
            let out = precompute_tpaw_for_run(&s, &ri, &params);
            for entry in &out {
                prop_assert!(
                    entry.npv_approx.legacy_exact > 0.0,
                    "legacy_exact={} should be > 0 for target={}",
                    entry.npv_approx.legacy_exact, target
                );
            }
        }
    }
}
