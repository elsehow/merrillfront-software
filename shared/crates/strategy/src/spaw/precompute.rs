//! SPAW per-(run, month) precomputation: backward NPV scan with
//! fixed per-month allocation + input spending-tilt schedule.
//!
//! Verbatim port from upstream
//! `~/Projects/tpaw/src/lib/simulate/run/spaw_precompute.rs` with our
//! vocabulary mapping applied (`discretionary` → `flexible`,
//! `general` → `discretionary`). Upstream's `rayon`-based
//! `precompute_spaw_parallel` helper is omitted: MCRunner handles
//! parallelism at the path level.
//!
//! Upstream provenance + SHA pin: see [`SYNC.md`](SYNC.md).

#[derive(Clone, Copy, Debug)]
pub struct SpawNpvApprox {
    pub income_bond_rate_without_current_month: f64,
    pub income_portfolio_rate_without_current_month: f64,
    pub essential_expenses_without_current_month: f64,
    pub flexible_expenses_without_current_month: f64,
    pub legacy: f64,
}

#[derive(Clone, Copy, Debug)]
pub struct SpawPerMonthEntry {
    pub npv_approx: SpawNpvApprox,
    /// Backward sum of (1 + spending_tilt[j]) / (1 + r_portfolio[j])
    /// from month_index onward.
    pub cumulative_1_plus_g_over_1_plus_r: f32,
}

#[derive(Clone, Copy, Debug)]
pub struct SpawByMfn {
    pub income: f64,
    pub essential_expense: f64,
    pub flexible_expense: f64,
    pub stock_allocation_savings_portfolio: f32,
    pub spending_tilt: f32,
}

#[derive(Clone, Copy, Debug)]
pub struct SpawPrecomputeRunInputs {
    pub expected_monthly_stocks: f32,
    pub expected_monthly_bonds: f32,
}

#[derive(Clone, Copy, Debug)]
pub struct SpawPrecomputeShared {
    pub legacy_target: f64,
}

pub fn precompute_spaw_for_run(
    shared: &SpawPrecomputeShared,
    run_inputs: &SpawPrecomputeRunInputs,
    params_by_mfn: &[SpawByMfn],
) -> Vec<SpawPerMonthEntry> {
    let num_months = params_by_mfn.len();
    let monthly_equity_premium =
        run_inputs.expected_monthly_stocks - run_inputs.expected_monthly_bonds;
    let one_over_1p_bonds = 1.0_f32 / (1.0_f32 + run_inputs.expected_monthly_bonds);

    let mut npv_income_bond_with: f64 = 0.0;
    let mut npv_income_portfolio_with: f64 = 0.0;
    let mut npv_essential_with: f64 = 0.0;
    let mut npv_flexible_with: f64 = 0.0;
    let mut npv_legacy: f64 = shared.legacy_target;
    let mut cumulative_g_over_r: f32 = 0.0;

    let mut out: Vec<SpawPerMonthEntry> = Vec::with_capacity(num_months);

    for m in (0..num_months).rev() {
        let p = params_by_mfn[m];

        let one_plus_r_portfolio = 1.0_f32
            + monthly_equity_premium * p.stock_allocation_savings_portfolio
            + run_inputs.expected_monthly_bonds;
        let one_over_one_plus_r_portfolio = 1.0_f32 / one_plus_r_portfolio;

        // Backward NPV recurrence: acc = acc * factor + cashflow
        // (mirrors CUDA's `CURRENCY_NPV_MA = fma`).
        npv_income_bond_with = npv_income_bond_with * (one_over_1p_bonds as f64) + p.income;
        npv_income_portfolio_with =
            npv_income_portfolio_with * (one_over_one_plus_r_portfolio as f64) + p.income;
        npv_essential_with =
            npv_essential_with * (one_over_one_plus_r_portfolio as f64) + p.essential_expense;
        npv_flexible_with =
            npv_flexible_with * (one_over_one_plus_r_portfolio as f64) + p.flexible_expense;

        // Legacy is multiplied by 1/(1+r) each backward step (geometric
        // discount of the original target down to the current month).
        npv_legacy *= one_over_one_plus_r_portfolio as f64;

        let one_plus_g_over_1_plus_r = (1.0_f32 + p.spending_tilt) / one_plus_r_portfolio;
        cumulative_g_over_r = cumulative_g_over_r * one_plus_g_over_1_plus_r + 1.0_f32;

        out.push(SpawPerMonthEntry {
            npv_approx: SpawNpvApprox {
                income_bond_rate_without_current_month: npv_income_bond_with - p.income,
                income_portfolio_rate_without_current_month: npv_income_portfolio_with - p.income,
                essential_expenses_without_current_month: npv_essential_with - p.essential_expense,
                flexible_expenses_without_current_month: npv_flexible_with - p.flexible_expense,
                legacy: npv_legacy,
            },
            cumulative_1_plus_g_over_1_plus_r: cumulative_g_over_r,
        });
    }

    out.reverse();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ri() -> SpawPrecomputeRunInputs {
        SpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
        }
    }

    fn shared() -> SpawPrecomputeShared {
        SpawPrecomputeShared { legacy_target: 0.0 }
    }

    fn flat_params(num_months: usize) -> Vec<SpawByMfn> {
        (0..num_months)
            .map(|_| SpawByMfn {
                income: 0.0,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                stock_allocation_savings_portfolio: 0.5,
                spending_tilt: 0.0,
            })
            .collect()
    }

    #[test]
    fn npv_zero_when_amounts_zero() {
        let out = precompute_spaw_for_run(&shared(), &ri(), &flat_params(12));
        assert_eq!(out.len(), 12);
        for e in &out {
            assert_eq!(e.npv_approx.income_bond_rate_without_current_month, 0.0);
            assert_eq!(
                e.npv_approx.income_portfolio_rate_without_current_month,
                0.0
            );
            assert_eq!(e.npv_approx.essential_expenses_without_current_month, 0.0);
            assert_eq!(e.npv_approx.flexible_expenses_without_current_month, 0.0);
            assert_eq!(e.npv_approx.legacy, 0.0);
        }
    }

    #[test]
    fn legacy_geometric_discount() {
        let mut s = shared();
        s.legacy_target = 1000.0;
        let r = ri();
        let params = flat_params(12);
        let out = precompute_spaw_for_run(&s, &r, &params);
        let monthly_equity_premium = r.expected_monthly_stocks - r.expected_monthly_bonds;
        let r_portfolio = monthly_equity_premium * 0.5 + r.expected_monthly_bonds;
        for (m, e) in out.iter().enumerate() {
            let expected = 1000.0_f32 / (1.0_f32 + r_portfolio).powf((12 - m) as f32);
            let rel = ((e.npv_approx.legacy as f32) - expected).abs() / expected.abs().max(1e-6);
            assert!(
                rel < 1e-4,
                "m={m} expected={expected} got={}",
                e.npv_approx.legacy
            );
        }
    }

    #[test]
    fn cumulative_decreases_with_later_months() {
        let out = precompute_spaw_for_run(&shared(), &ri(), &flat_params(24));
        assert!(
            out[0].cumulative_1_plus_g_over_1_plus_r > out[12].cumulative_1_plus_g_over_1_plus_r
        );
        assert!(
            out[12].cumulative_1_plus_g_over_1_plus_r > out[23].cumulative_1_plus_g_over_1_plus_r
        );
        assert!((out[23].cumulative_1_plus_g_over_1_plus_r - 1.0).abs() < 1e-5);
    }

    /// Regression: SPAW per-month NPV scan must compound the discount
    /// `acc = acc * factor + cashflow`, not `acc += factor * cashflow`.
    /// Same bug as TPAW; fixed alongside the TPAW fix on 2026-05-08.
    #[test]
    fn income_bond_npv_uses_backward_compounding_recurrence() {
        let s = SpawPrecomputeShared { legacy_target: 0.0 };
        let r = SpawPrecomputeRunInputs {
            expected_monthly_bonds: 0.10,
            expected_monthly_stocks: 0.10,
        };
        let n = 12usize;
        let income = 100.0_f64;
        let params: Vec<SpawByMfn> = (0..n)
            .map(|_| SpawByMfn {
                income,
                essential_expense: 0.0,
                flexible_expense: 0.0,
                stock_allocation_savings_portfolio: 0.0,
                spending_tilt: 0.0,
            })
            .collect();
        let out = precompute_spaw_for_run(&s, &r, &params);

        let factor = 1.0_f64 / 1.10_f64;
        let geom_with_m0 = income * (1.0 - factor.powi(n as i32)) / (1.0 - factor);
        let expected_without_m0 = geom_with_m0 - income;

        let actual = out[0].npv_approx.income_bond_rate_without_current_month;
        let rel = (actual - expected_without_m0).abs() / expected_without_m0.abs();
        assert!(
            rel < 1e-6,
            "income_bond_rate_without_current_month at m=0 = {actual:.4}, expected {expected_without_m0:.4}, rel={rel:.3e}"
        );
    }
}
