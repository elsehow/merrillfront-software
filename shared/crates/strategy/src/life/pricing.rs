//! Life-insurance pricing (zrxu, ADR 0058) — the calibrated level-premium solve.
//!
//! The model DERIVES the premium from the insured's mortality survival curve ×
//! a calibration factor (the same machinery family as the annuity, ADR 0057):
//!
//! ```text
//! monthly_premium = coverage · (A / ä) · factor
//! ```
//!
//! where (single-life, the insured only):
//! - `A` = the death-benefit net single premium per $1 — the discounted
//!   probability of dying within the covered horizon
//!   (`actuarial_pv::death_benefit_nsp`);
//! - `ä` = the survival-discounted premium annuity-due per $1/month — the
//!   expected present value of the premium stream while alive over the paying
//!   period (`actuarial_pv::survival_annuity_due`);
//! - `factor` = the product-specific calibration factor
//!   (`Calibration::{term,permanent}_life_factor`).
//!
//! `A / ä` is the NET level monthly premium per $1 coverage (the actuarial
//! equivalence `A = level · ä`). Term prices `A` and `ä` over `[0, term_months]`;
//! Permanent over the whole remaining lifetime (death certain → `A → 1`
//! discounted → permanent costs far more than term, from the survival curve).
//!
//! **Why a bare `factor`, not `(1 + loading)` (the population→select-insured
//! adjustment).** The NET premium is computed off the StatCan **population**
//! life table (×0.75 household-select). Population mortality OVER-states the
//! mortality of a medically-**underwritten insured** (insurers cherry-pick
//! healthy applicants), so the population NET premium is HIGHER than the real
//! quoted premium — e.g. for a healthy 36-yo male's $1M 20-yr term the
//! population NET is ~$137/mo vs the npq0 quote ~$57/mo (≈2.4×). A `(1+loading)`
//! form (loading ≥ 0) could therefore NEVER reach the quote; the term factor is
//! `< 1` (it DISCOUNTS the population premium down to the underwritten-insured
//! level), so `factor` is a bare multiplier that subsumes BOTH the
//! population→select-insured mortality adjustment AND the insurer's load. This
//! is the DUAL of the annuity's one-table direction: for the annuity, pricing
//! off population mortality is conservative (it understates annuitant longevity,
//! so the SPIA is cheap-to-fair); for life insurance the SAME population table
//! OVER-prices (it overstates insured death rates). See `Calibration` +
//! ADR 0058 for the npq0-calibrated factors.
//!
//! Survival is supplied through a closure so this module stays decoupled from
//! `sim`'s `MortalitySampler` (mirrors the annuity's `MemberSurvival`).

use crate::actuarial_pv::{Survival, death_benefit_nsp, survival_annuity_due};

/// Solve the constant monthly level premium for `coverage` dollars of a policy
/// covering `cover_months` (the term length for Term, the remaining-horizon cap
/// for Permanent), priced off the insured's single-life `survival` at the
/// nominal discount `r_nom_annual` with the product calibration `factor`:
///
/// ```text
/// premium = coverage · (death_benefit_nsp / survival_annuity_due) · factor
/// ```
///
/// `factor` is a **bare multiplier** (NOT `1 + loading`): it may be `< 1`,
/// because pricing off population mortality over-states underwritten-insured
/// mortality and the factor calibrates the net premium down to the real quote
/// (see the module docs). Returns `0.0` for non-positive coverage or a
/// degenerate (zero) annuity-due (no survival), so a zero-coverage or
/// already-dead insured prices to no premium rather than dividing by zero.
pub fn solve_level_premium(
    coverage: f64,
    factor: f64,
    survival: &Survival<'_>,
    r_nom_annual: f64,
    cover_months: usize,
) -> f64 {
    if coverage <= 0.0 || cover_months == 0 {
        return 0.0;
    }
    let nsp = death_benefit_nsp(survival, r_nom_annual, cover_months);
    let annuity_due = survival_annuity_due(survival, r_nom_annual, cover_months);
    if annuity_due <= 0.0 {
        return 0.0;
    }
    let net_level = nsp / annuity_due;
    coverage * net_level * factor
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Constant-hazard survival `S(k) = surv_monthly^k`.
    fn const_survival(surv_monthly: f64) -> impl Fn(usize) -> f64 {
        move |k: usize| surv_monthly.powi(k as i32)
    }

    #[test]
    fn zero_coverage_and_no_survival_price_to_zero() {
        let s = const_survival(0.999);
        let s_dyn: &Survival = &s;
        assert_eq!(solve_level_premium(0.0, 4.0, s_dyn, 0.0237, 240), 0.0);
        assert_eq!(solve_level_premium(1_000_000.0, 4.0, s_dyn, 0.0237, 0), 0.0);
    }

    #[test]
    fn factor_scales_premium_linearly() {
        // The calibration `factor` is a BARE multiplier on the net premium:
        // doubling it doubles the charged premium; a factor < 1 DISCOUNTS the
        // (population-based, over-stated) net toward the underwritten-insured
        // quote — the load-bearing structural change in this fix.
        let s = const_survival(0.999);
        let s_dyn: &Survival = &s;
        let net = solve_level_premium(1_000_000.0, 1.0, s_dyn, 0.0237, 240);
        let half = solve_level_premium(1_000_000.0, 0.5, s_dyn, 0.0237, 240);
        let double = solve_level_premium(1_000_000.0, 2.0, s_dyn, 0.0237, 240);
        assert!(
            (half - net * 0.5).abs() < 1e-6,
            "factor 0.5 halves: half={half} net={net}"
        );
        assert!(
            (double - net * 2.0).abs() < 1e-6,
            "factor 2.0 doubles: double={double}"
        );
        // A sub-1 factor (the calibrated TERM case) charges LESS than the net.
        assert!(half < net, "factor < 1 discounts below the population net");
    }

    /// An AGE-INCREASING hazard: monthly survival declines as `k` grows (a crude
    /// Gompertz-like ramp), so death is rare early and near-certain late — the
    /// shape that makes permanent dwarf term. A CONSTANT hazard would NOT show
    /// the ratio (memorylessness → equal net level premium at every horizon), so
    /// this guard requires the increasing shape.
    fn increasing_hazard_survival() -> impl Fn(usize) -> f64 {
        move |k: usize| {
            // Monthly survival starts ~0.99995 and falls; cumulative product.
            let mut s = 1.0_f64;
            for j in 0..k {
                let years = j as f64 / 12.0;
                // Hazard rises with age: q_month ≈ 0.00002 · 1.09^years.
                let q = 0.00002 * 1.09_f64.powf(years);
                s *= 1.0 - q.min(1.0);
            }
            s
        }
    }

    #[test]
    fn permanent_costs_far_more_than_term_for_same_coverage() {
        // The cost ratio falls out of the survival curve: under an age-INCREASING
        // hazard, death is rare over a 20-yr term but certain over the whole life
        // (A→1 discounted), so permanent's NET level premium is far larger for the
        // same coverage. (On the REAL table the calibrated factors differ — term
        // ~0.42, permanent ~1.39 — precisely because population mortality
        // over-prices term more than permanent; the live-table magnitude pin in
        // `life_cash_mechanics` confirms the charged premiums.) Priced here at
        // factor 1.0 (the bare NET premium) to compare the curve effect alone.
        let s = increasing_hazard_survival();
        let s_dyn: &Survival = &s;
        let term20 = solve_level_premium(1_000_000.0, 1.0, s_dyn, 0.0237, 240);
        let permanent = solve_level_premium(1_000_000.0, 1.0, s_dyn, 0.0237, 130 * 12);
        assert!(
            permanent > term20 * 5.0,
            "permanent {permanent} should dwarf term {term20} under an increasing hazard"
        );
    }
}
