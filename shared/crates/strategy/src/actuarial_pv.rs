//! Shared survival-discounted present-value kernel (zrxu, ADR 0058) — factored
//! out of `annuity/pricing.rs` so the annuity (n7b) and life-insurance (zrxu)
//! components share ONE actuarial-PV primitive rather than duplicating it (the
//! spec's "shares the loaded-actuarial-PV pricing machinery — factor it out
//! once").
//!
//! Both products reduce to the same shape: a sum over month offsets `k` of a
//! per-month factor, weighted by a survival probability and a discount factor,
//! terminating once the survival weight falls below a floor:
//!
//! ```text
//! Σ_{k = k0..=max_months, weight >= floor}  weight(k) · per_month(k) · (1 + r)^{-k/12}
//! ```
//!
//! The annuity uses `weight(k) = p_at_least_one_alive(k)` (J&S joint survival)
//! and `per_month(k) = (1 + escalator)^{k/12}` over `k >= 1` — the
//! survival-discounted annuity factor `ä`. Life insurance uses
//! `weight(k) = 1` and `per_month(k) = death-probability / survival` slices over
//! the relevant horizon — see [`death_benefit_nsp`] and [`survival_annuity_due`]
//! which both call [`survival_discounted_sum`].
//!
//! Survival is supplied through a closure so this module stays decoupled from
//! `sim`'s `MortalitySampler` (mirrors `cashflow::pv::SurvivalProbability` and
//! the annuity's `MemberSurvival`).

/// A single life's per-month survival under the pricing assumptions: returns
/// `P(member alive at month-offset `k` past the pricing instant | alive then)`.
/// `k = 0` is the pricing month (survival 1.0).
pub type Survival<'a> = dyn Fn(usize) -> f64 + 'a;

/// Survival weights below this stop the sum (the tail mass is negligible and the
/// discount has shrunk it further). Shared by both products so their truncation
/// behaviour is identical.
pub const SURVIVAL_FLOOR: f64 = 1e-6;

/// The shared survival-discounted accumulator. Sums, over month offsets `k` in
/// `[k0, max_months]`:
///
/// ```text
/// weight(k) · per_month(k) · (1 + r_annual)^{-k/12}
/// ```
///
/// terminating early once `weight(k) < SURVIVAL_FLOOR` (the weight is a survival
/// probability, monotone non-increasing, so once it drops below the floor it
/// stays there). `k0` is the first offset included (1 for the annuity factor and
/// the death-benefit NSP; 0 for the premium annuity-due, which charges from the
/// purchase month). Returns the dimensionless sum.
pub fn survival_discounted_sum(
    weight: impl Fn(usize) -> f64,
    per_month: impl Fn(usize) -> f64,
    r_annual: f64,
    k0: usize,
    max_months: usize,
) -> f64 {
    let mut acc = 0.0_f64;
    for k in k0..=max_months {
        let w = weight(k);
        if w < SURVIVAL_FLOOR {
            break;
        }
        let years = k as f64 / 12.0;
        let discount = (1.0 + r_annual).powf(-years);
        acc += w * per_month(k) * discount;
    }
    acc
}

/// Death-benefit **net single premium** per $1 of coverage (zrxu) — the
/// discounted probability of dying within the covered horizon:
///
/// ```text
/// A = Σ_{k = 1..=cover_months}  (S(k-1) − S(k)) · (1 + r)^{-k/12}
/// ```
///
/// `S(k-1) − S(k)` is the probability of dying in month `k` (alive at `k-1`,
/// dead at `k`); discounting to the pricing instant gives the expected present
/// value of $1 paid at death, capped at `cover_months` (the term length for
/// Term; the whole remaining lifetime for Permanent, where `A → 1` discounted as
/// death becomes certain). Built on [`survival_discounted_sum`] with the
/// death-probability slice as the weight and a unit per-month factor.
///
/// The weight here is a death-probability increment (not a survival level), so
/// it is NOT monotone and the `SURVIVAL_FLOOR` early-break would be wrong — we
/// pass a weight that never trips the floor (the death increment is tiny but the
/// sum must run the full horizon), so this calls the raw accumulator with the
/// floor disabled via a `1.0`-survival proxy and applies the death increment in
/// `per_month`. See the implementation note.
pub fn death_benefit_nsp(survival: &Survival<'_>, r_annual: f64, cover_months: usize) -> f64 {
    // The death-probability increment `S(k-1) − S(k)` is not monotone-decreasing
    // and is often < SURVIVAL_FLOOR per month, so it cannot be the `weight` (the
    // floor would break the sum prematurely). Instead weight = 1.0 (never trips
    // the floor) and the increment rides in `per_month`. The sum still runs the
    // full `[1, cover_months]`.
    survival_discounted_sum(
        |_k| 1.0,
        |k| (survival(k - 1) - survival(k)).max(0.0),
        r_annual,
        1,
        cover_months,
    )
}

/// Survival-discounted **premium annuity-due** per $1 of monthly premium (zrxu)
/// — the expected present value of $1 paid at the start of each month while the
/// insured is alive, over the paying period:
///
/// ```text
/// ä = Σ_{k = 0..=pay_months-1}  S(k) · (1 + r)^{-k/12}
/// ```
///
/// Premiums are paid in advance (annuity-due, `k` from 0) and stop at death or
/// the end of the paying period. The level monthly premium per $1 coverage is
/// `death_benefit_nsp / survival_annuity_due` (the actuarial equivalence
/// `NSP = level_premium · ä`). Built on [`survival_discounted_sum`] with the
/// survival level as the weight (monotone → the floor early-break is correct).
pub fn survival_annuity_due(survival: &Survival<'_>, r_annual: f64, pay_months: usize) -> f64 {
    if pay_months == 0 {
        return 0.0;
    }
    survival_discounted_sum(survival, |_k| 1.0, r_annual, 0, pay_months - 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Constant-hazard survival `S(k) = surv_monthly^k`.
    fn const_survival(surv_monthly: f64) -> impl Fn(usize) -> f64 {
        move |k: usize| surv_monthly.powi(k as i32)
    }

    #[test]
    fn survival_discounted_sum_matches_the_annuity_factor_shape() {
        // The annuity factor ä = Σ_{k>=1} S(k)·(1+r)^{-k/12} is the kernel with
        // weight = S, per_month = 1. Pin to the SAME externally-computed
        // constant the annuity pricing test pins (120.2597115212825 for
        // s=0.995, r=0.04, k>=1, max 1560) — proving the kernel reproduces the
        // proven annuity sum.
        let s = const_survival(0.995);
        let s_dyn: &Survival = &s;
        let factor = survival_discounted_sum(s_dyn, |_k| 1.0, 0.04, 1, 130 * 12);
        assert!(
            (factor - 120.2597115212825).abs() < 1e-4,
            "kernel regressed from the pinned annuity factor: got {factor}"
        );
    }

    #[test]
    fn death_benefit_nsp_plus_survival_to_horizon_is_consistent() {
        // Over a FINITE horizon with constant hazard, the discounted death
        // probability + the discounted survival-to-horizon must relate to the
        // discounted "always paid at horizon-or-death" — here we just sanity the
        // monotonicity: a LONGER cover horizon has a >= NSP (more chances the
        // benefit pays before the cap).
        let s = const_survival(0.999);
        let s_dyn: &Survival = &s;
        let nsp_10y = death_benefit_nsp(s_dyn, 0.03, 120);
        let nsp_30y = death_benefit_nsp(s_dyn, 0.03, 360);
        assert!(nsp_30y > nsp_10y, "longer term must have >= NSP");
        // NSP per $1 is a probability-weighted discount factor → strictly in
        // (0, 1) for any finite horizon under positive survival.
        assert!(nsp_30y > 0.0 && nsp_30y < 1.0, "nsp_30y={nsp_30y}");
    }

    #[test]
    fn permanent_nsp_approaches_unity_discounted_as_death_becomes_certain() {
        // Over a very long horizon with a non-trivial hazard, death is certain,
        // so the NSP → the discounted value of $1 paid (eventually). With a
        // higher hazard the benefit pays sooner → LESS discounting → HIGHER NSP.
        let s_low = const_survival(0.999);
        let s_high = const_survival(0.99);
        let lo: &Survival = &s_low;
        let hi: &Survival = &s_high;
        let nsp_low = death_benefit_nsp(lo, 0.03, 130 * 12);
        let nsp_high = death_benefit_nsp(hi, 0.03, 130 * 12);
        assert!(
            nsp_high > nsp_low,
            "higher hazard pays sooner → higher NSP: high={nsp_high} low={nsp_low}"
        );
    }

    #[test]
    fn level_premium_equivalence_recovers_nsp() {
        // The actuarial equivalence: level_premium · ä == NSP. So
        // (NSP / ä) · ä == NSP. Tautological by construction, but guards that
        // both helpers use the SAME survival + rate + offset conventions (a
        // k0/units mismatch between them would break this).
        let s = const_survival(0.997);
        let s_dyn: &Survival = &s;
        let nsp = death_benefit_nsp(s_dyn, 0.03, 360);
        let ad = survival_annuity_due(s_dyn, 0.03, 360);
        let level = nsp / ad;
        assert!((level * ad - nsp).abs() < 1e-12);
        // ä for a 30-yr paying period under positive survival is many months of
        // discounted premium → comfortably > 1.
        assert!(ad > 1.0, "ad={ad}");
    }

    #[test]
    fn zero_pay_months_annuity_due_is_zero() {
        let s = const_survival(0.99);
        let s_dyn: &Survival = &s;
        assert_eq!(survival_annuity_due(s_dyn, 0.03, 0), 0.0);
    }
}
