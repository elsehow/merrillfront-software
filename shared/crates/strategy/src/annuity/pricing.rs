//! SPIA pricing (n7b, ADR 0057) — the loaded-actuarial-PV closed form.
//!
//! Solves the constant nominal monthly payout `c` from the premium under the
//! locked J&S-100 pricing formula (`docs/plans/2026-05-20-annuity-design-partial.md`):
//!
//! ```text
//! premium = (1 + λ) · Σ_{t > t*} c · escal(t) · p_at_least_one_alive(t | t*) · (1 + r̄_nom)^{-(t-t*)/12}
//! ```
//!
//! where `escal(t) = (1 + escalator)^{(t-t*)/12}` (1.0 for NominalSpia). Solving
//! for `c`:
//!
//! ```text
//! c = premium / ( (1 + λ) · Σ_{t > t*} escal(t) · p_at_least_one_alive(t | t*) · (1 + r̄_nom)^{-(t-t*)/12} )
//! ```
//!
//! The sum terminates when `p_at_least_one_alive < 1e-6` (or at the horizon
//! cap). The inputs (`r̄_nom`, λ, survival) are fixed at the purchase instant
//! ON EACH PATH — the price is a one-shot scalar solve given them. Since
//! yq8k.2 (ADR 0061 §2) the caller supplies `r̄_nom` as the path's nominal rate
//! read from the live market at `t*` (no longer the construction-fixed
//! bootstrap mean), so the price is path-dependent through that rate; λ and
//! survival remain construction-fixed.
//!
//! Survival is supplied through a closure so this module stays decoupled from
//! `sim`'s `MortalitySampler` (mirrors `cashflow::pv::SurvivalProbability`).

/// One annuitant's per-month survival under the pricing assumptions: returns
/// `P(member alive at month-offset `k` past purchase | alive at purchase)`.
/// `k = 0` is the purchase month (survival 1.0); the pricing sum uses `k >= 1`.
pub type MemberSurvival<'a> = dyn Fn(usize) -> f64 + 'a;

/// J&S-100 joint survival: `P(at least one of the members alive at offset k)`
/// under independence = `1 − Π_m (1 − S_m(k))` (the corrected design formula;
/// independence per ADR 0031). Single-member degenerates to `S_0(k)`.
///
/// `survivals[m](k)` is member `m`'s conditional survival to offset `k`.
pub fn p_at_least_one_alive(survivals: &[&MemberSurvival<'_>], k: usize) -> f64 {
    if survivals.is_empty() {
        return 0.0;
    }
    let prod_dead: f64 = survivals
        .iter()
        .map(|s| (1.0 - s(k)).clamp(0.0, 1.0))
        .product();
    (1.0 - prod_dead).clamp(0.0, 1.0)
}

/// The survival-discounted annuity factor `ä` (per $1 of constant nominal `c`):
///
/// ```text
/// ä = Σ_{k >= 1, p >= 1e-6} (1 + escalator)^{k/12} · p_at_least_one_alive(k) · (1 + r̄_nom)^{-k/12}
/// ```
///
/// summed over month offsets `k` from 1 to `max_months` inclusive, terminating
/// early once joint survival drops below `1e-6`. Returns the dimensionless
/// factor; the premium equals `(1 + λ) · c · ä`.
pub fn annuity_factor(
    survivals: &[&MemberSurvival<'_>],
    r_nom_annual: f64,
    escalator_annual: f64,
    max_months: usize,
) -> f64 {
    // Delegate to the shared survival-discounted accumulator (zrxu, ADR 0058):
    // weight = J&S joint survival `p_at_least_one_alive`, per_month = the
    // escalator `(1+esc)^{k/12}`, from k=1. The shared `SURVIVAL_FLOOR` early-
    // break preserves the previous behaviour exactly (joint survival is monotone
    // non-increasing). Factored out so annuity + life share one PV primitive.
    crate::actuarial_pv::survival_discounted_sum(
        |k| p_at_least_one_alive(survivals, k),
        |k| (1.0 + escalator_annual).powf(k as f64 / 12.0),
        r_nom_annual,
        1,
        max_months,
    )
}

/// Solve the constant nominal monthly payout `c` from the `premium`:
/// `c = premium / ((1 + λ) · ä)`. Returns `0.0` for a non-positive premium or a
/// degenerate (zero) annuity factor (no survival / empty annuitants) so a
/// zero-fraction or already-dead household prices to no payout rather than
/// dividing by zero.
pub fn solve_constant_payout(
    premium: f64,
    lambda: f64,
    survivals: &[&MemberSurvival<'_>],
    r_nom_annual: f64,
    escalator_annual: f64,
    max_months: usize,
) -> f64 {
    if premium <= 0.0 {
        return 0.0;
    }
    let factor = annuity_factor(survivals, r_nom_annual, escalator_annual, max_months);
    let loaded = (1.0 + lambda) * factor;
    if loaded <= 0.0 {
        return 0.0;
    }
    premium / loaded
}

/// Solve the `premium` required to buy a constant nominal monthly payout `c`:
/// `premium = (1 + λ) · c · ä`. The exact inverse of
/// [`solve_constant_payout`].
///
/// This is the AFFORD ENGINE's reserve (ADR 0126): the cost, at the purchase
/// instant on a path, of contracting away the household's remaining planned
/// spending. Whatever wealth exceeds it is genuinely surplus, which is what
/// makes the gift a statement rather than a hope.
///
/// It replaces a survival-weighted PV at a hardcoded 2% real. Two things that
/// buys, both of which the constant could not express:
///
/// - **the rate is the path's**, read from the market at `t*`, so the reserve
///   is correlated with the wealth being annuitized (high real yields make the
///   annuity cheap but usually coincide with depressed equity — the effects
///   partly offset, and a constant shows neither);
/// - **λ is charged.** The SPIA is actuarially unfair, which was ADR 0083's
///   second reason for retiring annuitization. Under a gift motive that load
///   is borne by the children, so it must appear as a cost rather than be
///   assumed away.
///
/// Returns `0.0` for a non-positive payout (nothing to annuitize). A degenerate
/// annuity factor — no survivors, or an empty annuitant list — yields `0.0`
/// too: with nobody to pay, the contract is free, which is the correct limit
/// and mirrors [`solve_constant_payout`]'s handling of the same case.
pub fn solve_premium(
    payout: f64,
    lambda: f64,
    survivals: &[&MemberSurvival<'_>],
    r_nom_annual: f64,
    escalator_annual: f64,
    max_months: usize,
) -> f64 {
    if payout <= 0.0 {
        return 0.0;
    }
    let factor = annuity_factor(survivals, r_nom_annual, escalator_annual, max_months);
    (1.0 + lambda) * payout * factor
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Constant-hazard survival `S(k) = surv_monthly^k` as a closure.
    fn const_survival(surv_monthly: f64) -> impl Fn(usize) -> f64 {
        move |k: usize| surv_monthly.powi(k as i32)
    }

    #[test]
    fn p_at_least_one_alive_matches_brute_force_two_member_enumeration() {
        // Independence: enumerate the 4 states {a,b}×{alive,dead} at offset k and
        // sum the probability mass of "at least one alive" — must equal the
        // closed form 1 − (1−Sa)(1−Sb). (The corrected design test.)
        let sa = const_survival(0.99);
        let sb = const_survival(0.985);
        for k in [1usize, 6, 24, 120, 360] {
            let pa = sa(k);
            let pb = sb(k);
            // Brute-force: P(≥1 alive) = P(a)·P(b) + P(a)·P(¬b) + P(¬a)·P(b).
            let brute = pa * pb + pa * (1.0 - pb) + (1.0 - pa) * pb;
            let sa_dyn: &MemberSurvival = &sa;
            let sb_dyn: &MemberSurvival = &sb;
            let closed = p_at_least_one_alive(&[sa_dyn, sb_dyn], k);
            assert!(
                (brute - closed).abs() < 1e-12,
                "k={k}: brute={brute} closed={closed}"
            );
        }
    }

    #[test]
    fn p_at_least_one_alive_single_member_is_that_members_survival() {
        let sa = const_survival(0.99);
        let sa_dyn: &MemberSurvival = &sa;
        for k in [0usize, 1, 12, 100] {
            assert!((p_at_least_one_alive(&[sa_dyn], k) - sa(k)).abs() < 1e-12);
        }
    }

    #[test]
    fn annuity_factor_pinned_to_externally_computed_constant() {
        // PIN the closed form to an INDEPENDENTLY-computed value, so a flipped
        // discount sign, a units error (annual vs monthly), or a misplaced
        // (1+λ) regresses here. For a flat single-life `s=0.995, r=0.04,
        // esc=0`, max 130yr, the survival-discounted annuity factor
        //   ä = Σ_{k>=1} s^k · (1+r)^{-k/12}
        // computed in Python (sum to the max_months cap; the 1e-6 survival
        // floor binds only at k≈2756 > 1560) is 120.2597115212825. This is a
        // NON-tautological anchor: it does not reuse `annuity_factor` to derive
        // its expectation.
        let s = const_survival(0.995);
        let s_dyn: &MemberSurvival = &s;
        let factor = annuity_factor(&[s_dyn], 0.04, 0.0, 130 * 12);
        assert!(
            (factor - 120.2597115212825).abs() < 1e-4,
            "annuity_factor regressed from the pinned constant: got {factor}, \
             expected 120.2597115212825 (sign/units/discount guard)"
        );

        // And the GRADED factor (esc=0.03) for the same survival/rate, pinned
        // independently (171.3700770638436) — guards the escalator term too.
        let factor_graded = annuity_factor(&[s_dyn], 0.04, 0.03, 130 * 12);
        assert!(
            (factor_graded - 171.3700770638436).abs() < 1e-4,
            "graded annuity_factor regressed: got {factor_graded}, expected 171.3700770638436"
        );
    }

    #[test]
    fn fair_priced_payout_times_pinned_factor_recovers_premium() {
        // With λ=0, `solve_constant_payout` must give `c` such that the EXPECTED
        // PV of the payout equals the premium. We check `c` against the PINNED
        // factor (not a re-derived one): `c = premium / factor_pinned`, so a
        // regression in `solve_constant_payout`'s (1+λ) handling or its
        // factor-reuse shows here independently of the factor pin above.
        let s = const_survival(0.995);
        let s_dyn: &MemberSurvival = &s;
        let premium = 100_000.0;
        let c = solve_constant_payout(premium, 0.0, &[s_dyn], 0.04, 0.0, 130 * 12);
        let factor_pinned = 120.2597115212825;
        assert!(
            (c - premium / factor_pinned).abs() < 1e-3,
            "fair-priced c={c} must equal premium/factor_pinned={}",
            premium / factor_pinned
        );
    }

    #[test]
    fn loading_lowers_payout() {
        // A positive load λ buys a SMALLER payout for the same premium (the
        // insurer keeps the load).
        let s = const_survival(0.995);
        let s_dyn: &MemberSurvival = &s;
        let survivals = [s_dyn];
        let premium = 100_000.0;
        let (r, esc, mm) = (0.04, 0.0, 130 * 12);
        let fair = solve_constant_payout(premium, 0.0, &survivals, r, esc, mm);
        let loaded = solve_constant_payout(premium, 0.06, &survivals, r, esc, mm);
        assert!(
            loaded < fair,
            "loaded payout {loaded} must be < fair {fair}"
        );
        // λ=0.06 → payout scaled by 1/1.06.
        assert!((loaded - fair / 1.06).abs() < 1e-6);
    }

    #[test]
    fn graded_buys_lower_initial_payout_than_nominal() {
        // For the same premium, a 3%-escalating stream starts LOWER than a flat
        // one (the escalator front-loads less). ä_graded > ä_nominal ⇒ c_graded <
        // c_nominal.
        let s = const_survival(0.995);
        let s_dyn: &MemberSurvival = &s;
        let survivals = [s_dyn];
        let (premium, r, mm) = (100_000.0, 0.04, 130 * 12);
        let nominal = solve_constant_payout(premium, 0.06, &survivals, r, 0.0, mm);
        let graded = solve_constant_payout(premium, 0.06, &survivals, r, 0.03, mm);
        assert!(
            graded < nominal,
            "graded initial payout {graded} must be < nominal {nominal}"
        );
    }

    #[test]
    fn zero_premium_and_no_survival_price_to_zero() {
        let s = const_survival(0.995);
        let s_dyn: &MemberSurvival = &s;
        assert_eq!(
            solve_constant_payout(0.0, 0.06, &[s_dyn], 0.04, 0.0, 1200),
            0.0
        );
        // Empty annuitants → factor 0 → payout 0 (no divide-by-zero).
        assert_eq!(
            solve_constant_payout(100_000.0, 0.06, &[], 0.04, 0.0, 1200),
            0.0
        );
    }

    // ---- solve_premium (the afford engine's reserve, ADR 0126) ----

    #[test]
    fn solve_premium_round_trips_solve_constant_payout() {
        let s = const_survival(0.997);
        let s_dyn: &MemberSurvival = &s;
        let (lambda, r, esc, n) = (0.06, 0.04, 0.0, 1200);
        for premium in [100_000.0, 1_000_000.0, 7_500_000.0] {
            let c = solve_constant_payout(premium, lambda, &[s_dyn], r, esc, n);
            let back = solve_premium(c, lambda, &[s_dyn], r, esc, n);
            assert!(
                (back - premium).abs() < 1e-6 * premium.max(1.0),
                "premium {premium} → payout {c} → premium {back} must round-trip"
            );
        }
    }

    #[test]
    fn a_higher_discount_rate_makes_the_reserve_cheaper() {
        // The economic content of pricing off the path's rate rather than a
        // constant: when real yields are high at the purchase instant, buying
        // the same lifetime income costs less — so more is left to give.
        let s = const_survival(0.997);
        let s_dyn: &MemberSurvival = &s;
        let low = solve_premium(100_000.0, 0.06, &[s_dyn], 0.02, 0.0, 1200);
        let high = solve_premium(100_000.0, 0.06, &[s_dyn], 0.06, 0.0, 1200);
        assert!(
            high < low,
            "a higher rate must cheapen the reserve: r=6% {high} vs r=2% {low}"
        );
    }

    #[test]
    fn the_load_is_charged_to_the_reserve() {
        // ADR 0083's second reason for the annuitization null: the SPIA is
        // actuarially unfair. Under a gift motive that load comes out of the
        // children's gift, so the reserve must carry it explicitly.
        let s = const_survival(0.997);
        let s_dyn: &MemberSurvival = &s;
        let fair = solve_premium(100_000.0, 0.0, &[s_dyn], 0.04, 0.0, 1200);
        let loaded = solve_premium(100_000.0, 0.06, &[s_dyn], 0.04, 0.0, 1200);
        assert!(
            (loaded - fair * 1.06).abs() < 1e-6 * fair,
            "the reserve must be exactly (1+λ)× the fair premium: {loaded} vs {fair}"
        );
    }

    #[test]
    fn nothing_to_annuitize_costs_nothing() {
        let s = const_survival(0.997);
        let s_dyn: &MemberSurvival = &s;
        assert_eq!(solve_premium(0.0, 0.06, &[s_dyn], 0.04, 0.0, 1200), 0.0);
        assert_eq!(solve_premium(-1.0, 0.06, &[s_dyn], 0.04, 0.0, 1200), 0.0);
        // Nobody to pay ⇒ free. The correct limit, not a guard.
        assert_eq!(solve_premium(100_000.0, 0.06, &[], 0.04, 0.0, 1200), 0.0);
    }
}
