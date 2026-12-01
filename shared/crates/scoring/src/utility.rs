//! CRRA utility — used by EU-FR scoring per ADR 0032.
//!
//! `U_γ(x) = x^(1-γ) / (1-γ)` for γ ≠ 1; `ln(x)` for γ = 1 (Cobb-Douglas).
//!
//! Monotone-increasing in x for γ ≥ 0; concave for γ > 0 (risk-averse);
//! linear for γ = 0 (risk-neutral); convex for γ < 0 (risk-loving, not
//! used in well-formed EU-FR settings).
//!
//! NORMALIZATION (load-bearing): this is the *unnormalized* CRRA
//! `x^(1-γ)/(1-γ)`, NOT the `(x^(1-γ) − 1)/(1-γ)` variant that continuously
//! limits to `ln(x)` as γ→1. Two consequences callers MUST respect:
//!   1. The γ=1 branch (`ln(x)`) is a *convention*, not the limit of its
//!      neighbours — `U_{0.999}(x)` is huge, not ≈`ln(x)`. Magnitudes are
//!      therefore **not comparable across γ**. Every consumer fixes γ for the
//!      whole study (`eu_fr_gamma`, `icu_gamma` are CLI inputs, never BO search
//!      axes), so this is safe: EU maximisation is invariant to a per-γ affine
//!      transform. Do NOT make γ a search dimension or compare scores from
//!      studies run at different γ by raw magnitude.
//!   2. The unnormalized form is what gives the floor its documented ratio
//!      (`U_2(0.01) = −100`). Switching to the normalized form silently breaks
//!      that (it would give −99). The characterization tests below pin this.

/// Compute CRRA utility for x > 0 and any γ. Caller is responsible for
/// flooring x > 0 (e.g., via the funding-ratio floor at 0.01).
pub fn crra_utility(x: f64, gamma: f64) -> f64 {
    debug_assert!(
        x > 0.0,
        "CRRA utility undefined for x ≤ 0; floor before calling"
    );
    if (gamma - 1.0).abs() < 1e-12 {
        x.ln()
    } else {
        x.powf(1.0 - gamma) / (1.0 - gamma)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crra_utility_at_one_is_zero_for_log() {
        // U_1(1) = ln(1) = 0
        assert!((crra_utility(1.0, 1.0) - 0.0).abs() < 1e-12);
    }

    #[test]
    fn crra_utility_log_case() {
        // γ = 1 → log utility
        let u = crra_utility(2.0, 1.0);
        assert!((u - 2.0_f64.ln()).abs() < 1e-12);
    }

    #[test]
    fn crra_utility_gamma_2() {
        // γ = 2 → U(x) = x^-1 / -1 = -1/x
        let u = crra_utility(2.0, 2.0);
        assert!((u - (-0.5)).abs() < 1e-12);
    }

    #[test]
    fn crra_utility_monotone_increasing() {
        // For γ ≥ 0, U is monotone-increasing in x.
        let u_small = crra_utility(0.5, 2.0);
        let u_large = crra_utility(2.0, 2.0);
        assert!(u_small < u_large);
    }

    #[test]
    fn crra_utility_floor_at_0_01_gamma_2() {
        // Default floor value used by EU-FR aggregation: U_2(0.01) = -100.
        // Sanity check the 100-to-1 ratio between broke-funding and
        // fully-funded outcomes (design doc §"Numerical floor").
        let u_floor = crra_utility(0.01, 2.0);
        assert!((u_floor - (-100.0)).abs() < 1e-9);
    }

    // --- power-branch closed forms (γ ≠ 1) ------------------------------------

    #[test]
    fn crra_utility_gamma_zero_is_identity() {
        // γ = 0 (risk-neutral): U(x) = x^1 / 1 = x.
        assert!((crra_utility(3.7, 0.0) - 3.7).abs() < 1e-12);
    }

    #[test]
    fn crra_utility_gamma_half_is_two_root_x() {
        // γ = 0.5: U(x) = x^0.5 / 0.5 = 2·√x.
        let u = crra_utility(4.0, 0.5);
        assert!((u - 4.0).abs() < 1e-12, "2·√4 = 4, got {u}");
    }

    #[test]
    fn crra_utility_gamma_three_closed_form() {
        // γ = 3: U(x) = x^-2 / -2. At x = 2: 0.25 / -2 = -0.125.
        let u = crra_utility(2.0, 3.0);
        assert!((u - (-0.125)).abs() < 1e-12, "got {u}");
    }

    // --- normalization is unnormalized, and that is load-bearing --------------

    #[test]
    fn crra_is_unnormalized_so_gamma_one_is_discontinuous() {
        // Characterization, NOT a limit: the γ≠1 branch is x^(1-γ)/(1-γ), which
        // BLOWS UP near γ=1 — it does NOT approach ln(x). This pins the design
        // choice (see module docs §NORMALIZATION). If someone "fixes" the
        // formula to the normalized (x^(1-γ)−1)/(1-γ) variant to make γ=1
        // continuous, this test fails and forces them to read why.
        let x = 2.0;
        let just_below_one = crra_utility(x, 1.0 - 1e-4); // x^1e-4 / 1e-4 ≈ 6932
        let at_one = crra_utility(x, 1.0); // ln(2) ≈ 0.693
        assert!(
            just_below_one > 1_000.0,
            "unnormalized neighbour should explode, got {just_below_one}"
        );
        assert!((at_one - x.ln()).abs() < 1e-12);
        // The jump across the branch boundary is enormous — the whole point.
        assert!(just_below_one - at_one > 1_000.0);
    }

    #[test]
    fn crra_floor_ratio_breaks_under_normalization() {
        // Guard the load-bearing floor semantics: U_2(0.01) = -100 holds ONLY
        // for the unnormalized form. The normalized form would give -99. We
        // assert both the live value and that it differs from the normalized
        // value by exactly 1/(1-γ) = -1, so a regression to normalized CRRA is
        // caught here rather than as a silent shift in EU-FR scores.
        let x = 0.01;
        let gamma = 2.0;
        let live = crra_utility(x, gamma); // -100
        let normalized = (x.powf(1.0 - gamma) - 1.0) / (1.0 - gamma); // -99
        assert!((live - (-100.0)).abs() < 1e-9);
        assert!((normalized - (-99.0)).abs() < 1e-9);
        assert!((live - normalized - (-1.0)).abs() < 1e-9);
    }

    // --- property: monotone-increasing in x for γ ≥ 0 -------------------------

    proptest::proptest! {
        #[test]
        fn crra_monotone_increasing_in_x_for_nonneg_gamma(
            gamma in 0.0_f64..6.0,
            x1 in 0.01_f64..1.0e6,
            bump in 1e-3_f64..1.0e6,
        ) {
            let x2 = x1 + bump; // strictly greater
            let u1 = crra_utility(x1, gamma);
            let u2 = crra_utility(x2, gamma);
            proptest::prop_assert!(
                u2 >= u1,
                "U should be non-decreasing in x: U({x2}, {gamma})={u2} < U({x1}, {gamma})={u1}"
            );
        }

        #[test]
        fn crra_is_finite_for_well_formed_inputs(
            gamma in -2.0_f64..8.0,
            x in 0.01_f64..1.0e9,
        ) {
            // For x > 0 and finite γ, the result must be finite (no NaN/Inf
            // leaking into the EU-FR aggregate). Floor at 0.01 mirrors the
            // funding-ratio floor callers apply.
            let u = crra_utility(x, gamma);
            proptest::prop_assert!(u.is_finite(), "U({x}, {gamma}) = {u} not finite");
        }
    }
}
