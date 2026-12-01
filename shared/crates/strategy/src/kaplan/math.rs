//! Pure math core of the Kaplan net-worth-amortization rule (ADR 0122) —
//! the vanilla subset of the Idzorek–Kaplan lifecycle model (*Lifetime
//! Financial Advice*, CFA Institute 2024; companion workbook v8), restated
//! on merrillfront's monthly grid and two-asset deck.
//!
//! Everything here is deterministic scalar/vector math with survival
//! supplied as an input vector — no `StrategyView`, no mortality sampler,
//! no calibration reads. The reference implementation and the fixture
//! generator live in `~/Projects/kaplan-lifecycle/vanilla_monthly.py`
//! (`kaplan_cross_check.rs` pins this module to its output; the annual
//! workbook-faithful port validates that repo against the workbook).
//!
//! Vanilla exclusions per ADR 0122 §6: no annuitization (the workbook's
//! `AnnFactor ≡ 1`), no bequest (`L_cash = 0`), no employer match
//! (`H_cash = 0`). The workbook's 9-asset mix collapses to the two-asset
//! deck: human capital = `beta_hc·stocks + (1−beta_hc)·riskless`, so
//! `cov(HC, stocks) = beta_hc·σ_s²` (same for the liability with
//! `beta_liab`).

/// Scalar calibration derivations shared by every month of a run.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DerivedParams {
    /// Log-SD of the pricing kernel, bisected from (rf, σ_stocks).
    pub sigma_sdf: f64,
    /// Covariance-adjusted annual discount rate for human capital.
    pub k_y: f64,
    /// Covariance-adjusted annual discount rate for the essential floor.
    pub k_c: f64,
    /// Certainty-equivalent annual return of the θ-portfolio.
    pub h: f64,
    /// Discretionary-consumption growth tilt `((1+h)/(1+ρ))^η − 1`.
    pub g: f64,
}

/// Workbook `SDStocksFn`: the arithmetic stock SD implied by the
/// single-factor SDF world `(1+rf)·ω·√(ω−1)`, `ω = exp(σ_SDF²)`.
pub fn sd_stocks_fn(rf: f64, sigma_sdf: f64) -> f64 {
    let omega = (sigma_sdf * sigma_sdf).exp();
    (1.0 + rf) * omega * (omega - 1.0).sqrt()
}

/// Workbook `SigmaSDFFn`: bisect σ_SDF so the SDF-implied stock SD matches
/// the deck's. Same bracket `[0, 2·sd]` and tolerance as the VBA.
pub fn sigma_sdf_fn(rf: f64, sd_stocks: f64) -> f64 {
    let tol = 1e-8;
    let (mut lo, mut hi) = (0.0_f64, 2.0 * sd_stocks);
    while 0.5 * (hi - lo).abs() >= tol {
        let mid = 0.5 * (lo + hi);
        if (sd_stocks_fn(rf, lo) - sd_stocks) * (sd_stocks_fn(rf, mid) - sd_stocks) < 0.0 {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Workbook `ERCovS`: the covariance-adjusted expected return (= discount
/// rate) of a cashflow whose innovations have covariance `cov_s` with the
/// stock portfolio.
pub fn er_cov_s(cov_s: f64, rf: f64, sigma_sdf: f64) -> f64 {
    let kk = cov_s / ((1.0 + rf).powi(2) * (sigma_sdf * sigma_sdf).exp());
    let omega = (1.0 + (1.0 + 4.0 * kk).sqrt()) / 2.0;
    (1.0 + rf) * omega - 1.0
}

/// Workbook `CertEquivFn`: certainty-equivalent annual return of the
/// constant-θ portfolio under the SDF.
pub fn cert_equiv_fn(theta: f64, rf: f64, sigma_sdf: f64) -> f64 {
    if theta == 1.0 {
        return (1.0 + rf) * (0.5 * sigma_sdf * sigma_sdf).exp() - 1.0;
    }
    let price =
        (1.0 + rf).powf(theta - 1.0) * (0.5 * theta * (theta - 1.0) * sigma_sdf * sigma_sdf).exp();
    price.powf(1.0 / (theta - 1.0)) - 1.0
}

/// Derive the per-run scalars from the calibration + preference dials.
pub fn derive_params(
    rf: f64,
    sigma_stocks: f64,
    theta: f64,
    rho: f64,
    eta: f64,
    beta_hc: f64,
    beta_liab: f64,
) -> DerivedParams {
    let sigma_sdf = sigma_sdf_fn(rf, sigma_stocks);
    let k_y = er_cov_s(beta_hc * sigma_stocks * sigma_stocks, rf, sigma_sdf);
    let k_c = er_cov_s(beta_liab * sigma_stocks * sigma_stocks, rf, sigma_sdf);
    let h = cert_equiv_fn(theta, rf, sigma_sdf);
    let g = ((1.0 + h) / (1.0 + rho)).powf(eta) - 1.0;
    DerivedParams {
        sigma_sdf,
        k_y,
        k_c,
        h,
        g,
    }
}

/// The deck's LOG stock variance (`annual_empirical_log_variance_stocks`)
/// converted to the ARITHMETIC SD the workbook machinery consumes:
/// `σ_log² = ln(1 + (sd/(1+er))²)  ⇒  sd = (1+er)·√(exp(σ_log²) − 1)`
/// (the inverse of the workbook's `LogStdDev`). `er` is the deck's expected
/// arithmetic stock return — used ONLY for this unit conversion; the SDF
/// then implies its own equity premium (inherent to the model's max-Sharpe
/// single-factor form, noted in ADR 0122 §4).
pub fn arithmetic_sd_from_log_variance(er: f64, log_variance: f64) -> f64 {
    (1.0 + er) * (log_variance.exp() - 1.0).sqrt()
}

/// Survival-weighted PDV at month `t` of the monthly cashflows `vec`, annual
/// discount rate `k`. `surv[v]` is the unconditional household survival
/// weight from month 0; `surv[v]/surv[t]` is the conditional weight (the
/// household-alive event is monotone, so the ratio IS the conditional
/// probability). Returns 0 once the household weight has died out.
pub fn pdv_monthly(vec: &[f64], t: usize, k: f64, surv: &[f64]) -> f64 {
    if surv[t] <= 0.0 {
        return 0.0;
    }
    let mut acc = 0.0;
    for v in t..vec.len() {
        let cond = surv[v] / surv[t];
        acc += vec[v] * cond * (1.0 + k).powf((t as f64 - v as f64) / 12.0);
    }
    acc
}

/// Workbook `ConsumpDiv` on the monthly grid: the amortization divisor
///
/// ```text
/// Δ(t) = (1/12) · Σ_{v=t}^{M-1} S(t,v)^η · fac^((v−t)/12),  fac = (1+g)/(1+h)
/// ```
///
/// The 1/12 keeps `CD = W/Δ` an ANNUAL consumption rate (the per-turn flex
/// budget is `CD/12`). Survival enters at power η exactly as in the
/// workbook (with α = 0 the annuity factor `q̂ ≡ 1`, so its `(1−η)` power
/// drops out).
pub fn consump_div_monthly(t: usize, eta: f64, g: f64, h: f64, surv: &[f64]) -> f64 {
    if surv[t] <= 0.0 {
        return 0.0;
    }
    let fac = (1.0 + g) / (1.0 + h);
    let mut acc = 0.0;
    for v in t..surv.len() {
        let cond = surv[v] / surv[t];
        acc += cond.powf(eta) * fac.powf((v as f64 - t as f64) / 12.0);
    }
    acc / 12.0
}

/// The balance-sheet allocation action (ADR 0122 §2): equity target
/// `θ·W − beta_hc·H + beta_liab·L` expressed as a fraction of financial
/// wealth, clipped into [0, 1]. On the two-asset deck the workbook's
/// `ReallocNeg` (clip negatives, rescale positives) reduces to this clamp.
pub fn stock_fraction(
    theta: f64,
    f: f64,
    h_cap: f64,
    l_ess: f64,
    beta_hc: f64,
    beta_liab: f64,
) -> f64 {
    if f <= 0.0 {
        return 0.0;
    }
    let w = f + h_cap - l_ess;
    let eq_target = theta * w - beta_hc * h_cap + beta_liab * l_ess;
    (eq_target / f).clamp(0.0, 1.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sigma_sdf_bisection_inverts_sd_stocks() {
        // The bisection must invert sd_stocks_fn to its own tolerance.
        for (rf, sd) in [(0.02, 0.17), (0.025, 0.16), (0.0234, 0.20)] {
            let sigma = sigma_sdf_fn(rf, sd);
            assert!(
                (sd_stocks_fn(rf, sigma) - sd).abs() < 1e-6,
                "rf={rf} sd={sd}: round-trip {}",
                sd_stocks_fn(rf, sigma)
            );
        }
    }

    #[test]
    fn er_cov_s_zero_covariance_is_risk_free() {
        // A cashflow uncorrelated with the kernel discounts at rf.
        let sigma = sigma_sdf_fn(0.02, 0.17);
        assert!((er_cov_s(0.0, 0.02, sigma) - 0.02).abs() < 1e-12);
    }

    #[test]
    fn cert_equiv_theta_zero_is_risk_free() {
        // An all-riskless portfolio's certainty equivalent is rf itself.
        let sigma = sigma_sdf_fn(0.02, 0.17);
        assert!((cert_equiv_fn(0.0, 0.02, sigma) - 0.02).abs() < 1e-12);
    }

    #[test]
    fn cert_equiv_increases_in_theta() {
        // More kernel exposure earns more certainty-equivalent return.
        let sigma = sigma_sdf_fn(0.02, 0.17);
        let ce: Vec<f64> = [0.0, 0.25, 0.55, 0.75, 1.0]
            .iter()
            .map(|&th| cert_equiv_fn(th, 0.02, sigma))
            .collect();
        assert!(ce.windows(2).all(|w| w[1] > w[0]), "{ce:?}");
    }

    #[test]
    fn log_variance_conversion_round_trips() {
        // sd -> log-variance (workbook LogStdDev) -> sd must round-trip.
        let (er, sd) = (0.05_f64, 0.17_f64);
        let log_var = (1.0 + (sd / (1.0 + er)).powi(2)).ln();
        assert!((arithmetic_sd_from_log_variance(er, log_var) - sd).abs() < 1e-12);
    }

    #[test]
    fn pdv_monthly_flat_stream_no_mortality_matches_annuity_sum() {
        // With survival ≡ 1 the PDV is a plain discounted sum.
        let vec = vec![100.0; 24];
        let surv = vec![1.0; 24];
        let k = 0.03_f64;
        let expected: f64 = (0..24)
            .map(|v| 100.0 * (1.0 + k).powf(-(v as f64) / 12.0))
            .sum();
        assert!((pdv_monthly(&vec, 0, k, &surv) - expected).abs() < 1e-9);
    }

    #[test]
    fn consump_div_last_month_is_one_twelfth() {
        // At the final month only the v = t term survives: Δ = 1/12, so the
        // annual rate CD = W/Δ spends the remaining net worth this month.
        let surv = vec![1.0, 0.9, 0.8];
        let d = consump_div_monthly(2, 0.4, 0.01, 0.03, &surv);
        assert!((d - 1.0 / 12.0).abs() < 1e-12);
    }

    #[test]
    fn stock_fraction_collapsed_hc_reduces_equity() {
        // The retire-2028 signature: same θ and wealth, less human capital ⇒
        // lower equity fraction (W shrinks and the HC offset shrinks slower
        // at θ < 1... at θ=1 the HC offset dominates).
        let f = 8_000_000.0;
        let with_hc = stock_fraction(1.0, f, 3_000_000.0, 1_500_000.0, 0.2, 0.0);
        let no_hc = stock_fraction(1.0, f, 500_000.0, 1_500_000.0, 0.2, 0.0);
        assert!(no_hc < with_hc, "no_hc={no_hc} with_hc={with_hc}");
    }

    #[test]
    fn stock_fraction_clamps() {
        assert_eq!(stock_fraction(1.0, 1.0, 100.0, 0.0, 0.0, 0.0), 1.0);
        assert_eq!(stock_fraction(0.0, 1.0, 100.0, 200.0, 0.9, 0.0), 0.0);
        assert_eq!(stock_fraction(0.5, 0.0, 100.0, 0.0, 0.2, 0.0), 0.0);
    }
}
