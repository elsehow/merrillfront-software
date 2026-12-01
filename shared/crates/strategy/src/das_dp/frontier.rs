// crates/strategy/src/das_dp/frontier.rs

use market::calibration::Calibration;

/// Returns `m` (μ_annual, σ_annual) pairs evenly spaced along the
/// Capital Market Line from pure bonds (index 0) to pure equity (index m-1).
pub fn build_frontier(cal: &Calibration, m: usize) -> Vec<(f64, f64)> {
    assert!(m >= 2, "need at least 2 portfolios");
    let mu_bond = cal.expected_annual_bonds as f64;
    let mu_eq = cal.expected_annual_stocks as f64;
    let sigma_eq = (cal.annual_empirical_log_variance_stocks as f64).sqrt();

    (0..m)
        .map(|k| {
            let alpha = k as f64 / (m - 1) as f64;
            let mu = (1.0 - alpha) * mu_bond + alpha * mu_eq;
            let sigma = alpha * sigma_eq;
            (mu, sigma)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use market::calibration::Calibration;

    #[test]
    fn frontier_endpoints_match_calibration() {
        let cal = Calibration::active();
        let f = build_frontier(cal, 15);
        assert!((f[0].0 - cal.expected_annual_bonds as f64).abs() < 1e-9);
        assert!(f[0].1.abs() < 1e-9);
        let sigma_eq = (cal.annual_empirical_log_variance_stocks as f64).sqrt();
        assert!((f[14].0 - cal.expected_annual_stocks as f64).abs() < 1e-9);
        assert!((f[14].1 - sigma_eq).abs() < 1e-9);
    }

    #[test]
    fn frontier_has_m_points_and_is_monotone_in_mu() {
        let f = build_frontier(Calibration::active(), 15);
        assert_eq!(f.len(), 15);
        for w in f.windows(2) {
            assert!(w[1].0 >= w[0].0);
            assert!(w[1].1 >= w[0].1);
        }
    }
}
