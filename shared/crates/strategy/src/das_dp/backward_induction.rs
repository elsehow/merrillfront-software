// crates/strategy/src/das_dp/backward_induction.rs

use super::math::normal_cdf;

/// LPM-0 terminal value function (Das 2020 §3.3).
/// Accumulates weights for each tier threshold G_k crossed.
pub(super) fn terminal_value(wealth: f64, g: &[f64; 3], w: &[f64; 3]) -> f64 {
    (0..3).filter(|&l| wealth >= g[l]).map(|l| w[l]).sum()
}

/// Expected next-period value for a given pre-return wealth and (μ_annual, σ_annual) pair.
/// Single-pass CDF accumulation over the fixed linear grid.
/// log_grid[j] = ln(W_j) for j ≥ 1; log_grid[0] = f64::NEG_INFINITY (W_0 = 0).
pub(super) fn transition_ev(
    w_net: f64,
    mu: f64,
    sigma: f64,
    dt: f64,
    log_grid: &[f64],
    v: &[f64],
) -> f64 {
    debug_assert_eq!(log_grid.len(), v.len());
    let drift = (mu - 0.5 * sigma * sigma) * dt;
    let vol = sigma * dt.sqrt();
    let ln_w_net = w_net.ln();

    let mut ev = 0.0_f64;
    let mut cdf_prev = 0.0_f64; // Φ(−∞) = 0

    for j in 0..v.len() {
        let cdf_next = if j + 1 < log_grid.len() {
            normal_cdf((log_grid[j + 1] - ln_w_net - drift) / vol)
        } else {
            1.0
        };
        ev += (cdf_next - cdf_prev) * v[j];
        cdf_prev = cdf_next;
    }
    ev
}

/// Bellman backward induction over a fixed linear wealth grid.
///
/// Returns flat policy table `policy[t * i_max + i] = stock_fraction`.
///
/// - `frontier`: m (μ_annual, σ_annual) pairs; index k → stock_fraction = k/(m-1)
/// - `cashflows`: T (withdrawal_t, income_t) pairs; withdrawal = essential + flex target
/// - `w_max`: upper grid bound
/// - `i_max`: grid points (25 = Das 2020 base case)
/// - `g`, `w`: bequest-tier thresholds and weights for terminal value
pub fn backward_induction(
    frontier: &[(f64, f64)],
    cashflows: &[(f64, f64)],
    w_max: f64,
    i_max: usize,
    g: &[f64; 3],
    w: &[f64; 3],
) -> Vec<f32> {
    assert!(i_max >= 2);
    assert!(!frontier.is_empty());
    let dt = 1.0 / 12.0;

    let grid: Vec<f64> = (0..i_max)
        .map(|i| i as f64 * w_max / (i_max - 1) as f64)
        .collect();

    let log_grid: Vec<f64> = grid
        .iter()
        .map(|&wj| if wj > 0.0 { wj.ln() } else { f64::NEG_INFINITY })
        .collect();

    let mut v: Vec<f64> = grid
        .iter()
        .map(|&wealth| terminal_value(wealth, g, w))
        .collect();

    let t_max = cashflows.len();
    let mut policy = vec![0.0_f32; t_max * i_max];

    for t in (0..t_max).rev() {
        let (withdrawal_t, income_t) = cashflows[t];
        let mut v_new = vec![0.0_f64; i_max];

        for i in 0..i_max {
            let w_net = grid[i] - withdrawal_t + income_t;
            if w_net <= 0.0 {
                policy[t * i_max + i] = 0.0; // min risk at bankruptcy
                continue;
            }

            let mut best_ev = f64::NEG_INFINITY;
            let mut best_sf = 0.0_f32;

            for (k, &(mu, sigma)) in frontier.iter().enumerate() {
                let ev = transition_ev(w_net, mu, sigma, dt, &log_grid, &v);
                if ev > best_ev {
                    best_ev = ev;
                    best_sf = (k as f64 / (frontier.len() - 1) as f64) as f32;
                }
            }

            v_new[i] = best_ev;
            policy[t * i_max + i] = best_sf;
        }
        v = v_new;
    }
    policy
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn terminal_value_below_all_thresholds_is_zero() {
        let g = [100.0, 200.0, 300.0];
        let w = [0.4, 0.3, 0.3];
        assert_eq!(terminal_value(50.0, &g, &w), 0.0);
    }

    #[test]
    fn terminal_value_above_all_thresholds_is_sum_of_weights() {
        let g = [100.0, 200.0, 300.0];
        let w = [0.4, 0.3, 0.3];
        assert!((terminal_value(400.0, &g, &w) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn terminal_value_between_first_and_second_threshold() {
        let g = [100.0, 200.0, 300.0];
        let w = [0.4, 0.3, 0.3];
        assert!((terminal_value(150.0, &g, &w) - 0.4).abs() < 1e-12);
    }

    #[test]
    fn backward_induction_policy_values_in_unit_interval() {
        let frontier = vec![(0.03_f64, 0.01_f64), (0.08, 0.12), (0.12, 0.20)];
        let cashflows = vec![(1_000.0_f64, 0.0_f64); 12]; // 12 months, $1K/mo withdrawal
        let w_max = 500_000.0_f64;
        let g = [100_000.0, 200_000.0, 400_000.0];
        let wts = [0.5, 0.3, 0.2];
        let policy = backward_induction(&frontier, &cashflows, w_max, 10, &g, &wts);
        assert_eq!(policy.len(), 12 * 10);
        for &sf in &policy {
            assert!(
                (0.0..=1.0).contains(&sf),
                "stock_fraction {sf} out of [0,1]"
            );
        }
    }

    #[test]
    fn transition_ev_total_probability_sums_to_one_for_unit_v() {
        // If V = 1 everywhere, EV should equal 1 regardless of (μ, σ).
        let i_max = 10;
        let w_max = 1_000_000.0_f64;
        let grid: Vec<f64> = (0..i_max)
            .map(|i| i as f64 * w_max / (i_max - 1) as f64)
            .collect();
        let log_grid: Vec<f64> = grid
            .iter()
            .map(|&wj| if wj > 0.0 { wj.ln() } else { f64::NEG_INFINITY })
            .collect();
        let v = vec![1.0_f64; i_max];
        let ev = transition_ev(500_000.0, 0.07, 0.15, 1.0 / 12.0, &log_grid, &v);
        // With V=1 everywhere, total probability = 1, so EV should be close to 1
        assert!(
            (ev - 1.0).abs() < 0.01,
            "EV with unit V = {ev}, expected ~1.0"
        );
    }
}
