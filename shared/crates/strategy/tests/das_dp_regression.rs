//! Das 2020 backward-induction regression test.
//!
//! Validates that the DP backward induction produces a policy that meaningfully
//! outperforms the best static allocation in a goals-based accumulation scenario.
//!
//! # Scenario
//!
//! - W_0 = $100 K, T = 10 years (120 months), no withdrawal
//! - Terminal goal G_1 = $200 K (double initial wealth)
//! - Nominal two-asset frontier: μ_bonds = 5%, μ_equity = 10%, σ_equity = 17%
//!
//! The best static allocation (100% equity) achieves ~62% P(W_T ≥ $200K).
//! A threshold strategy (shift to bonds when W approaches the goal) achieves
//! ~70%.  The backward induction should find a policy at least as good as the
//! threshold strategy and significantly better than pure equity.
//!
//! Das 2020 (Computational Management Science 17: 613–640) reports a ~10 pp
//! advantage of the DP over a target-date fund in a comparable scenario.
//! We target ≥ 69% P(goal), which is ≥ 7 pp above the 62% static baseline.
//!
//! Note on live calibration: `Calibration::active()` uses real (inflation-
//! adjusted) returns (~5% equity, ~2.3% bonds), which create a degenerate
//! test regime where bonds dominate trivially.  This test uses hardcoded
//! nominal parameters matching Das 2020's US-market assumptions.

use rand::SeedableRng as _;
use rand_chacha::ChaCha8Rng;
use rand_distr::{Distribution as _, Normal};
use strategy::das_dp::{
    backward_induction::backward_induction,
    optimizable::{K, M_PORTFOLIOS},
};

/// Two-asset nominal frontier matching Das 2020 US-market parameters.
///
/// μ_equity = 10%, σ_equity = 17%, μ_bonds = 5% (all nominal annual).
fn nominal_frontier(m: usize) -> Vec<(f64, f64)> {
    assert!(m >= 2);
    let mu_bond = 0.05_f64;
    let mu_eq = 0.10_f64;
    let sigma_eq = 0.17_f64;
    (0..m)
        .map(|k| {
            let alpha = k as f64 / (m - 1) as f64;
            ((1.0 - alpha) * mu_bond + alpha * mu_eq, alpha * sigma_eq)
        })
        .collect()
}

/// Simulate a DP policy over `n_paths` paths.
///
/// Returns the fraction of paths where W_T ≥ `goal`.
#[allow(clippy::too_many_arguments)]
fn simulate_policy(
    policy: &[f32],
    frontier: &[(f64, f64)],
    w0: f64,
    goal: f64,
    w_max: f64,
    i_max: usize,
    cashflows: &[(f64, f64)],
    n_paths: u64,
) -> f64 {
    let dt = 1.0_f64 / 12.0;
    let mut successes = 0u64;

    for seed in 0..n_paths {
        let mut rng = ChaCha8Rng::seed_from_u64(seed);
        let mut w = w0;

        for (t, &(withdrawal, income)) in cashflows.iter().enumerate() {
            let w_net = w - withdrawal + income;
            if w_net <= 0.0 {
                w = 0.0;
                break;
            }

            // Wealth-grid lookup
            let i = ((w_net / w_max * (i_max - 1) as f64) as usize).min(i_max - 1);
            let sf = policy[t * i_max + i] as f64;

            // Frontier index from stock fraction
            let k = (sf * (frontier.len() - 1) as f64).round() as usize;
            let k = k.min(frontier.len() - 1);
            let (mu, sigma) = frontier[k];

            let log_ret: f64 = if sigma > 1e-12 {
                Normal::new((mu - 0.5 * sigma * sigma) * dt, sigma * dt.sqrt())
                    .unwrap()
                    .sample(&mut rng)
            } else {
                mu * dt
            };
            w = w_net * log_ret.exp();
        }
        if w >= goal {
            successes += 1;
        }
    }
    successes as f64 / n_paths as f64
}

/// Simulate a fixed static allocation; returns P(W_T ≥ goal).
fn simulate_static(
    frontier: &[(f64, f64)],
    k_alloc: usize,
    w0: f64,
    goal: f64,
    cashflows: &[(f64, f64)],
    n_paths: u64,
) -> f64 {
    let dt = 1.0_f64 / 12.0;
    let (mu, sigma) = frontier[k_alloc];
    let mut successes = 0u64;

    for seed in 0..n_paths {
        let mut rng = ChaCha8Rng::seed_from_u64(seed);
        let mut w = w0;
        for &(withdrawal, income) in cashflows {
            let w_net = w - withdrawal + income;
            if w_net <= 0.0 {
                w = 0.0;
                break;
            }
            let log_ret: f64 = if sigma > 1e-12 {
                Normal::new((mu - 0.5 * sigma * sigma) * dt, sigma * dt.sqrt())
                    .unwrap()
                    .sample(&mut rng)
            } else {
                mu * dt
            };
            w = w_net * log_ret.exp();
        }
        if w >= goal {
            successes += 1;
        }
    }
    successes as f64 / n_paths as f64
}

#[test]
fn das_dp_beats_static_equity_by_at_least_7pp() {
    // --- Scenario setup ---
    let w0 = 100_000.0_f64;
    let goal = 200_000.0_f64; // G_1: double initial wealth in 10 years
    let w_max = K * w0; // = 500 K

    // Pure accumulation — no withdrawals, no income
    let cashflows: Vec<(f64, f64)> = vec![(0.0, 0.0); 120];

    let frontier = nominal_frontier(M_PORTFOLIOS);

    // Finer grid (100 points) gives $5K resolution over $500K range,
    // placing W_0 = $100K at cell 20 out of 99 — well inside the grid.
    let i_max = 100_usize;

    // Terminal condition: V(W_T) = 1 if W_T ≥ G_1, else 0.
    // The two unused tier thresholds are set just above G_1 with zero weight.
    let g = [goal, goal + 1.0, goal + 2.0];
    let wts = [1.0_f64, 0.0, 0.0];

    let policy = backward_induction(&frontier, &cashflows, w_max, i_max, &g, &wts);

    let n_paths = 20_000_u64;

    // DP policy performance
    let p_dp = simulate_policy(
        &policy, &frontier, w0, goal, w_max, i_max, &cashflows, n_paths,
    );

    // Static 100% equity baseline (last frontier index)
    let p_equity = simulate_static(&frontier, frontier.len() - 1, w0, goal, &cashflows, n_paths);

    println!(
        "Das DP regression: P(DP) = {:.1}%,  P(100%% equity) = {:.1}%,  \
         advantage = {:.1} pp",
        p_dp * 100.0,
        p_equity * 100.0,
        (p_dp - p_equity) * 100.0,
    );

    // --- Assertions ---

    // The DP must beat static equity by ≥ 7 pp.
    // Das 2020 reports ~10 pp DP-vs-TDF advantage; we allow 3 pp tolerance
    // for grid discretization and two-asset simplification.
    let advantage = p_dp - p_equity;
    assert!(
        advantage >= 0.07,
        "DP advantage = {:.1} pp (expected ≥ 7 pp). \
         Backward induction may not be finding the optimal dynamic policy.",
        advantage * 100.0,
    );

    // DP absolute floor: paper reports 73.5%; we allow 4.5 pp for two-asset
    // simplification.  Also sanity-cap to catch miscoded simulations.
    assert!(
        p_dp >= 0.69,
        "P(DP goal) = {:.1}% — expected ≥ 69%%",
        p_dp * 100.0
    );
    assert!(
        p_dp <= 0.90,
        "P(DP goal) = {:.1}% — suspiciously high, check simulation",
        p_dp * 100.0
    );
}
