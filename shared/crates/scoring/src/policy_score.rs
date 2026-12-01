//! `PolicyScore` — distributional summary across N MC paths.
//!
//! Post-ADR 0082 the objective is leximin native-unit goal scoring (see
//! `crate::goal` / `crate::goal_funding`); the ES/CVaR objective vector that
//! `PolicyScore` used to carry (flex-shortfall ES, net-worth CVaR, the EU-FR /
//! ICU / LPM-0 literature axes) is retired. What remains is:
//! - `ess_es`: R-U 2002 Expected Shortfall on per-path `essential_shortfall` at
//!   `tail_alpha` — the essentials feasibility metric the leximin admissibility
//!   gate reads (ADR 0072).
//! - a handful of parameter-free diagnostics: median bequest, mean/median
//!   lifespan, the prescribed turn-0 equity fraction, and the re-runnable
//!   worst-essentials seeds.

use crate::expected_shortfall::expected_shortfall;
use crate::score::PathScore;

#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct PolicyScore {
    /// R-U 2002 coherent Expected Shortfall on `PathScore.essential_shortfall`
    /// at `tail_alpha`. Real USD total over the path lifetime — the essentials
    /// feasibility metric the leximin admissibility gate constrains (ADR 0072).
    pub ess_es: f64,
    /// Cross-path **median** of `PathScore.terminal_wealth` (real USD) — the
    /// LIVED-frame estate diagnostic. Median, not mean: the bequest distribution
    /// is right-skewed, and the child-gift goals now carry the bequest objective.
    pub median_bequest: f64,
    /// Cross-path mean of `PathScore.lifespan_months` (household-end month).
    /// Parameter-free diagnostic — the honest counterweight to bequest: an estate
    /// gain bought by an EARLIER death shows up here as a DROP, not a silent win.
    /// Pairs with `--disability` what-if runs.
    pub mean_lifespan_months: f64,
    /// Cross-path median of `PathScore.lifespan_months`. Robust companion to
    /// `mean_lifespan_months` for the (left-skewed) lifespan distribution.
    pub median_lifespan_months: f64,
    /// Turn-0 prescribed savings-portfolio stock fraction, from the first path
    /// (deterministic across paths — computed from initial wealth/NPV before any
    /// returns). The prescribed allocation; 0.0 when none was logged at turn 0.
    pub prescribed_equity_pct: f64,
    pub n_paths: usize,
    /// Tail probability for the essentials ES (e.g. 0.10 = worst 10%).
    pub tail_alpha: f64,
    /// Top-`ceil(N · tail_alpha)` seeds sorted descending by
    /// `essential_shortfall` (worst essentials first). Re-run these to debug
    /// safety-critical failure modes.
    pub worst_seeds: Vec<u64>,
}

/// Mean of `field` across paths.
fn mean_of(path_scores: &[(u64, PathScore)], field: impl Fn(&PathScore) -> f64) -> f64 {
    path_scores.iter().map(|(_, ps)| field(ps)).sum::<f64>() / path_scores.len() as f64
}

/// Tail-α expected shortfall of `field` across paths.
fn es_of(
    path_scores: &[(u64, PathScore)],
    tail_alpha: f64,
    field: impl Fn(&PathScore) -> f64,
) -> f64 {
    let vals: Vec<f64> = path_scores.iter().map(|(_, ps)| field(ps)).collect();
    expected_shortfall(&vals, tail_alpha)
}

/// Cross-path median of `field` (NaN-as-equal sort; mean of the middle two
/// on even n).
fn median_of(path_scores: &[(u64, PathScore)], field: impl Fn(&PathScore) -> f64) -> f64 {
    let vals: Vec<f64> = path_scores.iter().map(|(_, ps)| field(ps)).collect();
    crate::stats::median_of(&vals)
}

/// Aggregate per-path scores into a `PolicyScore`.
///
/// `path_scores[i] = (seed, score)`; `seed` is the MC seed used to run that path,
/// kept alongside the score so `worst_seeds` can name the re-runnable subset.
/// `tail_alpha ∈ (0, 1]` is the essentials-ES tail probability.
///
/// # Panics
/// - if `path_scores` is empty (ES is undefined on no samples).
pub fn aggregate(path_scores: &[(u64, PathScore)], tail_alpha: f64) -> PolicyScore {
    assert!(
        !path_scores.is_empty(),
        "aggregate: cannot aggregate zero paths"
    );
    let n = path_scores.len();

    let ess_es = es_of(path_scores, tail_alpha, |ps| ps.essential_shortfall);
    let median_bequest = median_of(path_scores, |ps| ps.terminal_wealth);

    // Lifespan diagnostics (parameter-free): mean + median realized household-end
    // month, so a bequest gain bought by earlier death is visible as a shorter
    // lifespan rather than a silent welfare loss.
    let mean_lifespan_months = mean_of(path_scores, |ps| ps.lifespan_months as f64);
    let median_lifespan_months = median_of(path_scores, |ps| ps.lifespan_months as f64);

    // Turn-0 stock fraction is deterministic across paths — take it from the
    // first path. 0.0 sentinel when no allocation was logged at turn 0.
    let prescribed_equity_pct = path_scores
        .first()
        .map(|(_, ps)| ps.prescribed_equity_pct)
        .unwrap_or(0.0);

    // worst_seeds: top-ceil(N · tail_alpha) by essential_shortfall.
    let mut ranked: Vec<&(u64, PathScore)> = path_scores.iter().collect();
    ranked.sort_by(|a, b| {
        b.1.essential_shortfall
            .partial_cmp(&a.1.essential_shortfall)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let n_worst = ((n as f64) * tail_alpha).ceil().max(1.0) as usize;
    let worst_seeds: Vec<u64> = ranked
        .into_iter()
        .take(n_worst)
        .map(|(seed, _)| *seed)
        .collect();

    PolicyScore {
        ess_es,
        median_bequest,
        mean_lifespan_months,
        median_lifespan_months,
        prescribed_equity_pct,
        n_paths: n,
        tail_alpha,
        worst_seeds,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ps(seed: u64, short: f64) -> (u64, PathScore) {
        (
            seed,
            PathScore {
                essential_shortfall: short,
                lifespan_months: 360,
                ..PathScore::zeroed()
            },
        )
    }

    #[test]
    fn aggregate_single_path_recovers_inputs() {
        // Single path: ES collapses to the single sample's shortfall;
        // n_paths matches; worst_seeds has the one seed.
        let scores = vec![ps(42, 10_000.0)];
        let p = aggregate(&scores, 0.10);
        assert_eq!(p.n_paths, 1);
        assert_eq!(p.tail_alpha, 0.10);
        assert!((p.ess_es - 10_000.0).abs() < 1.0);
        assert_eq!(p.worst_seeds, vec![42]);
    }

    #[test]
    fn aggregate_picks_worst_seeds_correctly() {
        // 5 paths with shortfalls [100, 500, 50, 900, 10]. tail_alpha 0.40 →
        // ceil(5*0.4) = 2 worst. The top-2 by shortfall are seed 4 (900) and
        // seed 2 (500).
        let scores = vec![
            ps(1, 100.0),
            ps(2, 500.0),
            ps(3, 50.0),
            ps(4, 900.0),
            ps(5, 10.0),
        ];
        let p = aggregate(&scores, 0.40);
        assert_eq!(p.worst_seeds, vec![4, 2]);
    }

    #[test]
    fn worst_seeds_always_at_least_one() {
        // tail_alpha = 0.01 on N=2 paths → ceil(0.02) = 1, not 0.
        let scores = vec![ps(1, 5.0), ps(2, 100.0)];
        let p = aggregate(&scores, 0.01);
        assert_eq!(p.worst_seeds.len(), 1);
        assert_eq!(p.worst_seeds[0], 2);
    }

    #[test]
    fn ess_es_is_tail_mean_of_per_path_essential_shortfall() {
        // 5 paths, tail_alpha 0.40 → ceil(2) worst = mean(900, 500) = 700.
        let scores = vec![
            ps(1, 100.0),
            ps(2, 500.0),
            ps(3, 50.0),
            ps(4, 900.0),
            ps(5, 10.0),
        ];
        let p = aggregate(&scores, 0.40);
        assert!((p.ess_es - 700.0).abs() < 1e-6, "ess_es = {}", p.ess_es);
    }

    #[test]
    fn policy_score_serializes_to_expected_json_fields() {
        let scores = vec![ps(1, 10.0), ps(2, 5.0)];
        let p = aggregate(&scores, 0.5);
        let json = serde_json::to_string(&p).unwrap();
        for field in &[
            "ess_es",
            "median_bequest",
            "mean_lifespan_months",
            "median_lifespan_months",
            "prescribed_equity_pct",
            "n_paths",
            "tail_alpha",
            "worst_seeds",
        ] {
            assert!(
                json.contains(&format!("\"{field}\"")),
                "missing {field}: {json}"
            );
        }
        // The retired ES/CVaR objective axes must be gone.
        for removed in &[
            "flex_es",
            "flex_es_l2",
            "nw_cvar_oct_2040",
            "expected_bequest",
            "lifestyle_surplus_med",
            "lpm0_p_success",
            "mean_aggregate_eu_fr",
            "mean_intertemporal_consumption_utility",
        ] {
            assert!(
                !json.contains(&format!("\"{removed}\"")),
                "found retired field {removed}: {json}"
            );
        }
    }

    #[test]
    #[should_panic(expected = "cannot aggregate zero paths")]
    fn aggregate_panics_on_empty() {
        aggregate(&[], 0.10);
    }

    fn ps_with_terminal(seed: u64, terminal: f64) -> (u64, PathScore) {
        (
            seed,
            PathScore {
                lifespan_months: 360,
                terminal_wealth: terminal,
                ..PathScore::zeroed()
            },
        )
    }

    #[test]
    fn median_bequest_is_cross_path_median_of_terminal_wealth() {
        // Out-of-order [300k, 100k, 200k] → median 200k.
        let scores = vec![
            ps_with_terminal(1, 300_000.0),
            ps_with_terminal(2, 100_000.0),
            ps_with_terminal(3, 200_000.0),
        ];
        let p = aggregate(&scores, 0.10);
        assert!(
            (p.median_bequest - 200_000.0).abs() < 1e-6,
            "got {}",
            p.median_bequest
        );
    }

    fn ps_with_lifespan(seed: u64, lifespan_months: u32) -> (u64, PathScore) {
        (
            seed,
            PathScore {
                lifespan_months,
                ..PathScore::zeroed()
            },
        )
    }

    #[test]
    fn lifespan_diagnostics_mean_and_median_odd_n() {
        // lifespans [120, 600, 360] → mean 360, median 360.
        let scores = vec![
            ps_with_lifespan(1, 120),
            ps_with_lifespan(2, 600),
            ps_with_lifespan(3, 360),
        ];
        let p = aggregate(&scores, 0.10);
        assert!((p.mean_lifespan_months - 360.0).abs() < 1e-9);
        assert!((p.median_lifespan_months - 360.0).abs() < 1e-9);
    }

    #[test]
    fn earlier_death_lowers_mean_lifespan() {
        // The diagnostic's point: a mortality-shortening intervention registers as
        // a DROP in mean lifespan (even where it could raise the estate).
        let baseline = vec![
            ps_with_lifespan(1, 600),
            ps_with_lifespan(2, 600),
            ps_with_lifespan(3, 600),
        ];
        let with_early_death = vec![
            ps_with_lifespan(1, 600),
            ps_with_lifespan(2, 240), // dies ~30y sooner
            ps_with_lifespan(3, 600),
        ];
        let p0 = aggregate(&baseline, 0.10);
        let p1 = aggregate(&with_early_death, 0.10);
        assert!(
            p1.mean_lifespan_months < p0.mean_lifespan_months,
            "early death must lower mean lifespan: {} !< {}",
            p1.mean_lifespan_months,
            p0.mean_lifespan_months
        );
    }
}
