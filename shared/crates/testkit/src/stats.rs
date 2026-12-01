//! Median / quantile / paired-delta helpers over per-path scores, and the
//! byte-identity `PolicyScore` comparator.

use scoring::{PathScore, PolicyScore};

/// Median of a metric extracted from per-path scores. Sorts a copy; for even N
/// returns the upper-mid element (deterministic, sufficient for the directional
/// median-bequest assertions — not a statistical mean).
pub fn median_of(scores: &[(u64, PathScore)], extract: impl Fn(&PathScore) -> f64) -> f64 {
    // `test_support::median` sorts by `total_cmp` — NaN-safe (a total order
    // over all f64); gr9g extends these helpers to metrics that can be NaN
    // (e.g. ratio-based scores), where `partial_cmp(..).unwrap()` would panic.
    test_support::median(scores.iter().map(|(_, ps)| extract(ps)).collect())
}

/// Median terminal wealth (the bequest signal for P1).
pub fn median_terminal_wealth(scores: &[(u64, PathScore)]) -> f64 {
    median_of(scores, |ps| ps.terminal_wealth)
}

/// The `q`-quantile (q ∈ \[0,1\]) of a metric over per-path scores. Nearest-rank
/// on a sorted copy. Deterministic; used for tail assertions where the affected
/// paths concentrate (e.g. lower-tail terminal wealth).
pub fn quantile_of(
    scores: &[(u64, PathScore)],
    q: f64,
    extract: impl Fn(&PathScore) -> f64,
) -> f64 {
    // NaN-safe total order (see `median_of`).
    test_support::quantile(scores.iter().map(|(_, ps)| extract(ps)).collect(), q)
}

/// The outcome of a paired per-seed comparison of a metric between two arms
/// (`baseline` and `treated`) run on the SAME seeds. `extract` pulls the metric
/// from each path's score. Robust to a low event rate: rather than a median
/// (which a minority-onset hazard can't move), this counts how many seeds moved
/// strictly down/up and the largest downward move.
#[derive(Debug, Clone)]
pub struct PairedDelta {
    /// Seeds where `treated < baseline` (the metric moved DOWN), with the
    /// magnitude `baseline - treated`.
    pub strictly_less: Vec<(u64, f64)>,
    /// Seeds where `treated > baseline` (the metric moved UP) — for a
    /// monotone wealth-reducer (income loss + expense) this MUST be empty; any
    /// entry is a real bug, not noise.
    pub strictly_greater: Vec<(u64, f64)>,
    /// Count of seeds with no change.
    pub equal: usize,
}

/// Pair two per-path score vectors by seed and compare `extract(metric)`.
/// Panics if the two runs used different seed sets (they must be the SAME seeds
/// for a valid paired comparison). `baseline`/`treated` are `(seed, PathScore)`
/// vectors as returned by [`crate::run_policy`] /
/// [`crate::run_policy_with_balance`].
pub fn paired_delta(
    baseline: &[(u64, PathScore)],
    treated: &[(u64, PathScore)],
    extract: impl Fn(&PathScore) -> f64,
) -> PairedDelta {
    assert_eq!(
        baseline.len(),
        treated.len(),
        "paired_delta: arms must have the same number of paths"
    );
    let mut strictly_less = Vec::new();
    let mut strictly_greater = Vec::new();
    let mut equal = 0usize;
    for ((s_b, b), (s_t, t)) in baseline.iter().zip(treated.iter()) {
        assert_eq!(
            s_b, s_t,
            "paired_delta: arms must be run on the SAME seeds (got {s_b} vs {s_t})"
        );
        let vb = extract(b);
        let vt = extract(t);
        if vt < vb {
            strictly_less.push((*s_b, vb - vt));
        } else if vt > vb {
            strictly_greater.push((*s_b, vt - vb));
        } else {
            equal += 1;
        }
    }
    PairedDelta {
        strictly_less,
        strictly_greater,
        equal,
    }
}

/// Compare two `PolicyScore`s for BYTE-identity across every field. f64 fields
/// are compared on their raw bits (so `-0.0 != 0.0` and `NaN` bit patterns must
/// match exactly — true byte-identity, not `PartialEq`). Returns the first
/// differing field name, or `None` if byte-identical.
pub fn first_policy_score_diff(a: &PolicyScore, b: &PolicyScore) -> Option<String> {
    macro_rules! bits_eq {
        ($field:ident) => {
            if a.$field.to_bits() != b.$field.to_bits() {
                return Some(format!(
                    "{}: {:?} (bits {:#x}) != {:?} (bits {:#x})",
                    stringify!($field),
                    a.$field,
                    a.$field.to_bits(),
                    b.$field,
                    b.$field.to_bits()
                ));
            }
        };
    }
    bits_eq!(ess_es);
    bits_eq!(median_bequest);
    bits_eq!(mean_lifespan_months);
    bits_eq!(median_lifespan_months);
    bits_eq!(prescribed_equity_pct);
    bits_eq!(tail_alpha);
    if a.n_paths != b.n_paths {
        return Some(format!("n_paths: {} != {}", a.n_paths, b.n_paths));
    }
    if a.worst_seeds != b.worst_seeds {
        return Some(format!(
            "worst_seeds: {:?} != {:?}",
            a.worst_seeds, b.worst_seeds
        ));
    }
    None
}
