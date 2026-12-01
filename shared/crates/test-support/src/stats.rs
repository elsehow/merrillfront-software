//! Plain-`f64` order statistics for test assertions.
//!
//! These are the TEST-side conventions (deterministic, NaN-safe via
//! `total_cmp`, panic on empty input): `median` returns the upper-mid element
//! for even N — sufficient for directional assertions, not a statistical mean.
//! Production code keeps its own semantics (e.g. the cli `median` averages the
//! two mids and returns NaN on empty; `scoring::stats::median_of` returns 0.0
//! on empty) — do NOT swap those onto these.

/// Median by sorted upper-mid element (`vals[len / 2]`). NaN-safe total order;
/// panics on empty input.
pub fn median(mut vals: Vec<f64>) -> f64 {
    assert!(!vals.is_empty(), "median: empty input");
    vals.sort_by(f64::total_cmp);
    vals[vals.len() / 2]
}

/// Nearest-rank `q`-quantile (q ∈ [0,1], clamped) on a sorted copy. NaN-safe
/// total order; panics on empty input.
pub fn quantile(mut vals: Vec<f64>, q: f64) -> f64 {
    assert!(!vals.is_empty(), "quantile: empty input");
    vals.sort_by(f64::total_cmp);
    let idx = (((vals.len() - 1) as f64) * q.clamp(0.0, 1.0)).round() as usize;
    vals[idx]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn median_upper_mid_for_even_n() {
        assert_eq!(median(vec![4.0, 1.0, 3.0, 2.0]), 3.0);
        assert_eq!(median(vec![3.0, 1.0, 2.0]), 2.0);
    }

    #[test]
    fn quantile_nearest_rank_endpoints() {
        let v = vec![10.0, 30.0, 20.0, 40.0, 50.0];
        assert_eq!(quantile(v.clone(), 0.0), 10.0);
        assert_eq!(quantile(v.clone(), 0.5), 30.0);
        assert_eq!(quantile(v, 1.0), 50.0);
    }
}
