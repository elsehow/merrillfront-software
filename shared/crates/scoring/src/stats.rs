//! Small statistics helpers shared across the crate's aggregators.

/// Median of a value slice (consumes a clone-sorted copy). Empty → 0.0. NaN-safe
/// ordering (NaNs sort as equal); the inputs are finite spend dollars in
/// practice.
///
/// Midpoint form `(v[n/2 - 1] + v[n/2]) / 2.0` on even counts — deliberately
/// NOT unified with `score.rs::percentile_linear`, whose `lo + (hi - lo) * frac`
/// interpolation is mathematically but not bitwise equal.
pub(crate) fn median_of(values: &[f64]) -> f64 {
    if values.is_empty() {
        return 0.0;
    }
    let mut v = values.to_vec();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let n = v.len();
    if n % 2 == 1 {
        v[n / 2]
    } else {
        (v[n / 2 - 1] + v[n / 2]) / 2.0
    }
}
