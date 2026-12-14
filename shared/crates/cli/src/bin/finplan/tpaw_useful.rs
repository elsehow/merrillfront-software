//! Paired comparisons of the preview's two spending trajectories: differences,
//! histograms and a practical-equivalence classification.
use super::{Quantiles, quantiles};

#[derive(serde::Serialize)]
pub struct Difference {
    pub expected: f64,
    pub range: Quantiles,
}

/// Practical equivalence is not failure to detect a difference. Both the
/// paired mean interval AND an adverse-tail bound must fit declared margins.
/// Intervals measure Monte Carlo sampling precision conditional on this model,
/// not uncertainty in household inputs, return assumptions or the tax bridge.
#[derive(serde::Serialize)]
pub struct Impact {
    pub classification: &'static str,
    pub critical: bool,
    pub mean_interval_95: [f64; 2],
    pub mean_tolerance: f64,
    pub path_tolerance: f64,
    pub worse_probability: f64,
    pub worse_probability_interval_95: [f64; 2],
    pub probability_limit: f64,
    pub samples: usize,
}

// Wilson score interval, including honest nonzero upper limits for zero events.
// https://www.itl.nist.gov/div898/handbook/prc/section2/prc241.htm
fn wilson(events: usize, samples: usize) -> [f64; 2] {
    let n = samples as f64;
    let p = events as f64 / n;
    let z = 1.96_f64;
    let divisor = 1.0 + z * z / n;
    let center = (p + z * z / (2.0 * n)) / divisor;
    let radius = z * (p * (1.0 - p) / n + z * z / (4.0 * n * n)).sqrt() / divisor;
    [(center - radius).max(0.0), (center + radius).min(1.0)]
}

pub fn impact(planned: &[f64], allowance: &[f64], kind: &str, target: f64, fx: f64) -> Impact {
    assert!(planned.len() > 1 && planned.len() == allowance.len());
    let deltas = planned
        .iter()
        .zip(allowance)
        .map(|(a, b)| a - b)
        .collect::<Vec<_>>();
    let n = deltas.len() as f64;
    let mean = deltas.iter().sum::<f64>() / n;
    let se = (deltas.iter().map(|d| (d - mean).powi(2)).sum::<f64>() / (n - 1.0) / n).sqrt();
    let mean_interval_95 = [mean - 1.96 * se, mean + 1.96 * se];
    let critical = !matches!(kind, "trips_per_year" | "monthly_usd" | "annual_usd");
    let mean_tolerance = match kind {
        "trips_per_year" => 0.1, // one whole-family trip equivalent per decade
        "monthly_usd" => (100.0 * fx).max(0.05 * target),
        "annual_usd" => (500.0 * fx).max(0.05 * target),
        "total_usd" => (500.0 * fx).max(0.01 * target),
        _ => 0.01,
    };
    let path_tolerance = if matches!(kind, "children" | "years_per_child" | "years") {
        1e-7
    } else if critical {
        mean_tolerance
    } else {
        2.0 * mean_tolerance
    };
    let probability_limit = if critical { 0.01 } else { 0.05 };
    let events = deltas.iter().filter(|d| **d > path_tolerance).count();
    let worse_probability_interval_95 = wilson(events, deltas.len());
    let tail_small = worse_probability_interval_95[1] <= probability_limit;
    let classification = if mean_interval_95[0] >= -mean_tolerance
        && mean_interval_95[1] <= mean_tolerance
        && tail_small
    {
        "equivalent"
    } else if mean_interval_95[1] < -mean_tolerance && tail_small {
        "improvement"
    } else if mean_interval_95[0] > mean_tolerance
        || worse_probability_interval_95[0] > probability_limit
    {
        "tradeoff"
    } else {
        "uncertain"
    };
    Impact {
        classification,
        critical,
        mean_interval_95,
        mean_tolerance,
        path_tolerance,
        worse_probability: events as f64 / n,
        worse_probability_interval_95,
        probability_limit,
        samples: deltas.len(),
    }
}

#[derive(serde::Serialize)]
pub struct HistogramBin {
    pub low: f64,
    pub high: f64,
    pub count: usize,
}

#[derive(serde::Serialize)]
pub struct Histogram {
    pub min: f64,
    pub max: f64,
    pub samples: usize,
    pub bins: Vec<HistogramBin>,
}

/// Shared bin edges from actual paired samples. Integer/count outcomes retain
/// their point masses; identical outcomes become one honest spike, not an
/// invented spread inferred from percentiles.
pub fn histograms(a: &[f64], b: &[f64], target: f64, discrete: bool) -> (Histogram, Histogram) {
    assert!(!a.is_empty() && a.len() == b.len());
    let mut unique: Vec<_> = a.iter().chain(b).copied().collect();
    unique.sort_by(f64::total_cmp);
    unique.dedup_by(|a, b| (*a - *b).abs() < 1e-8);
    let max = target.max(*unique.last().unwrap()).max(1e-9);
    let points = unique.len() == 1 || discrete;
    let edges: Vec<_> = if points {
        unique.iter().map(|v| (*v, *v)).collect()
    } else {
        (0..24)
            .map(|i| (max * i as f64 / 24.0, max * (i + 1) as f64 / 24.0))
            .collect()
    };
    let make = |values: &[f64]| {
        let mut bins: Vec<_> = edges
            .iter()
            .map(|(low, high)| HistogramBin {
                low: *low,
                high: *high,
                count: 0,
            })
            .collect();
        for value in values {
            let index = if points {
                unique
                    .iter()
                    .position(|v| (*v - *value).abs() < 1e-8)
                    .unwrap()
            } else {
                ((*value / max * 24.0).floor() as usize).min(23)
            };
            bins[index].count += 1;
        }
        Histogram {
            min: 0.0,
            max,
            samples: values.len(),
            bins,
        }
    };
    (make(a), make(b))
}

pub fn difference(planned: &[f64], allowance: &[f64]) -> Difference {
    assert_eq!(planned.len(), allowance.len());
    let differences: Vec<_> = planned.iter().zip(allowance).map(|(a, b)| a - b).collect();
    Difference {
        expected: differences.iter().sum::<f64>() / differences.len() as f64,
        range: quantiles(differences),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn equivalence_requires_small_mean_and_small_adverse_tail() {
        let planned = vec![1.0; 1000];
        let same = impact(&planned, &vec![0.96; 1000], "trips_per_year", 1.0, 0.75);
        assert_eq!(same.classification, "equivalent");
        let mut allowance = vec![1.0; 1000];
        allowance[..100].fill(0.6); // Same .04 mean; ten percent lose .4 trips/yr.
        let lumpy = impact(&planned, &allowance, "trips_per_year", 1.0, 0.75);
        assert_eq!(lumpy.classification, "tradeoff");
        assert_eq!(lumpy.worse_probability, 0.1);
        let mut offsetting = vec![0.0; 1000];
        offsetting[..500].fill(2.0);
        assert_eq!(
            impact(&planned, &offsetting, "trips_per_year", 1.0, 0.75).classification,
            "tradeoff"
        );
    }
    #[test]
    fn rare_college_loss_is_not_hidden_by_a_small_average_count() {
        let mut allowance = vec![2.0; 1000];
        allowance[..40].fill(1.0);
        let out = impact(&vec![2.0; 1000], &allowance, "children", 2.0, 0.75);
        assert_eq!(out.classification, "tradeoff");
        assert_eq!(out.worse_probability, 0.04);
        assert!(out.critical);
    }
    #[test]
    fn zero_observed_events_still_have_sampling_uncertainty() {
        let small = impact(&[1.0; 32], &[1.0; 32], "children", 1.0, 0.75);
        assert_eq!(small.classification, "uncertain");
        let large = impact(&[1.0; 1000], &[1.0; 1000], "children", 1.0, 0.75);
        assert_eq!(large.classification, "equivalent");
        assert!(large.worse_probability_interval_95[1] > 0.0);
        assert!((large.worse_probability_interval_95[1] - 3.8416 / 1003.8416).abs() < 1e-12);
    }
    #[test]
    fn cash_tolerance_is_in_displayed_cad_and_keeps_real_improvements() {
        let out = impact(
            &[3000.0; 1000],
            &[2980.0; 1000],
            "monthly_usd",
            3000.0,
            0.75,
        );
        assert_eq!(out.mean_tolerance, 150.0);
        assert_eq!(out.classification, "equivalent");
        assert_eq!(
            impact(&[1.0; 1000], &[1.2; 1000], "trips_per_year", 1.0, 0.75).classification,
            "improvement"
        );
    }
    #[test]
    fn differences_pair_paths_and_preserve_improvements() {
        let out = difference(&[1.0, 10.0, 100.0], &[100.0, 9.0, 2.0]);
        assert_eq!(out.expected, 0.0);
        assert_eq!(out.range.p10, -99.0);
        assert_eq!(out.range.p90, 98.0);
    }
    #[test]
    fn histograms_share_bins_conserve_counts_and_preserve_point_masses() {
        let (a, b) = histograms(&[14.0; 1000], &[14.0; 1000], 14.0, true);
        assert_eq!(a.bins.len(), 1);
        assert_eq!(a.bins[0].low, 14.0);
        assert_eq!(a.bins[0].high, 14.0);
        assert_eq!(b.bins[0].count, 1000);
        let (a, b) = histograms(&[0.0, 0.1, 0.5, 1.0], &[0.1, 0.5, 0.9, 1.0], 1.0, false);
        assert_eq!(a.bins.iter().map(|b| b.count).sum::<usize>(), 4);
        assert_eq!(b.bins.iter().map(|b| b.count).sum::<usize>(), 4);
        assert!(
            a.bins
                .iter()
                .zip(&b.bins)
                .all(|(a, b)| a.low == b.low && a.high == b.high)
        );
        assert_eq!(a.bins.last().unwrap().count, 1);
    }
}
