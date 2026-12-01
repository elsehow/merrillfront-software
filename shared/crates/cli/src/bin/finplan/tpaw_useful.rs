//! Human outcomes from the same funded dollars, not an additional strategy.
use super::{GoalInput, GoalUnit, Quantiles, quantiles};

#[derive(Clone)]
pub(super) struct PathOutcome {
    pub value: f64,
    pub acceptable: bool,
    pub below_minimum_years: f64,
    pub longest_below_minimum: f64,
}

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

#[derive(serde::Serialize)]
pub(super) struct Outcome {
    pub kind: &'static str,
    pub expected: f64,
    pub range: Quantiles,
    pub target: f64,
    pub acceptable_probability: f64,
    pub definition: String,
    pub below_minimum_years: Quantiles,
    pub longest_below_minimum: Quantiles,
    pub cost_vs_planned: Option<Difference>,
    pub comparison: Option<Impact>,
    pub histogram: Option<Histogram>,
}

fn trips(goal: &GoalInput) -> Option<f64> {
    match goal.id.as_str() {
        "travel_international" => Some(1.0),
        "travel_domestic" => Some(2.0),
        _ => None,
    }
}

pub(super) fn measure(
    goal: &GoalInput,
    funding: &scoring::goal_funding::MonthlyGoalFunding,
    native_score: f64,
    months: usize,
    children: usize,
) -> PathOutcome {
    let annual: Vec<_> = funding.years.iter().filter(|y| y.planned > 0.0).collect();
    let ratios: Vec<_> = annual
        .iter()
        .map(|y| (y.funded / y.planned).clamp(0.0, 1.0))
        .collect();
    let flexible_lifestyle = matches!(
        goal.id.as_str(),
        "luxe" | "luxe_empty_nest" | "empty_nest_travel"
    );
    let threshold = if trips(goal).is_some() {
        0.5
    } else if flexible_lifestyle {
        0.8
    } else {
        0.99
    };
    let mut below = 0;
    let mut run = 0;
    let mut longest = 0;
    let mut previous_year = None;
    for (year, ratio) in annual.iter().zip(&ratios) {
        if *ratio + 1e-6 < threshold {
            below += 1;
            run = if previous_year == Some(year.year - 1) {
                run + 1
            } else {
                1
            };
            longest = longest.max(run);
        } else {
            run = 0;
        }
        previous_year = Some(year.year);
    }
    let total_funded: f64 = annual.iter().map(|y| y.funded).sum();
    let value = if let Some(target) = trips(goal) {
        // Equal weight to each travel year. Cost inflation cannot make the
        // last trip-year count more than the years when the kids were young.
        target * ratios.iter().sum::<f64>() / ratios.len().max(1) as f64
    } else {
        match goal.unit {
            GoalUnit::FractionOfClaimantsCleared { claimants, .. } => {
                native_score * claimants as f64
            }
            GoalUnit::FractionOfPeriodsCovered { .. } => {
                native_score * funding.periods.len() as f64 / children.max(1) as f64
            }
            _ if goal.id == "luxe" || goal.id == "luxe_empty_nest" => {
                total_funded / months.max(1) as f64
            }
            _ if goal.id == "empty_nest_travel" => total_funded / annual.len().max(1) as f64,
            _ => total_funded,
        }
    };
    let acceptable = if trips(goal).is_some() {
        // A reviewable guess, not a user-confirmed minimum: at least half the
        // planned travel in 80% of active years, no three consecutive misses.
        below as f64 <= 0.2 * ratios.len() as f64 + 1e-6 && longest <= 2
    } else if flexible_lifestyle {
        below == 0
    } else {
        native_score + 1e-6 >= 1.0
    };
    PathOutcome {
        value,
        acceptable,
        below_minimum_years: below as f64,
        longest_below_minimum: longest as f64,
    }
}

pub(super) fn reduce(goal: &GoalInput, values: &[&PathOutcome], target: f64) -> Outcome {
    let (kind, definition) = if let Some(count) = trips(goal) {
        (
            "trips_per_year",
            format!(
                "{count:.0} whole-family trip equivalents per year at the saved annual budget. Domestic assumes two trips sharing the domestic budget; international assumes one. Costs include two adults and the children at home, with age-based costs. A fraction can mean cheaper trips or fewer trips over time; no trip dates or carry-forward travel fund are simulated. Draft minimum: at least {:.1} equivalents in 80% of active years, with no more than two consecutive years below that.",
                count / 2.0
            ),
        )
    } else {
        match goal.unit {
            GoalUnit::FractionOfClaimantsCleared { clear_threshold, .. } => ("children", format!("Number of children whose complete scheduled college upgrade is at least {:.0}% funded, above the cheaper education option. The stoplight tests that every child clears this saved threshold.", clear_threshold*100.0)),
            GoalUnit::FractionOfPeriodsCovered { cover_threshold } => ("years_per_child", format!("Covered child-years divided by the number of children. A child-year counts when at least {:.0}% of its scheduled cost is funded. The stoplight tests that every required child-year clears the saved threshold.", cover_threshold*100.0)),
            _ if goal.id == "luxe" || goal.id == "luxe_empty_nest" => ("monthly_usd", "Average monthly discretionary spending over this phase, in today's money; it follows the saved real growth and child-age schedule. Draft minimum: at least 80% of that year's planned budget in every active year.".into()),
            _ if goal.id == "empty_nest_travel" => ("annual_usd", "Average annual couple-travel budget over its scheduled years, in today's money. Draft minimum: at least 80% of each year's planned travel budget.".into()),
            _ => ("total_usd", goal.target_description.clone()),
        }
    };
    Outcome {
        kind,
        target,
        definition,
        expected: values.iter().map(|p| p.value).sum::<f64>() / values.len() as f64,
        range: quantiles(values.iter().map(|p| p.value).collect()),
        acceptable_probability: values.iter().filter(|p| p.acceptable).count() as f64
            / values.len() as f64,
        below_minimum_years: quantiles(values.iter().map(|p| p.below_minimum_years).collect()),
        longest_below_minimum: quantiles(values.iter().map(|p| p.longest_below_minimum).collect()),
        cost_vs_planned: None,
        comparison: None,
        histogram: None,
    }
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
