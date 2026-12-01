//! Compare a monthly proxy with published cumulative whole-month returns.
//! No inferred monthly fund observations, independent-sample count or fitting.
use super::ComparisonError;
use crate::historical::fund_history::ReinvestedMonth;
use domain::YearMonth;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Inclusive complete months. Returns are fractions, cumulative (NOT annualized),
/// and retain the publication's rounding. A partial inception month is unsupported.
#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ReportedPeriod {
    pub start: YearMonth,
    pub end: YearMonth,
    pub cumulative_nominal_total_return: f64,
}

#[derive(Debug, Serialize)]
pub struct ReportedPeriodComparison {
    pub reported: ReportedPeriod,
    pub months: usize,
    pub modeled_cumulative_nominal_total_return: f64,
    /// Same cumulative units as the report, not an annualized tracking error.
    pub modeled_minus_reported: f64,
}

/// Retain every declared period in input order, including overlaps. There is no
/// pooled error statistic: e.g. Q2, YTD and trailing-year returns share months.
/// Source binding, rounding interpretation and proxy suitability remain the
/// caller's responsibility. Missing modeled months are errors, never dropped.
pub fn compare_reported_periods(
    reported: &[ReportedPeriod],
    modeled: &[ReinvestedMonth],
) -> Result<Vec<ReportedPeriodComparison>, ComparisonError> {
    if reported.is_empty() || reported.iter().any(|r| r.start > r.end) {
        return Err(ComparisonError::Window);
    }
    if modeled.windows(2).any(|p| p[0].month >= p[1].month) {
        return Err(ComparisonError::Calendar);
    }
    let index: BTreeMap<_, _> = modeled
        .iter()
        .map(|r| (r.month, r.nominal_total_return))
        .collect();
    reported
        .iter()
        .map(|r| {
            if !r.cumulative_nominal_total_return.is_finite()
                || r.cumulative_nominal_total_return <= -1.
            {
                return Err(ComparisonError::Value);
            }
            let (mut month, mut months, mut log_return) = (r.start, 0, 0.);
            loop {
                let value = index
                    .get(&month)
                    .ok_or_else(|| ComparisonError::Missing(month.as_string()))?;
                if !value.is_finite() || *value <= -1. {
                    return Err(ComparisonError::Value);
                }
                log_return += value.ln_1p();
                months += 1;
                if month == r.end {
                    break;
                }
                month = month.next();
            }
            let total = log_return.exp_m1();
            let difference = total - r.cumulative_nominal_total_return;
            if !total.is_finite() || total <= -1. || !difference.is_finite() {
                return Err(ComparisonError::Value);
            }
            Ok(ReportedPeriodComparison {
                reported: r.clone(),
                months,
                modeled_cumulative_nominal_total_return: total,
                modeled_minus_reported: difference,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture() -> (Vec<ReinvestedMonth>, ReportedPeriod) {
        let months = (1..=3)
            .zip([0.1, -0.1, 0.02])
            .map(|(m, nominal_total_return)| ReinvestedMonth {
                month: YearMonth::new(2025, m).unwrap(),
                nominal_total_return,
            })
            .collect::<Vec<_>>();
        let period = ReportedPeriod {
            start: months[0].month,
            end: months[2].month,
            cumulative_nominal_total_return: 0.0098,
        };
        (months, period)
    }
    #[test]
    fn compounds_exact_periods_and_retains_overlaps_without_annualizing() {
        let (months, period) = fixture();
        let single = ReportedPeriod {
            start: period.end,
            end: period.end,
            cumulative_nominal_total_return: 0.015,
        };
        let rows = compare_reported_periods(&[period, single], &months).unwrap();
        assert_eq!(rows.iter().map(|r| r.months).collect::<Vec<_>>(), [3, 1]);
        assert!(rows[0].modeled_minus_reported.abs() < 1e-14);
        assert!((rows[1].modeled_minus_reported - 0.005).abs() < 1e-14);
        assert!((rows[0].modeled_cumulative_nominal_total_return - 0.0098).abs() < 1e-14);
    }
    #[test]
    fn requires_all_period_months_and_rejects_invalid_histories() {
        let (months, period) = fixture();
        let run =
            |m: &[ReinvestedMonth]| compare_reported_periods(std::slice::from_ref(&period), m);
        assert!(matches!(
            run(&[months[0], months[2]]),
            Err(ComparisonError::Missing(_))
        ));
        for bad in [
            [months[0], months[0], months[2]],
            [months[1], months[0], months[2]],
        ] {
            assert!(matches!(run(&bad), Err(ComparisonError::Calendar)));
        }
        for bad in [-1., f64::NAN, f64::INFINITY] {
            let mut history = months.clone();
            history[1].nominal_total_return = bad;
            assert!(matches!(run(&history), Err(ComparisonError::Value)));
            let mut report = period.clone();
            report.cumulative_nominal_total_return = bad;
            assert!(matches!(
                compare_reported_periods(&[report], &months),
                Err(ComparisonError::Value)
            ));
        }
        assert!(matches!(
            compare_reported_periods(&[], &months),
            Err(ComparisonError::Window)
        ));
        let reversed = ReportedPeriod {
            start: period.end,
            end: period.start,
            ..period
        };
        assert!(matches!(
            compare_reported_periods(&[reversed], &months),
            Err(ComparisonError::Window)
        ));
    }
}
