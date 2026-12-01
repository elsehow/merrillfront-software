//! Return-only reconciliation. No invented cash channels or calibration verdict.
use super::{ComparisonError, PairedMetrics, metrics};
use crate::historical::fund_history::ReinvestedMonth;
use domain::YearMonth;
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Debug, Serialize)]
pub struct ReinvestedComparison {
    pub start: YearMonth,
    pub end: YearMonth,
    pub nominal_total_return: PairedMetrics,
    /// Every requested month is retained, including discrepancies. No trimming.
    pub observations: Vec<ReinvestedDifference>,
}

#[derive(Debug, Serialize)]
pub struct ReinvestedDifference {
    pub month: YearMonth,
    pub observed_return: f64,
    pub modeled_return: f64,
    pub modeled_minus_observed: f64,
}

/// Compare an explicitly declared consecutive window using the same descriptive
/// metrics as the price/distribution comparator. Total returns alone cannot
/// validate income, tax character, or a proxy's economic suitability.
pub fn compare_reinvested(
    observed: &[ReinvestedMonth],
    modeled: &[ReinvestedMonth],
    start: YearMonth,
    end: YearMonth,
) -> Result<ReinvestedComparison, ComparisonError> {
    if start >= end {
        return Err(ComparisonError::Window);
    }
    if [observed, modeled]
        .iter()
        .any(|rows| rows.windows(2).any(|p| p[0].month >= p[1].month))
    {
        return Err(ComparisonError::Calendar);
    }
    let index = |rows: &[ReinvestedMonth]| {
        rows.iter()
            .map(|r| (r.month, r.nominal_total_return))
            .collect::<BTreeMap<_, _>>()
    };
    let (observed, modeled) = (index(observed), index(modeled));
    let mut observations = Vec::new();
    let mut pairs = Vec::new();
    let mut month = start;
    loop {
        let get = |rows: &BTreeMap<YearMonth, f64>| {
            rows.get(&month)
                .copied()
                .ok_or_else(|| ComparisonError::Missing(month.as_string()))
        };
        let (o, m) = (get(&observed)?, get(&modeled)?);
        if [o, m].iter().any(|r| !r.is_finite() || *r <= -1.) {
            return Err(ComparisonError::Value);
        }
        pairs.push((o, m));
        observations.push(ReinvestedDifference {
            month,
            observed_return: o,
            modeled_return: m,
            modeled_minus_observed: m - o,
        });
        if month == end {
            break;
        }
        month = month.next();
    }
    Ok(ReinvestedComparison {
        start,
        end,
        nominal_total_return: metrics(&pairs)?,
        observations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn rows(values: &[f64]) -> Vec<ReinvestedMonth> {
        values
            .iter()
            .enumerate()
            .map(|(i, r)| ReinvestedMonth {
                month: YearMonth::new(2025, i as u32 + 1).unwrap(),
                nominal_total_return: *r,
            })
            .collect()
    }
    #[test]
    fn preserves_discrepancies_without_claiming_cash_or_calibration() {
        let o = rows(&[0.01, 0.02, -0.03]);
        let m = rows(&[0.02, 0.01, -0.03]);
        let c = compare_reinvested(&o, &m, o[0].month, o[2].month).unwrap();
        assert_eq!(c.observations.len(), 3);
        assert!(c.nominal_total_return.mean_modeled_minus_observed.abs() < 1e-15);
        assert!((c.nominal_total_return.difference_rmse - (0.0002_f64 / 3.).sqrt()).abs() < 1e-15);
        assert!((c.observations[0].modeled_minus_observed - 0.01).abs() < 1e-15);
        let json = serde_json::to_value(c).unwrap();
        assert!(json.get("total_cash_per_opening_dollar").is_none());
        assert!(json.get("calibration_validated").is_none());
    }
    #[test]
    fn rejects_missing_duplicate_unordered_and_invalid_months() {
        let o = rows(&[0.01, 0.02, 0.03]);
        let check = |m: &[ReinvestedMonth]| compare_reinvested(&o, m, o[0].month, o[2].month);
        assert!(matches!(
            check(&[o[0], o[2]]),
            Err(ComparisonError::Missing(_))
        ));
        assert!(matches!(
            check(&[o[0], o[0], o[2]]),
            Err(ComparisonError::Calendar)
        ));
        assert!(matches!(
            check(&[o[1], o[0], o[2]]),
            Err(ComparisonError::Calendar)
        ));
        for bad in [-1., -2., f64::NAN, f64::INFINITY] {
            let mut m = o.clone();
            m[1].nominal_total_return = bad;
            assert!(matches!(check(&m), Err(ComparisonError::Value)));
        }
        assert!(matches!(
            compare_reinvested(&o, &o, o[0].month, o[0].month),
            Err(ComparisonError::Window)
        ));
    }
}
