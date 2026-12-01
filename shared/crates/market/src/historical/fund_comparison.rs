//! Descriptive, date-paired checks of a Treasury proxy against an observed fund.
//! No fitting, resampling, tax classification or automatic calibration verdict.
//! Cash accuracy is separate from return accuracy: matching total returns does
//! not establish either a shareholder distribution policy or its tax character.
use super::{
    bond_ladder::{IncomeFundMonth, LadderMonth},
    fund_history::FundMonth,
};
use domain::YearMonth;
use serde::Serialize;
use std::collections::BTreeMap;

mod calendar;
pub use calendar::{CalendarCashComparison, CalendarCashPeriod, compare_income_fund_calendar_cash};
mod reinvested;
pub use reinvested::{ReinvestedComparison, compare_reinvested};
mod reported;
pub use reported::{ReportedPeriod, ReportedPeriodComparison, compare_reported_periods};

#[derive(Debug, thiserror::Error, PartialEq)]
pub enum ComparisonError {
    #[error("comparison needs at least two explicitly selected consecutive months")]
    Window,
    #[error("history contains duplicate or unordered months")]
    Calendar,
    #[error("comparison is missing a usable observation for {0}")]
    Missing(String),
    #[error("comparison contains invalid or nonfinite return/cash values")]
    Value,
}

/// Fractions per observation, not percentage points or annualized risk estimates.
/// The enclosing comparison identifies monthly versus complete-calendar-year rows.
/// Population moments describe this exact historical window; they are not CIs.
#[derive(Debug, Serialize)]
pub struct PairedMetrics {
    pub observed_mean: f64,
    pub modeled_mean: f64,
    pub mean_modeled_minus_observed: f64,
    pub difference_rmse: f64,
    pub difference_standard_deviation: f64,
    /// Undefined when either series is constant.
    pub correlation: Option<f64>,
}

#[derive(Debug, Serialize)]
pub struct Comparison {
    pub start: YearMonth,
    pub end: YearMonth,
    pub months: usize,
    pub nominal_total_return: PairedMetrics,
    /// Combined ordinary + capital cash in the observations. The ladder's cash
    /// follows the declared proxy cash policy. This does NOT equate their character.
    pub total_cash_per_opening_dollar: PairedMetrics,
    pub observed_compound_return: f64,
    pub modeled_compound_return: f64,
    /// Keep the observed capital component visible, even for an all-coupon proxy.
    pub observed_mean_capital_cash_per_opening_dollar: f64,
}

/// Descriptive paired moments. Callers must establish dates and common units;
/// this does not annualize, fit a model, or estimate household consequences.
pub fn metrics(pairs: &[(f64, f64)]) -> Result<PairedMetrics, ComparisonError> {
    let n = pairs.len() as f64;
    let observed_mean = pairs.iter().map(|(o, _)| o).sum::<f64>() / n;
    let modeled_mean = pairs.iter().map(|(_, m)| m).sum::<f64>() / n;
    let bias = pairs.iter().map(|(o, m)| m - o).sum::<f64>() / n;
    let variance_o = pairs
        .iter()
        .map(|(o, _)| (o - observed_mean).powi(2))
        .sum::<f64>()
        / n;
    let variance_m = pairs
        .iter()
        .map(|(_, m)| (m - modeled_mean).powi(2))
        .sum::<f64>()
        / n;
    let covariance = pairs
        .iter()
        .map(|(o, m)| (o - observed_mean) * (m - modeled_mean))
        .sum::<f64>()
        / n;
    let rmse = (pairs.iter().map(|(o, m)| (m - o).powi(2)).sum::<f64>() / n).sqrt();
    let sd = (pairs
        .iter()
        .map(|(o, m)| (m - o - bias).powi(2))
        .sum::<f64>()
        / n)
        .sqrt();
    if [
        observed_mean,
        modeled_mean,
        bias,
        variance_o,
        variance_m,
        covariance,
        rmse,
        sd,
    ]
    .iter()
    .any(|v| !v.is_finite())
    {
        return Err(ComparisonError::Value);
    }
    let correlation = if variance_o > 0. && variance_m > 0. {
        let r = covariance / variance_o.sqrt() / variance_m.sqrt();
        if !r.is_finite() {
            return Err(ComparisonError::Value);
        }
        Some(r.clamp(-1., 1.))
    } else {
        None
    };
    Ok(PairedMetrics {
        observed_mean,
        modeled_mean,
        mean_modeled_minus_observed: bias,
        difference_rmse: rmse,
        difference_standard_deviation: sd,
        correlation,
    })
}

/// Evaluate a declared window without selecting a convenient overlap or dropping
/// failed months. Initializing ladder rows cannot enter the comparison. Callers
/// retain source identities and distinguish fitting windows from later checks.
pub fn compare_ladder(
    observed: &[FundMonth],
    modeled: &[LadderMonth],
    start: YearMonth,
    end: YearMonth,
) -> Result<Comparison, ComparisonError> {
    let rows = modeled
        .iter()
        .map(|r| ModelMonth {
            month: r.month,
            nominal_total_return: r.nominal_total_return,
            distribution_yield: r.distribution_yield,
            initialization_period: r.initialization_period,
        })
        .collect::<Vec<_>>();
    compare_rows(observed, &rows, start, end)
}

pub fn compare_income_fund(
    observed: &[FundMonth],
    modeled: &[IncomeFundMonth],
    start: YearMonth,
    end: YearMonth,
) -> Result<Comparison, ComparisonError> {
    let rows = modeled
        .iter()
        .map(|r| ModelMonth {
            month: r.month,
            nominal_total_return: r.nominal_total_return,
            distribution_yield: r.distribution_yield,
            initialization_period: r.initialization_period,
        })
        .collect::<Vec<_>>();
    compare_rows(observed, &rows, start, end)
}

struct ModelMonth {
    month: YearMonth,
    nominal_total_return: f64,
    distribution_yield: f64,
    initialization_period: bool,
}

fn compare_rows(
    observed: &[FundMonth],
    modeled: &[ModelMonth],
    start: YearMonth,
    end: YearMonth,
) -> Result<Comparison, ComparisonError> {
    if start >= end {
        return Err(ComparisonError::Window);
    }
    if observed.windows(2).any(|p| p[0].month >= p[1].month)
        || modeled.windows(2).any(|p| p[0].month >= p[1].month)
    {
        return Err(ComparisonError::Calendar);
    }
    let observations = observed
        .iter()
        .map(|r| (r.month, r))
        .collect::<BTreeMap<_, _>>();
    let model = modeled
        .iter()
        .map(|r| (r.month, r))
        .collect::<BTreeMap<_, _>>();
    let mut returns = Vec::new();
    let mut cash = Vec::new();
    let mut capital = 0.;
    let (mut observed_log, mut modeled_log) = (0., 0.);
    let mut month = start;
    loop {
        let o = observations
            .get(&month)
            .ok_or_else(|| ComparisonError::Missing(month.as_string()))?;
        let m = model
            .get(&month)
            .filter(|m| !m.initialization_period)
            .ok_or_else(|| ComparisonError::Missing(month.as_string()))?;
        let oc = o.distribution_yield + o.capital_gain_distribution_yield;
        if [o.nominal_total_return, m.nominal_total_return]
            .iter()
            .any(|r| !r.is_finite() || *r <= -1.)
            || [
                o.distribution_yield,
                o.capital_gain_distribution_yield,
                oc,
                m.distribution_yield,
            ]
            .iter()
            .any(|r| !r.is_finite() || *r < 0.)
            || oc >= 1. + o.nominal_total_return
            || m.distribution_yield >= 1. + m.nominal_total_return
        {
            return Err(ComparisonError::Value);
        }
        returns.push((o.nominal_total_return, m.nominal_total_return));
        cash.push((oc, m.distribution_yield));
        capital += o.capital_gain_distribution_yield;
        observed_log += o.nominal_total_return.ln_1p();
        modeled_log += m.nominal_total_return.ln_1p();
        if month == end {
            break;
        }
        month = month.next();
    }
    let observed_compound_return = observed_log.exp_m1();
    let modeled_compound_return = modeled_log.exp_m1();
    if !observed_compound_return.is_finite()
        || !modeled_compound_return.is_finite()
        || !capital.is_finite()
    {
        return Err(ComparisonError::Value);
    }
    Ok(Comparison {
        start,
        end,
        months: returns.len(),
        nominal_total_return: metrics(&returns)?,
        total_cash_per_opening_dollar: metrics(&cash)?,
        observed_compound_return,
        modeled_compound_return,
        observed_mean_capital_cash_per_opening_dollar: capital / returns.len() as f64,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn month(n: u32) -> YearMonth {
        YearMonth::new(2022, n).unwrap()
    }
    fn fixture() -> (Vec<FundMonth>, Vec<LadderMonth>) {
        let observed = [0.1, -0.1, 0.05]
            .iter()
            .enumerate()
            .map(|(i, r)| FundMonth {
                month: month(i as u32 + 1),
                nominal_total_return: *r,
                distribution_yield: 0.01,
                capital_gain_distribution_yield: 0.02,
                quoted_price_return: r - 0.03,
            })
            .collect::<Vec<_>>();
        let modeled = observed
            .iter()
            .map(|o| LadderMonth {
                month: o.month,
                nominal_total_return: o.nominal_total_return + 0.01,
                ex_distribution_return: o.nominal_total_return - 0.01,
                distribution_yield: 0.02,
                gross_coupon_yield: 0.02,
                expense_yield: 0.,
                initialization_period: false,
                accrual: None,
            })
            .collect();
        (observed, modeled)
    }
    #[test]
    fn separates_return_bias_from_cash_error_and_compounds_returns() {
        let (o, m) = fixture();
        let c = compare_ladder(&o, &m, month(1), month(3)).unwrap();
        let r = c.nominal_total_return;
        assert!((r.mean_modeled_minus_observed - 0.01).abs() < 1e-14);
        assert!((r.difference_rmse - 0.01).abs() < 1e-14);
        assert!(r.difference_standard_deviation < 1e-14);
        assert!((r.correlation.unwrap() - 1.).abs() < 1e-14);
        assert!((c.observed_compound_return - (1.1 * 0.9 * 1.05 - 1.)).abs() < 1e-14);
        assert!((c.modeled_compound_return - (1.11 * 0.91 * 1.06 - 1.)).abs() < 1e-14);
        assert!((c.total_cash_per_opening_dollar.mean_modeled_minus_observed + 0.01).abs() < 1e-14);
        assert_eq!(c.total_cash_per_opening_dollar.correlation, None);
        assert_eq!(c.observed_mean_capital_cash_per_opening_dollar, 0.02);
    }
    #[test]
    fn never_silently_narrows_a_window_or_drops_initialization_and_missing_months() {
        let (o, mut m) = fixture();
        m[0].initialization_period = true;
        assert_eq!(
            compare_ladder(&o, &m, month(1), month(3)).unwrap_err(),
            ComparisonError::Missing("2022-01".into())
        );
        assert_eq!(
            compare_ladder(&o, &m, month(2), month(3)).unwrap().months,
            2
        );
        m.remove(1);
        assert_eq!(
            compare_ladder(&o, &m, month(2), month(3)).unwrap_err(),
            ComparisonError::Missing("2022-02".into())
        );
        assert!(compare_ladder(&o, &m, month(3), month(3)).is_err());
    }
    #[test]
    fn rejects_ambiguous_dates_invalid_values_and_overflow() {
        let (mut o, mut m) = fixture();
        m.swap(0, 1);
        assert_eq!(
            compare_ladder(&o, &m, month(1), month(3)).unwrap_err(),
            ComparisonError::Calendar
        );
        m.swap(0, 1);
        o[1].month = o[0].month;
        assert_eq!(
            compare_ladder(&o, &m, month(1), month(3)).unwrap_err(),
            ComparisonError::Calendar
        );
        o[1].month = month(2);
        for bad in [f64::NAN, f64::INFINITY, -1., f64::MAX] {
            o[1].nominal_total_return = bad;
            assert_eq!(
                compare_ladder(&o, &m, month(1), month(3)).unwrap_err(),
                ComparisonError::Value
            );
        }
    }
}
