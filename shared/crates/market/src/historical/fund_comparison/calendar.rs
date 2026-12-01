//! Distribution timing diagnostics, not a fund income or tax-policy calibration.
use super::{ComparisonError, PairedMetrics, compare_income_fund, metrics};
use crate::historical::{bond_ladder::IncomeFundMonth, fund_history::FundMonth};
use domain::YearMonth;
use serde::Serialize;

/// Each period starts with one dollar in each arm. All distributions are
/// reinvested; later cash entitlements therefore reflect the evolving wealth.
/// Observations are dated by ex-date, not payment date or tax reporting year.
#[derive(Debug, Serialize)]
pub struct CalendarCashPeriod {
    pub start: YearMonth,
    pub end: YearMonth,
    pub months: usize,
    pub complete_calendar_year: bool,
    /// Issuer income/ordinary label; not a measurement of net investment income.
    pub observed_ordinary_labeled_cash_per_period_opening_dollar: f64,
    pub observed_capital_labeled_cash_per_period_opening_dollar: f64,
    pub observed_total_cash_per_period_opening_dollar: f64,
    pub modeled_cash_per_period_opening_dollar: f64,
    pub observed_compound_return: f64,
    pub modeled_compound_return: f64,
}

#[derive(Debug, Serialize)]
pub struct CalendarCashComparison {
    pub start: YearMonth,
    pub end: YearMonth,
    pub monthly_ordinary_labeled_cash_versus_modeled: PairedMetrics,
    pub periods: Vec<CalendarCashPeriod>,
    pub complete_calendar_years: usize,
    /// None if the requested window contains no complete calendar year.
    pub complete_year_total_cash_versus_modeled: Option<PairedMetrics>,
    pub complete_year_ordinary_labeled_cash_versus_modeled: Option<PairedMetrics>,
}

/// Uses the same strict date/value admission as the monthly comparison. Keeps
/// every requested month, reports partial years without annualizing them, and
/// excludes only those explicitly labeled partial periods from full-year metrics.
/// Annual aggregation can reveal payout timing; it does not identify earned
/// income, certify distribution character, or establish a calibration verdict.
pub fn compare_income_fund_calendar_cash(
    observed: &[FundMonth],
    modeled: &[IncomeFundMonth],
    start: YearMonth,
    end: YearMonth,
) -> Result<CalendarCashComparison, ComparisonError> {
    compare_income_fund(observed, modeled, start, end)?;
    let rows = observed
        .iter()
        .filter(|r| r.month >= start && r.month <= end)
        .zip(
            modeled
                .iter()
                .filter(|r| r.month >= start && r.month <= end),
        )
        .collect::<Vec<_>>();
    let monthly = rows
        .iter()
        .map(|(o, m)| (o.distribution_yield, m.distribution_yield))
        .collect::<Vec<_>>();
    let mut periods = Vec::new();
    for year in start.year()..=end.year() {
        let year_rows = rows
            .iter()
            .filter(|(o, _)| o.month.year() == year)
            .collect::<Vec<_>>();
        // Strict monthly admission above guarantees a nonempty contiguous group.
        let first = year_rows[0].0.month;
        let last = year_rows[year_rows.len() - 1].0.month;
        let (mut observed_wealth, mut modeled_wealth) = (1., 1.);
        let (mut ordinary, mut capital, mut modeled_cash) = (0., 0., 0.);
        for (o, m) in &year_rows {
            ordinary += observed_wealth * o.distribution_yield;
            capital += observed_wealth * o.capital_gain_distribution_yield;
            modeled_cash += modeled_wealth * m.distribution_yield;
            observed_wealth *= 1. + o.nominal_total_return;
            modeled_wealth *= 1. + m.nominal_total_return;
        }
        let total = ordinary + capital;
        if [
            ordinary,
            capital,
            total,
            modeled_cash,
            observed_wealth,
            modeled_wealth,
        ]
        .iter()
        .any(|v| !v.is_finite())
        {
            return Err(ComparisonError::Value);
        }
        periods.push(CalendarCashPeriod {
            start: first,
            end: last,
            months: year_rows.len(),
            complete_calendar_year: first.month() == 1 && last.month() == 12,
            observed_ordinary_labeled_cash_per_period_opening_dollar: ordinary,
            observed_capital_labeled_cash_per_period_opening_dollar: capital,
            observed_total_cash_per_period_opening_dollar: total,
            modeled_cash_per_period_opening_dollar: modeled_cash,
            observed_compound_return: observed_wealth - 1.,
            modeled_compound_return: modeled_wealth - 1.,
        });
    }
    let complete = periods
        .iter()
        .filter(|p| p.complete_calendar_year)
        .collect::<Vec<_>>();
    let summarize = |ordinary: bool| {
        if complete.is_empty() {
            return Ok(None);
        }
        metrics(
            &complete
                .iter()
                .map(|p| {
                    (
                        if ordinary {
                            p.observed_ordinary_labeled_cash_per_period_opening_dollar
                        } else {
                            p.observed_total_cash_per_period_opening_dollar
                        },
                        p.modeled_cash_per_period_opening_dollar,
                    )
                })
                .collect::<Vec<_>>(),
        )
        .map(Some)
    };
    Ok(CalendarCashComparison {
        start,
        end,
        monthly_ordinary_labeled_cash_versus_modeled: metrics(&monthly)?,
        complete_calendar_years: complete.len(),
        complete_year_total_cash_versus_modeled: summarize(false)?,
        complete_year_ordinary_labeled_cash_versus_modeled: summarize(true)?,
        periods,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(start: YearMonth, count: usize) -> (Vec<FundMonth>, Vec<IncomeFundMonth>) {
        let mut month = start;
        let o = (0..count)
            .map(|_| {
                let row = FundMonth {
                    month,
                    nominal_total_return: 0.,
                    distribution_yield: 0.01,
                    capital_gain_distribution_yield: 0.,
                    quoted_price_return: -0.01,
                };
                month = month.next();
                row
            })
            .collect::<Vec<_>>();
        let m = o
            .iter()
            .map(|o| IncomeFundMonth {
                month: o.month,
                nominal_total_return: 0.,
                distribution_yield: 0.01,
                ex_distribution_return: -0.01,
                net_investment_income_yield: 0.01,
                economic_realized_gain_yield: 0.,
                initialization_period: false,
            })
            .collect();
        (o, m)
    }

    #[test]
    fn separates_within_year_timing_from_total_cash_and_capital_labels() {
        let start = YearMonth::new(2022, 1).unwrap();
        let (mut o, m) = fixture(start, 12);
        o[0].distribution_yield = 0.;
        o[11].distribution_yield = 0.02;
        o[11].capital_gain_distribution_yield = 0.03;
        let c = compare_income_fund_calendar_cash(&o, &m, start, o[11].month).unwrap();
        assert!(
            c.monthly_ordinary_labeled_cash_versus_modeled
                .difference_rmse
                > 0.004
        );
        assert!(
            c.complete_year_ordinary_labeled_cash_versus_modeled
                .unwrap()
                .difference_rmse
                < 1e-14
        );
        assert!(
            (c.complete_year_total_cash_versus_modeled
                .unwrap()
                .mean_modeled_minus_observed
                + 0.03)
                .abs()
                < 1e-14
        );
        assert_eq!(c.complete_calendar_years, 1);
    }

    #[test]
    fn partial_periods_use_reinvested_wealth_not_sum_of_monthly_yields() {
        let start = YearMonth::new(2022, 11).unwrap();
        let (mut o, mut m) = fixture(start, 2);
        o[0].nominal_total_return = 0.1;
        m[0].nominal_total_return = -0.1;
        let c = compare_income_fund_calendar_cash(&o, &m, start, o[1].month).unwrap();
        assert_eq!(c.complete_calendar_years, 0);
        assert!(c.complete_year_total_cash_versus_modeled.is_none());
        assert!(
            c.complete_year_ordinary_labeled_cash_versus_modeled
                .is_none()
        );
        let p = &c.periods[0];
        assert_eq!(p.months, 2);
        assert!(!p.complete_calendar_year);
        assert!((p.observed_total_cash_per_period_opening_dollar - 0.021).abs() < 1e-14);
        assert!((p.modeled_cash_per_period_opening_dollar - 0.019).abs() < 1e-14);
        assert!((p.observed_compound_return - 0.1).abs() < 1e-14);
    }

    #[test]
    fn retains_boundary_periods_and_resets_opening_dollar_each_year() {
        let start = YearMonth::new(2021, 12).unwrap();
        let (mut o, m) = fixture(start, 15);
        o[0].nominal_total_return = 0.5;
        let c = compare_income_fund_calendar_cash(&o, &m, start, o[14].month).unwrap();
        assert_eq!(
            c.periods.iter().map(|p| p.months).collect::<Vec<_>>(),
            [1, 12, 2]
        );
        assert_eq!(c.complete_calendar_years, 1);
        assert!((c.periods[1].observed_total_cash_per_period_opening_dollar - 0.12).abs() < 1e-14);
        assert_eq!(
            c.periods[2].observed_total_cash_per_period_opening_dollar,
            0.02
        );
    }

    #[test]
    fn uses_strict_shared_admission_without_dropping_bad_rows() {
        let start = YearMonth::new(2022, 1).unwrap();
        let (o, mut m) = fixture(start, 12);
        m[5].initialization_period = true;
        assert_eq!(
            compare_income_fund_calendar_cash(&o, &m, start, o[11].month).unwrap_err(),
            ComparisonError::Missing("2022-06".into())
        );
        m[5].initialization_period = false;
        m[5].distribution_yield = f64::NAN;
        assert_eq!(
            compare_income_fund_calendar_cash(&o, &m, start, o[11].month).unwrap_err(),
            ComparisonError::Value
        );
        m.remove(5);
        assert_eq!(
            compare_income_fund_calendar_cash(&o, &m, start, o[11].month).unwrap_err(),
            ComparisonError::Missing("2022-06".into())
        );
    }
}
