//! Observed fund returns for checking a shared-calendar historical model.
//!
//! Prices and cash distributions must use one consistent, split-normalized
//! share basis. Total-return adjusted closes are not prices for this API: using
//! them would count distributions twice. All amounts are nominal USD.
//! Nothing here fills pre-inception dates, samples futures, classifies dividend
//! tax character, or claims that recent observed history is a long-run model.
use chrono::{Datelike, NaiveDate};
use domain::YearMonth;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

mod monthly_index;
pub mod proxy_prefix;
pub use monthly_index::{
    MonthlyIndexError, MonthlyTotalReturnIndex, monthly_reinvested_index_returns,
};

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DailyFundPrice {
    pub date: NaiveDate,
    pub close: f64,
    pub distribution: f64,
    pub capital_gain_distribution: f64,
}

/// Completed monthly nominal USD total return with all income retained inside
/// the investment. This supplies no distribution amount or tax character and
/// is usable only under an explicitly deferred, reinvesting account contract.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ReinvestedMonth {
    pub month: YearMonth,
    pub nominal_total_return: f64,
}

/// A nominal USD total-return index, including distributions already
/// reinvested. Its arbitrary level is not a tradable share price or tax basis.
/// Keeping this separate from DailyFundPrice prevents adding cash twice.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DailyTotalReturnIndex {
    pub date: NaiveDate,
    pub value: f64,
}

/// Admit only completed months on the same calendar/coverage rules as observed
/// prices. Reuse the native aggregation, then discard price/cash fields: absent
/// distribution information is not an assertion that taxable income was zero.
pub fn reinvested_index_months(
    rows: &[DailyTotalReturnIndex],
) -> Result<Vec<ReinvestedMonth>, FundHistoryError> {
    let levels = rows
        .iter()
        .map(|row| DailyFundPrice {
            date: row.date,
            close: row.value,
            distribution: 0.,
            capital_gain_distribution: 0.,
        })
        .collect::<Vec<_>>();
    Ok(observed_months(&levels)?
        .into_iter()
        .map(|row| ReinvestedMonth {
            month: row.month,
            nominal_total_return: row.nominal_total_return,
        })
        .collect())
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct FundMonth {
    pub month: YearMonth,
    /// Includes distributions reinvested at the observed ex-date close.
    pub nominal_total_return: f64,
    /// Ex-date distribution entitlements per opening dollar, including amounts
    /// on units acquired by earlier reinvestments in that month. This is the
    /// historical reinvestment convention, not a payment-date cash ledger.
    /// Tax character is unresolved; a distribution is not necessarily interest.
    pub distribution_yield: f64,
    pub capital_gain_distribution_yield: f64,
    /// Closing price / opening price - 1 on the same share basis. This differs
    /// from the ex-income component when reinvested distributions earn returns.
    pub quoted_price_return: f64,
}
impl FundMonth {
    /// Monthly total return net of its ex-date distribution components.
    /// A monthly engine reinvesting cash at month end can use this component
    /// without losing intra-month reinvestment returns or adding income twice.
    pub fn ex_distribution_return(self) -> f64 {
        self.nominal_total_return - self.distribution_yield - self.capital_gain_distribution_yield
    }
}

#[derive(Debug, thiserror::Error, PartialEq)]
pub enum FundHistoryError {
    #[error("at least an opening quote and two month boundaries are required")]
    TooShort,
    #[error("nonfinite, nonpositive price, or negative distribution at {0}")]
    InvalidQuote(NaiveDate),
    #[error("fund quotes must be strictly ordered; duplicate or reversed date {0}")]
    Unordered(NaiveDate),
    #[error("unverified gap between fund quotes {0} and {1}")]
    QuoteGap(NaiveDate, NaiveDate),
    #[error("fund observation is missing for core calendar month {0}")]
    MissingMonth(String),
    #[error("core calendar must be nonempty, ordered and contiguous")]
    InvalidCalendar,
    #[error("observed fund history contains a duplicate month")]
    DuplicateMonth,
}

fn month(date: NaiveDate) -> YearMonth {
    YearMonth::new(date.year(), date.month()).expect("valid observed date")
}

/// Aggregate observed daily prices without using adjusted closes. Exclude both
/// the initial (potentially partial) month and the final month; seeing the next
/// month's quote establishes the completed boundary. No incomplete current
/// month can silently become a full bootstrap observation.
pub fn observed_months(rows: &[DailyFundPrice]) -> Result<Vec<FundMonth>, FundHistoryError> {
    let first = rows.first().ok_or(FundHistoryError::TooShort)?;
    let last = rows.last().unwrap();
    if month(first.date).next() >= month(last.date) {
        return Err(FundHistoryError::TooShort);
    }
    for row in rows {
        if !row.close.is_finite()
            || row.close <= 0.
            || !row.distribution.is_finite()
            || row.distribution < 0.
            || !row.capital_gain_distribution.is_finite()
            || row.capital_gain_distribution < 0.
        {
            return Err(FundHistoryError::InvalidQuote(row.date));
        }
    }
    for pair in rows.windows(2) {
        if pair[1].date <= pair[0].date {
            return Err(FundHistoryError::Unordered(pair[1].date));
        }
        // Do not silently bridge missing data. This is a quote-coverage guard,
        // not an exchange holiday calendar; longer closures require review.
        if (pair[1].date - pair[0].date).num_days() > 7 {
            return Err(FundHistoryError::QuoteGap(pair[0].date, pair[1].date));
        }
    }
    let mut result = Vec::new();
    let mut active = month(first.date);
    let mut opening = first.close;
    let mut prior_close = first.close;
    let mut units = 1.;
    let mut distribution = 0.;
    let mut capital_gain = 0.;
    for row in rows {
        let current = month(row.date);
        if current != active {
            if active != month(first.date) {
                let observation = FundMonth {
                    month: active,
                    nominal_total_return: units * prior_close / opening - 1.,
                    distribution_yield: distribution / opening,
                    capital_gain_distribution_yield: capital_gain / opening,
                    quoted_price_return: prior_close / opening - 1.,
                };
                if !observation.nominal_total_return.is_finite()
                    || observation.nominal_total_return <= -1.
                    || !observation.distribution_yield.is_finite()
                    || !observation.capital_gain_distribution_yield.is_finite()
                {
                    return Err(FundHistoryError::InvalidQuote(row.date));
                }
                result.push(observation);
            }
            active = current;
            opening = prior_close;
            units = 1.;
            distribution = 0.;
            capital_gain = 0.;
        }
        distribution += units * row.distribution;
        capital_gain += units * row.capital_gain_distribution;
        units *= 1. + (row.distribution + row.capital_gain_distribution) / row.close;
        prior_close = row.close;
    }
    if result.is_empty() {
        return Err(FundHistoryError::TooShort);
    }
    Ok(result)
}

/// Join by actual month, never by position, forward fill, or an independent
/// draw stream. Callers must explicitly choose a common observed window or
/// supply a separately identified historical proxy for uncovered dates.
pub fn align_observed(
    observations: &[FundMonth],
    calendar: &[YearMonth],
) -> Result<Vec<FundMonth>, FundHistoryError> {
    if calendar.is_empty() || calendar.windows(2).any(|p| p[0].next() != p[1]) {
        return Err(FundHistoryError::InvalidCalendar);
    }
    let indexed = observations
        .iter()
        .map(|o| (o.month, *o))
        .collect::<BTreeMap<_, _>>();
    if indexed.len() != observations.len() {
        return Err(FundHistoryError::DuplicateMonth);
    }
    calendar
        .iter()
        .map(|m| {
            indexed
                .get(m)
                .copied()
                .ok_or_else(|| FundHistoryError::MissingMonth(m.as_string()))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture() -> Vec<DailyFundPrice> {
        let start = NaiveDate::from_ymd_opt(2026, 1, 30).unwrap();
        (0..=32)
            .map(|d| DailyFundPrice {
                date: start + chrono::Duration::days(d),
                close: 100.,
                distribution: 0.,
                capital_gain_distribution: 0.,
            })
            .collect()
    }
    #[test]
    fn total_return_index_has_no_cash_channels_and_is_invariant_to_level_scale() {
        let make = |scale| {
            fixture()
                .into_iter()
                .map(|r| DailyTotalReturnIndex {
                    date: r.date,
                    value: if r.date.month() == 1 { 100. } else { 121. } * scale,
                })
                .collect::<Vec<_>>()
        };
        for scale in [0.01, 1., 100.] {
            let months = reinvested_index_months(&make(scale)).unwrap();
            assert_eq!(months.len(), 1);
            assert_eq!(months[0].month, YearMonth::new(2026, 2).unwrap());
            assert!((months[0].nominal_total_return - 0.21).abs() < 1e-12);
            let fields = serde_json::to_value(months[0]).unwrap();
            assert_eq!(fields.as_object().unwrap().len(), 2);
        }
        assert!(
            serde_json::from_value::<DailyTotalReturnIndex>(serde_json::json!({
                "date":"2026-01-30", "value":100., "distribution":2.
            }))
            .is_err()
        );
    }

    #[test]
    fn total_return_index_rejects_missing_history_and_invalid_levels() {
        let rows = fixture()
            .into_iter()
            .map(|r| DailyTotalReturnIndex {
                date: r.date,
                value: r.close,
            })
            .collect::<Vec<_>>();
        let mut gap = rows.clone();
        gap.drain(5..20);
        assert!(matches!(
            reinvested_index_months(&gap),
            Err(FundHistoryError::QuoteGap(_, _))
        ));
        for value in [0., -1., f64::NAN, f64::INFINITY] {
            let mut invalid = rows.clone();
            invalid[10].value = value;
            assert!(matches!(
                reinvested_index_months(&invalid),
                Err(FundHistoryError::InvalidQuote(_))
            ));
        }
        let mut reversed = rows.clone();
        reversed.swap(10, 11);
        assert!(matches!(
            reinvested_index_months(&reversed),
            Err(FundHistoryError::Unordered(_))
        ));
    }
    #[test]
    fn ex_distribution_price_drop_is_not_an_investment_loss() {
        let mut rows = fixture();
        for row in &mut rows {
            if row.date.month() >= 2 {
                row.close = 98.;
            }
            if row.date == NaiveDate::from_ymd_opt(2026, 2, 1).unwrap() {
                row.distribution = 2.;
            }
        }
        let observed = observed_months(&rows).unwrap();
        assert_eq!(observed.len(), 1);
        let m = observed[0];
        assert!(m.nominal_total_return.abs() < 1e-12);
        assert!((m.quoted_price_return + 0.02).abs() < 1e-12);
        assert!((m.distribution_yield - 0.02).abs() < 1e-12);
        assert!((m.ex_distribution_return() + 0.02).abs() < 1e-12);
    }
    #[test]
    fn distributions_on_reinvested_units_and_capital_distributions_are_distinct() {
        let mut rows = fixture();
        rows.iter_mut()
            .find(|r| r.date.month() == 2 && r.date.day() == 1)
            .unwrap()
            .distribution = 10.;
        rows.iter_mut()
            .find(|r| r.date.month() == 2 && r.date.day() == 2)
            .unwrap()
            .capital_gain_distribution = 10.;
        let m = observed_months(&rows).unwrap()[0];
        assert!((m.nominal_total_return - 0.21).abs() < 1e-12);
        assert!((m.distribution_yield - 0.1).abs() < 1e-12);
        assert!((m.capital_gain_distribution_yield - 0.11).abs() < 1e-12);
        assert!(m.ex_distribution_return().abs() < 1e-12);
    }
    #[test]
    fn monthly_decomposition_retains_growth_on_reinvested_distributions() {
        let mut rows = fixture();
        for row in &mut rows {
            if row.date == NaiveDate::from_ymd_opt(2026, 2, 1).unwrap() {
                row.distribution = 10.;
            }
            if row.date >= NaiveDate::from_ymd_opt(2026, 2, 14).unwrap() {
                row.close = 110.;
            }
        }
        let m = observed_months(&rows).unwrap()[0];
        assert!((m.nominal_total_return - 0.21).abs() < 1e-12);
        assert!((m.distribution_yield - 0.1).abs() < 1e-12);
        assert!((m.quoted_price_return - 0.1).abs() < 1e-12);
        assert!((m.ex_distribution_return() - 0.11).abs() < 1e-12);
    }
    #[test]
    fn incomplete_edges_gaps_and_invalid_quotes_never_enter_the_calendar() {
        let rows = fixture();
        let observed = observed_months(&rows).unwrap();
        assert_eq!(observed[0].month, YearMonth::new(2026, 2).unwrap());
        assert!(align_observed(&observed, &[YearMonth::new(2026, 1).unwrap()]).is_err());
        assert_eq!(
            align_observed(&observed, &[observed[0].month])
                .unwrap()
                .len(),
            1
        );
        let mut changed = rows.clone();
        changed[10].date = changed[9].date;
        assert!(matches!(
            observed_months(&changed),
            Err(FundHistoryError::Unordered(_))
        ));
        let mut changed = rows.clone();
        changed.drain(5..20);
        assert!(matches!(
            observed_months(&changed),
            Err(FundHistoryError::QuoteGap(_, _))
        ));
        for value in [0., -1., f64::NAN, f64::INFINITY] {
            let mut changed = rows.clone();
            changed[10].close = value;
            assert!(matches!(
                observed_months(&changed),
                Err(FundHistoryError::InvalidQuote(_))
            ));
        }
        assert!(observed_months(&rows[..10]).is_err());
    }
}
