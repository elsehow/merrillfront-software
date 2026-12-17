//! Evaluate dated market observations supplied by the brokerage adapter.

use std::collections::BTreeMap;
use std::io::Read;

use anyhow::{Context, Result, bail, ensure};
use chrono::{Datelike, Days, Months, NaiveDate};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::{decimal, flex};

#[derive(Deserialize)]
struct HistoricalValues {
    quantities: Vec<f64>,
    cash: f64,
    as_of: NaiveDate,
    closes: BTreeMap<NaiveDate, Vec<Option<f64>>>,
}

fn historical_values(request: HistoricalValues) -> Result<Value> {
    let targets = [
        ("1w", request.as_of.checked_sub_days(Days::new(7))),
        ("3mo", request.as_of.checked_sub_months(Months::new(3))),
        ("6mo", request.as_of.checked_sub_months(Months::new(6))),
        ("ytd", NaiveDate::from_ymd_opt(request.as_of.year(), 1, 1)),
    ];
    let mut result = BTreeMap::new();
    for (period, target) in targets {
        let Some((_, prices)) = target.and_then(|day| request.closes.range(..=day).next_back())
        else {
            continue;
        };
        ensure!(
            prices.len() == request.quantities.len(),
            "historical close row has the wrong number of symbols"
        );
        let value = request
            .quantities
            .iter()
            .zip(prices)
            .try_fold(request.cash, |total, (quantity, price)| {
                Some(total + quantity * price.as_ref()?)
            });
        if let Some(value) = value.filter(|value| value.is_finite()) {
            let rounded: f64 = format!("{value:.2}").parse()?;
            result.insert(period, rounded);
        }
    }
    Ok(json!(result))
}

type DatedText = BTreeMap<NaiveDate, String>;
type DatedRates = BTreeMap<NaiveDate, Decimal>;

const CAD_PER_USD_MIN: Decimal = Decimal::from_parts(9, 0, 0, false, 1);
const CAD_PER_USD_MAX: Decimal = Decimal::from_parts(18, 0, 0, false, 1);

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum FxReading {
    Rates(DatedRates),
    OutOfBand(String),
}

fn checked_rates(rates: DatedText, source: &str) -> Result<FxReading> {
    let floating_band = f64::try_from(CAD_PER_USD_MIN)?..=f64::try_from(CAD_PER_USD_MAX)?;
    let mut accepted = BTreeMap::new();
    let mut rejected = Vec::new();
    for (date, text) in rates {
        match decimal(&text) {
            Ok(rate) if CAD_PER_USD_MIN < rate && rate < CAD_PER_USD_MAX => {
                accepted.insert(date, rate);
            }
            Ok(_) => rejected.push((date, text)),
            Err(_)
                if text
                    .parse::<f64>()
                    .is_ok_and(|value| !floating_band.contains(&value)) =>
            {
                rejected.push((date, text));
            }
            Err(error) => {
                return Err(error).with_context(|| format!("FX rate on {date} from {source}"));
            }
        }
    }
    if let Some((date, rate)) = rejected.first() {
        return Ok(FxReading::OutOfBand(format!(
            "USD/CAD {rate} on {date} from {source} is outside ({CAD_PER_USD_MIN}, {CAD_PER_USD_MAX}) — {} such date(s). If the source is the cache, delete .fx_cache.json and refetch; if it is yfinance, do not price anything in CAD until it is understood.",
            rejected.len()
        )));
    }
    Ok(FxReading::Rates(accepted))
}

fn nearest_rate<T>(rates: &BTreeMap<NaiveDate, T>, date: NaiveDate) -> Option<&T> {
    rates
        .range(..=date)
        .next_back()
        .or_else(|| rates.first_key_value())
        .map(|(_, rate)| rate)
}

#[derive(Deserialize)]
struct FxQuotes {
    dates: Vec<NaiveDate>,
    closes: Vec<(NaiveDate, String)>,
}

fn fx_quotes(request: FxQuotes) -> Result<Value> {
    let mut available = BTreeMap::new();
    for (date, raw) in request.closes {
        let close: f64 = raw
            .parse()
            .with_context(|| format!("invalid FX close on {date}"))?;
        if close > 0.0 {
            available.insert(date, format!("{:.6}", close.recip()));
        }
    }
    match checked_rates(available, "yfinance CADUSD=X")? {
        FxReading::Rates(rates) => {
            let selected: DatedRates = request
                .dates
                .into_iter()
                .filter_map(|date| nearest_rate(&rates, date).map(|rate| (date, rate.normalize())))
                .collect();
            Ok(json!(FxReading::Rates(selected)))
        }
        rejected => Ok(json!(rejected)),
    }
}

type SplitRows = Vec<(NaiveDate, String)>;

#[derive(Deserialize)]
struct SplitRequest {
    since: NaiveDate,
    observations: BTreeMap<String, SplitRows>,
}

fn splits(request: SplitRequest, factors: bool) -> Result<Value> {
    let mut result = BTreeMap::new();
    for (symbol, rows) in request.observations {
        let mut events = Vec::new();
        for (day, raw) in rows {
            if day > request.since
                && raw
                    .parse::<f64>()
                    .is_ok_and(|rate| rate.is_finite() && rate > 0.0)
            {
                events.push((
                    day,
                    decimal(&raw).with_context(|| format!("split for {symbol} on {day}"))?,
                ));
            }
        }
        let value = if factors {
            let factor = events
                .iter()
                .try_fold(Decimal::ONE, |product, (_, ratio)| {
                    flex::mul(product, *ratio)
                })?;
            json!(factor)
        } else {
            events.sort_unstable();
            json!(events)
        };
        result.insert(symbol, value);
    }
    Ok(json!(result))
}

pub(crate) fn read(operation: &str, input: impl Read) -> Result<Value> {
    match operation {
        "historical-values" => historical_values(serde_json::from_reader(input)?),
        "cached-fx" => Ok(json!(checked_rates(
            serde_json::from_reader(input)?,
            ".fx_cache.json"
        )?)),
        "fx-quotes" => fx_quotes(serde_json::from_reader(input)?),
        "split-factors" => splits(serde_json::from_reader(input)?, true),
        "split-events" => splits(serde_json::from_reader(input)?, false),
        _ => bail!("Unknown broker market operation {operation}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn day(day: u32) -> NaiveDate {
        NaiveDate::from_ymd_opt(2024, 1, day).unwrap()
    }

    #[test]
    fn fx_uses_exact_observation() {
        let rates = BTreeMap::from([(day(2), "first"), (day(5), "second")]);
        assert_eq!(nearest_rate(&rates, day(5)), Some(&"second"));
    }

    #[test]
    fn fx_uses_prior_observation_for_a_gap() {
        let rates = BTreeMap::from([(day(2), "first"), (day(5), "second")]);
        assert_eq!(nearest_rate(&rates, day(3)), Some(&"first"));
    }

    #[test]
    fn fx_uses_earliest_observation_before_first_available_date() {
        let rates = BTreeMap::from([(day(2), "first"), (day(5), "second")]);
        assert_eq!(nearest_rate(&rates, day(1)), Some(&"first"));
    }

    #[test]
    fn fx_returns_no_observation_for_empty_history() {
        assert_eq!(
            nearest_rate(&BTreeMap::<NaiveDate, &str>::new(), day(1)),
            None
        );
    }
}
