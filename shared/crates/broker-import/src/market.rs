//! Validate price observations and select marks against broker report dates.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;

use anyhow::{Result, bail, ensure};
use chrono::{Days, NaiveDate};
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};

use crate::decimal;

#[derive(Deserialize)]
struct FrozenQuotes {
    symbols: BTreeSet<String>,
    rows: BTreeMap<String, Value>,
    as_of: NaiveDate,
    max_age_days: i64,
    source: String,
}

fn date_prefix(value: &Value) -> Option<NaiveDate> {
    let value = value.as_str()?;
    let prefix: String = value.chars().take(10).collect();
    ["%Y-%m-%d", "%Y%m%d", "%G-W%V-%u"]
        .iter()
        .find_map(|format| NaiveDate::parse_from_str(&prefix, format).ok())
}

fn quote_fields(row: &Value) -> (Option<&Value>, Option<&Value>) {
    if let Some(fields) = row.as_array().filter(|fields| fields.len() == 2) {
        return (fields.first(), fields.get(1));
    }
    (row.get("price"), row.get("as_of"))
}

fn freeze(request: FrozenQuotes) -> Result<Value> {
    let mut quotes = BTreeMap::new();
    let mut problems = Vec::new();
    for symbol in request.symbols {
        let accepted = (|| {
            let (price, day) = request.rows.get(&symbol).map_or((None, None), quote_fields);
            let (Some(price), Some(day)) = (
                price.filter(|value| !value.is_null()),
                day.filter(|value| !value.is_null() && value.as_str() != Some("")),
            ) else {
                bail!("no dated quote supplied");
            };
            let text = price
                .as_str()
                .map_or_else(|| price.to_string(), str::to_owned);
            let price = decimal(&text).map_err(|_| {
                let unsigned = text
                    .trim()
                    .trim_start_matches(['+', '-'])
                    .to_ascii_lowercase();
                if matches!(unsigned.as_str(), "nan" | "snan" | "inf" | "infinity") {
                    anyhow::anyhow!("{symbol} price must be finite")
                } else {
                    anyhow::anyhow!("{symbol} price must be a decimal number")
                }
            })?;
            let day =
                date_prefix(day).ok_or_else(|| anyhow::anyhow!("invalid quote date {day}"))?;
            ensure!(
                price.is_sign_positive() && !price.is_zero(),
                "price must be positive"
            );
            let age = (request.as_of - day).num_days();
            ensure!(
                (0..=request.max_age_days).contains(&age),
                "quote dated {day} is stale or future-dated for {} (limit {} days)",
                request.as_of,
                request.max_age_days
            );
            Ok(json!({"price": price, "as_of": day}))
        })();
        match accepted {
            Ok(quote) => _ = quotes.insert(symbol, quote),
            Err(error) => problems.push(format!("{symbol}: {error}")),
        }
    }
    ensure!(
        problems.is_empty(),
        "Quotes cannot be frozen: {}",
        problems.join("; ")
    );
    Ok(json!({
        "frozen_on": request.as_of,
        "max_age_days": request.max_age_days,
        "source": request.source,
        "quotes": quotes,
    }))
}

#[derive(Deserialize)]
struct Marks {
    symbols: BTreeSet<String>,
    cached: BTreeMap<String, Value>,
    today: NaiveDate,
    export_date: Option<NaiveDate>,
    #[serde(default)]
    prices: BTreeMap<String, String>,
}

impl Marks {
    fn cached_date(&self, symbol: &str) -> Option<&Value> {
        self.cached.get(symbol)?.as_array()?.get(1)
    }

    fn obsolete(&self) -> Vec<&str> {
        let earliest = self
            .today
            .checked_sub_days(Days::new(3))
            .unwrap_or(NaiveDate::MIN);
        let earliest = self.export_date.map_or(earliest, |day| day.max(earliest));
        self.symbols
            .iter()
            .filter_map(|symbol| {
                self.cached.get(symbol)?;
                let valid = self
                    .cached_date(symbol)
                    .and_then(date_prefix)
                    .is_some_and(|day| (earliest..=self.today).contains(&day));
                (!valid).then_some(symbol.as_str())
            })
            .collect()
    }

    fn select(&self) -> Value {
        let mut prices = BTreeMap::new();
        let mut dates = Vec::new();
        let mut warnings = Vec::new();
        for symbol in &self.symbols {
            let dated = self.cached_date(symbol).and_then(date_prefix);
            let usable = dated.is_none_or(|day| {
                day <= self.today && self.export_date.is_none_or(|export| day >= export)
            });
            let price = self
                .prices
                .get(symbol)
                .and_then(|price| decimal(price).ok());
            if let Some(price) = price.filter(|price| usable && *price > Decimal::ZERO) {
                prices.insert(symbol, price);
                if let Some(date) = dated {
                    dates.push(date);
                    continue;
                }
            }
            warnings.push(format!(
                "Quote date unavailable for {symbol}; using an undated cache or export mark."
            ));
        }
        let price_as_of = warnings
            .is_empty()
            .then(|| dates.into_iter().min())
            .flatten();
        json!({"prices": prices, "price_as_of": price_as_of, "warnings": warnings})
    }
}

pub fn read(operation: &str, input: impl Read) -> Result<Value> {
    match operation {
        "freeze" => freeze(serde_json::from_reader(input)?),
        "obsolete-marks" => {
            let request: Marks = serde_json::from_reader(input)?;
            Ok(json!(request.obsolete()))
        }
        "select-marks" => Ok(serde_json::from_reader::<_, Marks>(input)?.select()),
        _ => bail!("Unknown broker market operation {operation}"),
    }
}
