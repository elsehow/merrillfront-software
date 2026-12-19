//! Validate price observations against broker report dates.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;

use anyhow::{Result, bail, ensure};
use chrono::NaiveDate;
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

pub fn read(operation: &str, input: impl Read) -> Result<Value> {
    match operation {
        "freeze" => freeze(serde_json::from_reader(input)?),
        _ => bail!("Unknown broker market operation {operation}"),
    }
}
