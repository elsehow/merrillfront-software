//! Offline calibration evidence: join observed funds to the native household
//! market's actual calendar. No fitting, independent sampling, pre-inception
//! fill, tax-character inference, or authority to change the live model.
//!
//! stdin: {"VGSH": [DailyFundPrice, ...], "AOA": [DailyFundPrice, ...]}.
//! stdout: provenance and one common-calendar row per overlapping month.
use domain::YearMonth;
use market::historical::fund_history::{
    DailyFundPrice, FundMonth, align_observed, observed_months,
};
use rust_decimal::prelude::ToPrimitive;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use sim::{Column, dated_market::DatedMarket, market_forecast::GlobalForecast};
use std::{collections::BTreeMap, io::Read};

fn common_calendar(
    core: &[YearMonth],
    funds: &BTreeMap<String, Vec<FundMonth>>,
) -> Result<Vec<YearMonth>, String> {
    if funds.is_empty() || core.is_empty() {
        return Err("at least one fund and a core calendar are required".into());
    }
    let start = funds
        .values()
        .map(|rows| rows.first().map(|r| r.month))
        .collect::<Option<Vec<_>>>()
        .ok_or("empty observed fund history")?
        .into_iter()
        .chain(core.first().copied())
        .max()
        .unwrap();
    let end = funds
        .values()
        .map(|rows| rows.last().map(|r| r.month))
        .collect::<Option<Vec<_>>>()
        .ok_or("empty observed fund history")?
        .into_iter()
        .chain(core.last().copied())
        .min()
        .unwrap();
    let calendar: Vec<_> = core
        .iter()
        .copied()
        .filter(|m| *m >= start && *m <= end)
        .collect();
    if calendar.is_empty() {
        return Err("funds and native core have no common observed calendar".into());
    }
    // Validate every interior month, not just the two endpoints. An absent
    // observation must never slide subsequent fund rows onto different dates.
    for rows in funds.values() {
        align_observed(rows, &calendar).map_err(|e| e.to_string())?;
    }
    Ok(calendar)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    let daily: BTreeMap<String, Vec<DailyFundPrice>> = serde_json::from_str(&input)?;
    let funds = daily
        .iter()
        .map(|(name, rows)| Ok((name.clone(), observed_months(rows)?)))
        .collect::<Result<BTreeMap<_, _>, market::historical::fund_history::FundHistoryError>>()?;
    let forecast = GlobalForecast::household();
    let core_calendar = forecast.calendar();
    let calendar = common_calendar(&core_calendar, &funds)?;
    let mut deck = DatedMarket::global(forecast)?.window(calendar[0], *calendar.last().unwrap())?;
    for (name, rows) in &funds {
        deck = deck.with_observed_fund(name, rows)?;
    }
    let columns = deck.columns();
    let series = |symbol: &str| -> Result<Vec<f64>, String> {
        let values = columns
            .iter()
            .find_map(|column| match column {
                Column::Sampled {
                    symbol: name,
                    series,
                } if name.as_str() == symbol => Some(series),
                _ => None,
            })
            .ok_or_else(|| format!("missing native market column {symbol}"))?;
        if values.len() != calendar.len() {
            return Err(format!("{symbol} differs from the native calendar"));
        }
        values
            .iter()
            .map(|v| {
                v.value()
                    .to_f64()
                    .filter(|x| x.is_finite() && *x > -1.)
                    .ok_or_else(|| format!("invalid {symbol}"))
            })
            .collect()
    };
    let stocks = series("SYNTH_STOCKS")?;
    let bills = series("SYNTH_BONDS")?;
    let inflation = series("SYNTH_US_CONTRACT_INFLATION")?;
    let aligned = funds
        .iter()
        .map(|(name, rows)| Ok((name.clone(), align_observed(rows, &calendar)?)))
        .collect::<Result<BTreeMap<_, _>, market::historical::fund_history::FundHistoryError>>()?;
    let fund_returns: BTreeMap<_, _> = funds
        .keys()
        .map(|name| Ok((name.clone(), series(&format!("FUND_{name}_RETURN"))?)))
        .collect::<Result<_, String>>()?;
    let forecasts: BTreeMap<_, _> = funds
        .keys()
        .map(|name| {
            let moments = deck.moments("SYNTH_STOCKS", &format!("FUND_{name}_RETURN"))?;
            Ok((
                name.clone(),
                json!({"core_stocks_real_monthly": moments.stock_monthly,
                    "core_stocks_annual_log_variance": moments.stock_annual_log_variance,
                    "fund_real_monthly": moments.bond_monthly}),
            ))
        })
        .collect::<Result<_, &str>>()?;
    let months: Vec<_> = calendar
        .iter()
        .enumerate()
        .map(|(i, month)| {
            let values: BTreeMap<_, Value> = aligned
                .iter()
                .map(|(name, rows)| {
                    let row = rows[i];
                    (
                        name,
                        json!({"observed": row,
                "real_total_return": fund_returns[name][i]}),
                    )
                })
                .collect();
            json!({"month":month, "core_stocks_real":stocks[i],
            "core_bills_real":bills[i], "us_inflation":inflation[i], "funds":values})
        })
        .collect();
    let coverage: BTreeMap<_, _> = funds
        .iter()
        .map(|(name, rows)| {
            (
                name,
                json!({"observed_start": rows.first().unwrap().month,
            "observed_end":rows.last().unwrap().month, "observed_months":rows.len(),
            "months_outside_common_calendar": rows.len() - calendar.len()}),
            )
        })
        .collect();
    let executable = std::fs::read(std::env::current_exe()?)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "schema_version":1, "role":"observed_overlap_calibration_only",
            "input_sha256":format!("{:x}", Sha256::digest(input.as_bytes())),
            "executable_sha256":format!("{:x}", Sha256::digest(&executable)),
            "forecast":forecast, "core_start":core_calendar.first(), "core_end":core_calendar.last(),
            "dated_deck":deck.receipt(), "same_window_forecast_moments":forecasts,
            "common_start":calendar.first(), "common_end":calendar.last(), "common_months":calendar.len(),
            "coverage":coverage, "tax_character_validated":false,
            "sampled_futures":0, "months":months
        }))?
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn row(month: u32) -> FundMonth {
        FundMonth {
            month: YearMonth::new(2020, month).unwrap(),
            nominal_total_return: 0.,
            distribution_yield: 0.,
            capital_gain_distribution_yield: 0.,
            quoted_price_return: 0.,
        }
    }
    #[test]
    fn intersection_preserves_dates_and_rejects_internal_gaps_and_no_overlap() {
        let core: Vec<_> = (1..=6).map(|m| row(m).month).collect();
        let mut funds = BTreeMap::from([
            ("early".into(), (1..=4).map(row).collect()),
            ("late".into(), (3..=6).map(row).collect()),
        ]);
        assert_eq!(common_calendar(&core, &funds).unwrap(), core[2..4]);
        funds.get_mut("late").unwrap().remove(1);
        assert!(common_calendar(&core, &funds).is_err());
        funds.insert("late".into(), vec![row(5), row(6)]);
        assert!(common_calendar(&core, &funds).is_err());
        assert!(common_calendar(&core, &BTreeMap::new()).is_err());
    }
}
