//! Normalize issuer and provider fund history source observations.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::sync::LazyLock;

use anyhow::{Context, Result, bail, ensure};
use chrono::{Datelike, Months, NaiveDate};
use regex::Regex;
use serde_json::{Value, json};

use crate::composition_source::exact_total;
use crate::{reference, xml};

fn day(s: &str) -> Result<NaiveDate> {
    Ok(NaiveDate::parse_from_str(s, "%Y-%m-%d")?)
}

fn text<'a>(value: &'a Value, key: &str) -> Result<&'a str> {
    value[key]
        .as_str()
        .with_context(|| format!("Missing or invalid {key}"))
}

fn number(value: &Value, positive: bool) -> Result<f64> {
    value
        .as_f64()
        .filter(|value| value.is_finite() && *value >= 0.0 && (!positive || *value > 0.0))
        .context("Fund source requires finite nonnegative numeric values")
}

fn month(d: NaiveDate) -> NaiveDate {
    d.with_day(1).expect("a calendar month has a first day")
}

fn month_end(day: NaiveDate) -> bool {
    day.succ_opt().is_some_and(|next| next.day() == 1)
}

fn month_text(day: NaiveDate) -> String {
    day.format("%Y-%m").to_string()
}

fn rows<'a>(value: &'a Value, name: &str) -> Result<&'a Vec<Value>> {
    value[name]
        .as_array()
        .with_context(|| format!("Invalid {name} rows"))
}

fn msci(payload: &Value, request: &Value) -> Result<Value> {
    fn compact(value: &str) -> Result<NaiveDate> {
        ensure!(
            value.len() == 8 && value.bytes().all(|b| b.is_ascii_digit()),
            "Require canonical YYYYMMDD source dates"
        );
        Ok(NaiveDate::parse_from_str(value, "%Y%m%d")?)
    }
    let code = text(request, "index_codes")?;
    let variant = text(request, "index_variant")?;
    ensure!(
        request["data_frequency"] == "END_OF_MONTH"
            && request["currency_symbol"] == "USD"
            && matches!(variant, "GRTR" | "NETR")
            && code.len() == 6
            && code.bytes().all(|digit| digit.is_ascii_digit())
            && payload["error_code"].is_null()
            && payload["msci_index_code"] == code
            && payload["index_variant_type"] == variant
            && payload["ISO_currency_symbol"] == "USD",
        "Require matching USD monthly gross or net total-return identity"
    );
    let (start, end) = (
        compact(text(request, "start_date")?)?,
        compact(text(request, "end_date")?)?,
    );
    ensure!(
        start < end && month_end(end),
        "Require an increasing window ending at a completed month boundary"
    );
    let mut levels = Vec::new();
    let mut dates = Vec::new();
    for row in rows(&payload["indexes"], "INDEX_LEVELS")? {
        let stamp = row["calc_date"]
            .as_i64()
            .context("Calculation date must be an integer YYYYMMDD")?;
        let date = compact(&stamp.to_string())?;
        ensure!(
            (start..=end).contains(&date) && dates.last().is_none_or(|last| *last < date),
            "Index dates must be ordered inside the requested window"
        );
        levels.push(json!({"month": month_text(date), "value": number(&row["level_eod"], true)?}));
        dates.push(date);
    }
    ensure!(
        dates.len() >= 2,
        "Monthly index needs at least two observed levels"
    );
    Ok(json!({"levels": levels, "audit": {
        "kind": "issuer_month_end_index_levels_v1", "index_code": code, "variant": variant,
        "currency": "USD", "source_frequency": "END_OF_MONTH", "requested_start": start,
        "requested_end": end, "first_observation": dates.first(), "last_observation": dates.last(),
        "calculation_dates": dates, "missing_requested_prefix": month(dates[0]) > month(start),
        "observations": levels.len(), "returns_computed": false, "distributions_inferred": false,
        "source_completeness_validated": false, "tax_character_validated": false,
        "calibration_validated": false, "recommendation_authority": false,
    }}))
}

fn monthly(performance: &Value, start: &str, end: &str) -> Result<Value> {
    fn bound(value: &str) -> Result<NaiveDate> {
        let parsed = day(&format!("{value}-01"))?;
        ensure!(
            month_text(parsed) == value,
            "Require canonical YYYY-MM fund source bounds"
        );
        Ok(parsed)
    }
    let (mut current, last) = (bound(start)?, bound(end)?);
    ensure!(
        current <= last && performance["isDataAvailable"] == true,
        "Require an increasing window and available issuer data"
    );
    let mut selected = BTreeMap::new();
    for (stamp, row) in performance["monthly"]
        .as_object()
        .context("Missing monthly observations")?
    {
        let date = day(stamp)?;
        if !(current..=last).contains(&month(date)) {
            continue;
        }
        ensure!(
            date.to_string() == *stamp && month_end(date),
            "Issuer monthly return must be dated at calendar month end"
        );
        let value = row["annualizedReturns"]["1MTH"]
            .as_f64()
            .filter(|v| v.is_finite() && *v > -100.0)
            .context("Issuer monthly percent return must be finite and greater than -100")?;
        selected.insert(month(date), value / 100.0);
    }
    let mut months = Vec::new();
    loop {
        let label = month_text(current);
        let value = selected
            .get(&current)
            .with_context(|| format!("Missing issuer monthly return for {label}"))?;
        months.push(json!({"month": label, "nominal_total_return": value}));
        if current == last {
            break;
        }
        current = current
            .checked_add_months(Months::new(1))
            .context("Monthly source dates overflow")?;
    }
    Ok(json!({"months": months, "audit": {
        "kind": "issuer_reported_monthly_returns_v1", "start": start, "end": end,
        "source_field": "monthly[calendar_month_end].annualizedReturns.1MTH",
        "source_unit": "percent_per_month", "output_unit": "fraction_per_month",
        "observations": months.len(), "source_completeness_validated": false,
        "distributions_inferred": false, "tax_character_validated": false,
        "calibration_validated": false, "recommendation_authority": false,
    }}))
}

fn local_day(packet: &Value, stamp: &Value) -> Result<NaiveDate> {
    let stamp = stamp
        .as_i64()
        .context("Fund source timestamps must be integer seconds")?;
    day(text(&packet["local_dates"], &stamp.to_string())?)
}

fn events<'a>(source: &'a Value, key: &str) -> Result<impl Iterator<Item = &'a Value>> {
    let value = &source["events"][key];
    ensure!(
        value.is_null() || value.is_object(),
        "Invalid provider {key} events"
    );
    Ok(value
        .as_object()
        .into_iter()
        .flat_map(|values| values.values()))
}

fn nonempty(value: &Value) -> bool {
    match value {
        Value::Null => false,
        Value::Object(object) => !object.is_empty(),
        Value::Array(values) => !values.is_empty(),
        Value::String(text) => !text.is_empty(),
        Value::Bool(value) => *value,
        Value::Number(value) => value.as_f64() != Some(0.0),
    }
}

struct Daily<'a> {
    packet: &'a Value,
    source: &'a Value,
    symbol: Option<&'a str>,
    start: NaiveDate,
    end: NaiveDate,
    prices: BTreeMap<NaiveDate, Value>,
}

impl<'a> Daily<'a> {
    fn read(packet: &'a Value, explicit_symbol: bool) -> Result<Self> {
        let (start, end) = (day(text(packet, "start")?)?, day(text(packet, "end")?)?);
        ensure!(start < end, "Fund source window must increase");
        let symbol = explicit_symbol
            .then(|| text(packet, "symbol"))
            .transpose()?;
        ensure!(
            symbol.is_none_or(|symbol| !symbol.trim().is_empty()),
            "Require an explicit fund symbol"
        );
        let chart = &packet["chart"]["chart"];
        let results = rows(chart, "result")?;
        ensure!(
            results.len() == 1 && chart["error"].is_null(),
            "Require exactly one successful price history"
        );
        let source = &results[0];
        let meta = &source["meta"];
        ensure!(
            meta["dataGranularity"] == "1d",
            "Require observed daily granularity, not just a daily request"
        );
        ensure!(
            symbol.is_none_or(|symbol| meta["symbol"] == symbol),
            "Price source symbol does not match the requested fund"
        );
        ensure!(
            meta["currency"] == "USD" && !nonempty(&source["events"]["splits"]),
            "Require USD prices on a verified, unsplit share basis"
        );
        let quotes = rows(&source["indicators"], "quote")?;
        ensure!(
            quotes.len() == 1,
            "Require exactly one unadjusted price series"
        );
        let (stamps, closes) = (rows(source, "timestamp")?, rows(&quotes[0], "close")?);
        ensure!(
            stamps.len() == closes.len(),
            "Fund price and date counts differ"
        );
        let mut previous = None;
        let mut prices = BTreeMap::new();
        for (stamp, close) in stamps.iter().zip(closes) {
            let date = local_day(packet, stamp)?;
            ensure!(
                previous.is_none_or(|last| last < date),
                "Fund source quote dates must be strictly increasing"
            );
            previous = Some(date);
            if (start..=end).contains(&date) {
                prices.insert(date, json!({"date": date, "close": number(close, true)?, "distribution": 0.0, "capital_gain_distribution": 0.0}));
            }
        }
        ensure!(!prices.is_empty(), "Fund source window has no prices");
        Ok(Self {
            packet,
            source,
            symbol,
            start,
            end,
            prices,
        })
    }

    fn provider(mut self) -> Result<Value> {
        if let Some(events) = self.source["events"].as_object() {
            ensure!(
                !events.iter().any(|(key, value)| !matches!(
                    key.as_str(),
                    "dividends" | "capitalGains" | "splits"
                ) && nonempty(value)),
                "Unknown provider event category"
            );
        }
        let mut counts = BTreeMap::new();
        for (kind, field) in [
            ("dividends", "distribution"),
            ("capitalGains", "capital_gain_distribution"),
        ] {
            let mut seen = BTreeSet::new();
            for event in events(self.source, kind)? {
                let date = local_day(self.packet, &event["date"])?;
                if !(self.start..=self.end).contains(&date) {
                    continue;
                }
                ensure!(
                    seen.insert(date),
                    "Duplicate provider payout date and category"
                );
                let row = self
                    .prices
                    .get_mut(&date)
                    .context("Provider payout date has no observed price")?;
                row[field] = json!(number(&event["amount"], false)?);
            }
            counts.insert(kind, seen.len());
        }
        Ok(
            json!({"prices": self.prices.values().collect::<Vec<_>>(), "audit": {
                "kind": "provider_daily_fund_observations_v1", "symbol": self.symbol, "currency": "USD",
                "source_frequency": "1d", "start": self.start, "end": self.end,
                "first_observation": self.prices.first_key_value().map(|(day, _)| day),
                "last_observation": self.prices.last_key_value().map(|(day, _)| day),
                "observations": self.prices.len(), "event_counts": counts, "quote_field": "unadjusted_close",
                "distribution_date": "provider_event_date", "adjusted_close_used": false, "returns_computed": false,
                "distributions_inferred": false, "issuer_verified": false, "source_completeness_validated": false,
                "tax_character_validated": false, "calibration_validated": false, "recommendation_authority": false,
            }}),
        )
    }

    fn issuer(mut self, market: bool) -> Result<Value> {
        ensure!(
            !market || self.source["meta"]["instrumentType"] == "ETF",
            "Require an explicitly identified ETF market-price source"
        );
        let date_field = if market {
            "exDividendDate"
        } else {
            "reinvestDate"
        };
        let observed = |key| {
            events(self.source, key)?
                .map(|event| local_day(self.packet, &event["date"]))
                .collect::<Result<BTreeSet<_>>>()
        };
        let provider_income = observed("dividends")?;
        let provider_capital = observed("capitalGains")?;
        let mut seen = BTreeSet::new();
        let mut missing = BTreeMap::new();
        let mut amounts = BTreeMap::<_, Vec<String>>::new();
        let mut source_dates = Vec::new();
        for event in rows(self.packet, "distributions")? {
            let date = day(text(event, date_field)?)?;
            if !(self.start..=self.end).contains(&date) {
                continue;
            }
            let kind = text(event, "typeCode")?;
            let field = match kind {
                "INC" | "CGST" => "distribution",
                "CGLT" => "capital_gain_distribution",
                _ => bail!("Unknown issuer distribution category"),
            };
            ensure!(
                seen.insert((date, kind)),
                "Duplicate issuer distribution record"
            );
            let price = self
                .prices
                .get(&date)
                .context("Issuer distribution date has no observed price")?;
            let nav = number(&event["reinvestPrice"], true)?;
            let close = number(&price["close"], true)?;
            ensure!(
                market || close == nav || close == f64::from(nav as f32),
                "Issuer reinvestment NAV differs from the price source"
            );
            if market {
                let paid = day(text(event, "payableDate")?)
                    .context("ETF payouts require issuer payable and reinvestment dates")?;
                let reinvested = day(text(event, "reinvestDate")?)
                    .context("ETF payouts require issuer payable and reinvestment dates")?;
                ensure!(
                    paid >= date && reinvested >= date,
                    "Issuer payout dates precede ex-dividend entitlement"
                );
                source_dates.push(
                    json!({"ex_date": date, "payable_date": paid, "reinvestment_date": reinvested,
                    "category": kind, "reinvestment_nav": nav, "market_close": close}),
                );
            }
            let amount = number(&event["amount"], false)?;
            amounts
                .entry((date, field))
                .or_default()
                .push(event["amount"].to_string());
            let provider = if kind == "INC" {
                &provider_income
            } else {
                &provider_capital
            };
            if amount > 0.0 && !provider.contains(&date) {
                missing.insert(
                    (date, kind),
                    json!({"date": date, "issuer_category": kind, "amount": amount}),
                );
            }
        }
        ensure!(
            !seen.is_empty(),
            "No issuer distribution evidence in the selected window"
        );
        for ((date, field), values) in amounts {
            let amount = exact_total(&values)?.parse::<f64>()?;
            ensure!(
                amount.is_finite(),
                "Fund source requires finite nonnegative numeric values"
            );
            self.prices.get_mut(&date).expect("verified payout date")[field] = json!(amount);
        }
        Ok(
            json!({"prices": self.prices.values().collect::<Vec<_>>(), "audit": {
                "kind": "issuer_distribution_source_reconciliation_v2",
                "issuer_category_columns": {"INC": "distribution", "CGST": "distribution", "CGLT": "capital_gain_distribution"},
                "start": self.start, "end": self.end, "quote_field": "unadjusted_close",
                "distribution_date": if market { "issuer_ex_dividend_date" } else { "issuer_reinvestment_date" },
                "price_basis": if market { "etf_market_close" } else { "reinvestment_nav_matched" },
                "source_payout_dates": source_dates, "issuer_records": seen.len(),
                "missing_price_provider_payouts": missing.values().collect::<Vec<_>>(),
                "missing_payout_scope": "not_listed_in_supplied_event_arrays; no_claim_about_adjusted_close_adjustments",
                "adjusted_close_used": false, "returns_computed": false, "source_completeness_validated": false,
                "tax_character_validated": false, "calibration_validated": false, "recommendation_authority": false,
            }}),
        )
    }
}

fn performance_cells(raw: &[u8]) -> Result<Vec<Vec<(String, String)>>> {
    static SHEET: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r#"(?s)<ss:Worksheet ss:Name="Performance">.*?</ss:Worksheet>"#).unwrap()
    });
    let text = reference::decode(raw)?;
    ensure!(
        !text.contains("<!DOCTYPE") && !text.contains("<!ENTITY"),
        "Workbook entity declarations are unsupported"
    );
    let mut sheets = SHEET.find_iter(text);
    let sheet = sheets
        .next()
        .context("Unexpected monthly NAV performance layout")?;
    ensure!(
        sheets.next().is_none(),
        "Unexpected monthly NAV performance layout"
    );
    let root = xml::parse(sheet.as_str().as_bytes()).context("Invalid issuer SpreadsheetML")?;
    let table = root.one("ss:Table")?;
    table
        .named("ss:Row")
        .map(|row| {
            row.named("ss:Cell")
                .enumerate()
                .map(|(index, cell)| {
                    ensure!(
                        !cell.attributes.contains_key("ss:Formula")
                            && !cell.attributes.contains_key("ss:MergeAcross")
                            && cell
                                .attributes
                                .get("ss:Index")
                                .is_none_or(|value| *value == (index + 1).to_string()),
                        "Require explicit contiguous issuer data cells"
                    );
                    let data = cell.one("ss:Data")?;
                    ensure!(
                        data.children().next().is_none(),
                        "Require scalar issuer data cells"
                    );
                    let mut text = String::new();
                    data.inner_text(&mut text);
                    Ok((data.get("ss:Type").to_owned(), text))
                })
                .collect()
        })
        .collect()
}

pub fn ishares(raw: &[u8], name: &str, start: &str, end: &str) -> Result<Value> {
    ensure!(
        !name.is_empty(),
        "Require original workbook bytes and an expected fund name"
    );
    let rows = performance_cells(raw)?;
    let string = |value: &str| ("String".to_owned(), value.to_owned());
    ensure!(
        rows.len() >= 6
            && rows[0] == [string(name)]
            && rows[1].is_empty()
            && rows[3].is_empty()
            && rows[2].len() == 2
            && rows[2][0] == string("Fund Inception")
            && rows[2][1].0 == "String"
            && rows[4]
                == [
                    string("Month End Date"),
                    string("Monthly Total (NAV) Return")
                ],
        "Unexpected fund identity or monthly NAV performance layout"
    );
    let inception = NaiveDate::parse_from_str(&rows[2][1].1, "%m/%d/%Y")?;
    let mut missing = Vec::new();
    let mut prior = None;
    let mut observed = BTreeMap::new();
    for row in &rows[5..] {
        ensure!(
            row.len() == 2 && row[0].0 == "String",
            "Require date and monthly percent return"
        );
        let date = NaiveDate::parse_from_str(&row[0].1, "%b %d, %Y")?;
        ensure!(
            date >= inception && prior.is_none_or(|prior| date > prior),
            "Issuer dates precede inception or are not strictly increasing"
        );
        prior = Some(date);
        if row[1] == string("--") {
            missing.push(date);
            continue;
        }
        ensure!(
            row[1].0 == "Number",
            "Require a numeric monthly percent return"
        );
        observed.insert(
            date,
            json!({"annualizedReturns": {"1MTH": row[1].1.parse::<f64>()?}}),
        );
    }
    let mut result = monthly(
        &json!({"isDataAvailable": true, "monthly": observed}),
        start,
        end,
    )?;
    result["audit"]
        .as_object_mut()
        .expect("monthly audit")
        .extend(
            json!({"issuer": "iShares", "fund_name": name,
            "source_field": "Performance!Month End Date / Monthly Total (NAV) Return",
            "fund_inception": inception, "missing_published_dates": missing,
            "source_worksheet": "Performance", "full_workbook_xml_validated": false})
            .as_object()
            .expect("audit fields")
            .clone(),
        );
    Ok(result)
}

pub fn read(operation: &str, input: impl Read) -> Result<Value> {
    let packet: Value = serde_json::from_reader(input)?;
    match operation {
        "msci" => msci(&packet["payload"], &packet["request"]),
        "monthly" => monthly(
            &packet["performance"],
            text(&packet, "start")?,
            text(&packet, "end")?,
        ),
        "provider-daily" => Daily::read(&packet, true)?.provider(),
        "issuer-daily" => Daily::read(&packet, false)?.issuer(false),
        "etf-daily" => Daily::read(&packet, true)?.issuer(true),
        _ => bail!("Unknown fund history operation {operation}"),
    }
}
