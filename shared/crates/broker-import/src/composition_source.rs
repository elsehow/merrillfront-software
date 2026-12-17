//! Interpret holdings rows as physical equity weights and preserve excluded-source facts.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use chrono::NaiveDate;
use num_bigint::BigInt;
use serde_json::{Value, json};

use crate::reference::{self, Cell};
use crate::vanguard_evidence::{DisplayDecimal, displayed_dollars};

type Row = BTreeMap<String, Cell>;

fn numeric(cell: &Cell) -> &str {
    match cell {
        Cell::Text(text) | Cell::Numeric { decimal: text } => text,
    }
}

fn present<'a>(row: &'a Row, field: &str) -> Option<&'a Cell> {
    row.get(field).filter(|cell| !numeric(cell).is_empty())
}

fn power(exponent: u32) -> BigInt {
    BigInt::from(10).pow(exponent)
}

impl DisplayDecimal {
    fn scaled(&self, exponent: i32) -> BigInt {
        &self.coefficient * power(self.exponent.abs_diff(exponent))
    }

    fn exact_add(&mut self, value: &Self) {
        let exponent = self.exponent.min(value.exponent);
        self.coefficient = self.scaled(exponent) + value.scaled(exponent);
        self.exponent = exponent;
    }

    fn zero() -> Self {
        Self {
            coefficient: BigInt::ZERO,
            exponent: 0,
            negative_zero: false,
        }
    }
}

fn fraction(cell: &Cell) -> Result<DisplayDecimal> {
    let source = numeric(cell).replace([',', '%'], "");
    ensure!(
        !matches!(
            source
                .trim()
                .trim_start_matches(['+', '-'])
                .to_ascii_lowercase()
                .as_str(),
            "nan" | "snan" | "inf" | "infinity"
        ),
        "Non-finite constituent percentage"
    );
    let mut value = DisplayDecimal::parse(&source).context("Invalid constituent percentage")?;
    if value.coefficient == BigInt::ZERO {
        return Ok(DisplayDecimal::zero());
    }
    value.exponent -= 2;
    while &value.coefficient % 10 == BigInt::ZERO {
        value.coefficient /= 10;
        value.exponent += 1;
    }
    ensure!(
        (-28..=28).contains(&value.exponent)
            && value.coefficient.magnitude() * power(value.exponent.max(0) as u32).magnitude()
                <= ((1_u128 << 96) - 1).into(),
        "Constituent percentage is not exactly representable by the native decimal type"
    );
    Ok(value)
}

fn text<'a>(row: &'a Row, field: &str) -> Result<&'a str> {
    row.get(field)
        .map(|cell| {
            cell.text().with_context(|| {
                format!("Invalid constituent metadata: {field} must be text or null")
            })
        })
        .transpose()
        .map(|value| value.unwrap_or_default())
}

fn metadata(
    row: &Row,
    fields: &[(&str, &str)],
    optional: &[(&str, &str)],
) -> Result<BTreeMap<String, Value>> {
    let mut values = BTreeMap::new();
    for &(key, field) in fields.iter().chain(
        optional
            .iter()
            .filter(|(_, field)| row.contains_key(*field)),
    ) {
        values.insert(key.to_owned(), json!(text(row, field)?));
    }
    Ok(values)
}

#[derive(Default)]
struct Composition {
    rows: Vec<BTreeMap<String, Value>>,
    categories: BTreeMap<String, Value>,
    market_values: Vec<BTreeMap<String, Value>>,
    weights: Vec<DisplayDecimal>,
    missing: usize,
    zero: usize,
}

impl Composition {
    fn add(&mut self, mut metadata: BTreeMap<String, Value>, weight: Option<&Cell>) -> Result<()> {
        let Some(weight) = weight else {
            self.missing += 1;
            return Ok(());
        };
        let value = fraction(weight)?;
        ensure!(
            value.coefficient >= BigInt::ZERO,
            "Missing or negative equity holdings"
        );
        if value.coefficient == BigInt::ZERO {
            self.zero += 1;
            return Ok(());
        }
        let receipt = value.receipt_text();
        metadata.insert("weight".into(), json!(receipt.parse::<f64>()?));
        metadata.insert("weight_decimal".into(), json!(receipt));
        self.rows.push(metadata);
        self.weights.push(value);
        Ok(())
    }

    fn category<'a>(
        &mut self,
        name: String,
        rows: impl IntoIterator<Item = &'a Row>,
        field: &str,
    ) -> Result<()> {
        let mut total = DisplayDecimal::zero();
        let (mut count, mut missing) = (0, 0);
        for row in rows {
            count += 1;
            if let Some(cell) = present(row, field) {
                total.exact_add(&fraction(cell)?);
            } else {
                missing += 1;
            }
        }
        self.categories.insert(
            name,
            json!({
                "reported_weight": total.receipt_text(), "rows": count, "unweighted_rows": missing
            }),
        );
        Ok(())
    }

    fn finish(self, day: NaiveDate, vanguard: bool) -> Result<Value> {
        ensure!(!self.rows.is_empty(), "Missing or negative equity holdings");
        let mut total = DisplayDecimal::zero();
        for weight in &self.weights {
            total.exact_add(weight);
        }
        ensure!(
            total.coefficient <= power(total.exponent.unsigned_abs()),
            "Published equity weights exceed 100%; signed exposure/financing is unsupported"
        );
        let weight = total.receipt_text();
        let mut result = json!({
            "as_of": day, "rows": self.rows, "published_weight": weight.parse::<f64>()?,
            "coverage": {"published_equity_weight": weight, "unweighted_equity_rows": self.missing,
                "zero_weight_equity_rows": self.zero, "reported_categories": self.categories},
        });
        if vanguard {
            result["reported_stock_values"] = json!({
                "basis": "provider_reported_common_market_value_units", "rows": self.market_values,
            });
        }
        Ok(result)
    }
}

fn market_value(row: &Row, displayed: bool, metadata: &mut BTreeMap<String, Value>) -> Result<()> {
    let mut value = present(row, "marketValue")
        .map(|cell| DisplayDecimal::parse(numeric(cell)))
        .transpose()
        .context("Invalid reported equity market value")?;
    if let Some(cell) = displayed
        .then(|| present(row, "marketValueBaseCurrency"))
        .flatten()
    {
        let source = cell
            .text()
            .context("Invalid displayed equity market value")?;
        let (amount, display) =
            displayed_dollars(source).context("Invalid displayed equity market value")?;
        if let Some(value) = &value {
            let exponent = value.exponent.min(amount.exponent);
            ensure!(
                value.scaled(exponent) == amount.scaled(exponent),
                "Conflicting equity market value fields"
            );
        }
        value = Some(amount);
        metadata.insert(
            "reported_value_display".into(),
            json!({
                "source_field": "marketValueBaseCurrency", "source_text": display.source_text,
                "quantum": display.display_quantum,
            }),
        );
    }
    if let Some(amount) = &value {
        let exponent = amount.exponent.min(15);
        ensure!(
            amount.coefficient >= BigInt::ZERO
                && amount.scaled(exponent) <= power(15_i32.abs_diff(exponent)),
            "Invalid reported equity market value"
        );
    }
    metadata.insert(
        "market_value_decimal".into(),
        json!(value.map(|amount| amount.receipt_text())),
    );
    Ok(())
}

fn vanguard(raw: &[u8]) -> Result<Value> {
    let source = reference::vanguard(raw).context("Malformed composition payload")?;
    let (name, percentage) = match source.layout {
        "holdingDetails" => ("securityLongDescription", "marketValuePercentage"),
        "stockPage" => ("longName", "percentWeight"),
        _ => ("holdingName", "percentOfFunds"),
    };
    let optional = [
        ("isin", "isin"),
        ("figi", "figi"),
        ("exchange", "exchange"),
        ("currency", "currency"),
    ];
    let optional = if source.layout == "stockPage" {
        &optional[..1]
    } else {
        &optional[..]
    };
    let mut result = Composition::default();
    for row in &source.equity {
        ensure!(row.contains_key(name), "Missing constituent name");
        let meta = metadata(
            row,
            &[
                ("name", name),
                ("ticker", "ticker"),
                ("cusip", "cusip"),
                ("sedol", "sedol"),
                ("country", "country"),
            ],
            optional,
        )?;
        let mut values = meta.clone();
        market_value(row, source.layout == "holdingDetails", &mut values)?;
        result.market_values.push(values);
        result.add(meta, present(row, percentage))?;
    }
    for (name, rows) in &source.categories {
        result.category((*name).into(), rows, percentage)?;
    }
    result.finish(source.as_of, true)
}

fn country(location: &str) -> &str {
    const COUNTRIES: &str = concat!(
        "US:United States|CA:Canada|GB:United Kingdom|NL:Netherlands|CH:Switzerland|",
        "JP:Japan|FR:France|DE:Germany|AU:Australia|KR:Korea (South)|TW:Taiwan|",
        "CN:China|HK:Hong Kong|IN:India|BR:Brazil|ZA:South Africa|MX:Mexico|",
        "SA:Saudi Arabia|AE:United Arab Emirates|QA:Qatar|KW:Kuwait|IL:Israel|",
        "IE:Ireland|SE:Sweden|DK:Denmark|FI:Finland|NO:Norway|IT:Italy|ES:Spain|",
        "PT:Portugal|BE:Belgium|AT:Austria|NZ:New Zealand|SG:Singapore|MY:Malaysia|",
        "ID:Indonesia|TH:Thailand|PH:Philippines|TR:Turkey|PL:Poland|CZ:Czech Republic|",
        "HU:Hungary|GR:Greece|CL:Chile|CO:Colombia|PE:Peru|EG:Egypt|RO:Romania|",
        "IS:Iceland|BM:Bermuda|RU:Russian Federation|PK:Pakistan|VN:Vietnam|KR:South Korea"
    );
    COUNTRIES
        .split('|')
        .filter_map(|entry| entry.split_once(':'))
        .find_map(|(code, name)| (name == location).then_some(code))
        .unwrap_or(location)
}

fn ishares(raw: &[u8]) -> Result<Value> {
    let source = reference::ishares(raw)?;
    let mut result = Composition::default();
    let mut excluded = BTreeMap::<_, Vec<_>>::new();
    for row in &source.records {
        let asset_class = text(row, "Asset Class")?;
        if asset_class != "Equity" {
            if !asset_class.is_empty() {
                excluded.entry(asset_class).or_default().push(row);
            }
            continue;
        }
        let mut meta = metadata(
            row,
            &[
                ("name", "Name"),
                ("ticker", "Ticker"),
                ("cusip", "CUSIP"),
                ("sedol", "SEDOL"),
                ("country", "Location"),
            ],
            &[
                ("figi", "FIGI"),
                ("isin", "ISIN"),
                ("exchange", "Exchange"),
                ("currency", "Market Currency"),
            ],
        )?;
        if matches!(meta["ticker"].as_str(), Some("-" | "--")) {
            meta.insert("ticker".into(), json!(""));
        }
        meta.insert("country".into(), json!(country(text(row, "Location")?)));
        result.add(meta, present(row, "Weight (%)"))?;
    }
    for (name, rows) in excluded {
        result.category(format!("provider:{name}"), rows, "Weight (%)")?;
    }
    result.finish(source.as_of, false)
}

fn schwab(raw: &[u8]) -> Result<Value> {
    let source = reference::schwab(raw)?;
    let mut result = Composition::default();
    let mut excluded = Vec::new();
    for row in &source.records {
        if matches!(
            text(row, "Sector")?,
            "" | "Cash and/or Derivatives" | "Cash" | "N/A"
        ) {
            excluded.push(row);
            continue;
        }
        let primary = text(row, "FIGI")?;
        let alternate = text(row, "BBG FIGI")?;
        ensure!(
            primary.is_empty() || alternate.is_empty() || primary == alternate,
            "Conflicting Schwab FIGI columns"
        );
        let mut meta = metadata(
            row,
            &[
                ("name", "Name"),
                ("ticker", "Symbol"),
                ("country", "Country"),
                ("cusip", "CUSIP"),
                ("sedol", "SEDOL"),
            ],
            &[
                ("isin", "ISIN"),
                ("exchange", "Exchange"),
                ("currency", "Currency"),
            ],
        )?;
        if row.contains_key("FIGI") || row.contains_key("BBG FIGI") {
            meta.insert(
                "figi".into(),
                json!(if primary.is_empty() {
                    alternate
                } else {
                    primary
                }),
            );
        }
        result.add(meta, present(row, "Percent of Assets"))?;
    }
    result.category(
        "provider:Cash and/or Derivatives or unclassified".into(),
        excluded,
        "Percent of Assets",
    )?;
    result.finish(source.as_of, false)
}

pub fn parse(provider: &str, raw: &[u8]) -> Result<Value> {
    match provider {
        "vanguard" => vanguard(raw),
        "ishares" => ishares(raw),
        "schwab" => schwab(raw),
        _ => bail!("Unsupported constituent provider {provider}"),
    }
}

pub(crate) fn exact_total(values: &[String]) -> Result<String> {
    let mut total = DisplayDecimal::zero();
    for value in values {
        total.exact_add(&DisplayDecimal::parse(value)?);
    }
    Ok(total.receipt_text())
}
