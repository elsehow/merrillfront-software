//! Strict native-currency cash facts from the unified report's normalized CSV.
//! The base summary is a reconciliation total, never another holding. No FX
//! rate, historical tax basis or broker interest contract is inferred here.
use domain::{
    currency::{CAD, Currency, USD},
    time::Date,
};
use rust_decimal::Decimal;
use std::{collections::BTreeMap, path::Path};
use thiserror::Error;

mod opening;
pub use opening::{BoundOpening, bind_currencies, bind_usd};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snapshot {
    pub as_of: Date,
    pub usd: Currency<USD>,
    pub cad: Currency<CAD>,
    pub settled_usd: Option<Currency<USD>>,
    pub settled_cad: Option<Currency<CAD>>,
    pub reported_total_usd: Currency<USD>,
    pub cad_to_usd: Decimal,
}

#[derive(Debug, Error)]
pub enum Error {
    #[error("broker cash CSV: {0}")]
    Csv(#[from] csv::Error),
    #[error("broker cash: {0}")]
    Invalid(&'static str),
}

/// Read exact currency units. `as_of` and FX must be bound to the report-end
/// evidence by the caller, rather than substituted from a later quote refresh.
/// Missing/malformed cash is an error, never an implicit zero-dollar balance.
pub fn read(path: &Path, as_of: Date, cad_to_usd: Decimal) -> Result<Snapshot, Error> {
    parse(
        std::fs::File::open(path).map_err(csv::Error::from)?,
        as_of,
        cad_to_usd,
    )
}

pub fn parse(
    input: impl std::io::Read,
    as_of: Date,
    cad_to_usd: Decimal,
) -> Result<Snapshot, Error> {
    use Error::Invalid;
    if cad_to_usd <= Decimal::ZERO {
        return Err(Invalid("report FX must be positive"));
    }
    let mut reader = csv::ReaderBuilder::new()
        .has_headers(false)
        .flexible(true)
        .from_reader(input);
    let mut columns = None;
    let mut rows = BTreeMap::new();
    for record in reader.records() {
        let record = record?;
        let first = record.get(0).unwrap_or("").trim();
        if first == "Symbol" {
            break;
        }
        if first.is_empty() {
            continue;
        }
        if first == "CurrencyPrimary" {
            if columns.is_some() {
                return Err(Invalid("duplicate cash header"));
            }
            let column = |name| {
                record
                    .iter()
                    .position(|value| value == name)
                    .ok_or(Invalid("required cash column is missing"))
            };
            columns = Some((
                column("EndingCash")?,
                column("BaseCurrency")?,
                column("ReportDate")?,
                record.iter().position(|value| value == "SettledCash"),
            ));
            continue;
        }
        let (amount, base, date, settled) = columns.ok_or(Invalid("cash header is missing"))?;
        if !matches!(first, "USD" | "CAD" | "BASE_SUMMARY") {
            return Err(Invalid("unsupported cash currency"));
        }
        if record.get(base) != Some("USD") {
            return Err(Invalid("cash base currency must be USD"));
        }
        let stamp = record.get(date).ok_or(Invalid("cash date is missing"))?;
        let date = chrono::NaiveDate::parse_from_str(stamp, "%Y%m%d")
            .map_err(|_| Invalid("invalid cash report date"))?;
        use chrono::Datelike;
        if Date::from_ymd(date.year(), date.month(), date.day()).ok() != Some(as_of) {
            return Err(Invalid("cash report date differs from source date"));
        }
        let decimal = |value: &str| {
            value
                .parse::<Decimal>()
                .map_err(|_| Invalid("invalid cash amount"))
        };
        let amount = decimal(
            record
                .get(amount)
                .ok_or(Invalid("cash amount is missing"))?,
        )?;
        if amount < Decimal::ZERO {
            return Err(Invalid("negative cash needs an explicit margin liability"));
        }
        let settled = settled
            .and_then(|i| record.get(i))
            .filter(|v| !v.is_empty())
            .map(decimal)
            .transpose()?;
        if rows.insert(first.to_owned(), (amount, settled)).is_some() {
            return Err(Invalid("duplicate cash currency"));
        }
    }
    let (usd, settled_usd) = rows
        .get("USD")
        .copied()
        .ok_or(Invalid("USD cash is missing"))?;
    let (cad, settled_cad) = rows.get("CAD").copied().unwrap_or((Decimal::ZERO, None));
    let total = rows
        .get("BASE_SUMMARY")
        .ok_or(Invalid("base cash summary is missing"))?
        .0;
    let reconciled = cad
        .checked_mul(cad_to_usd)
        .and_then(|cad| usd.checked_add(cad))
        .ok_or(Invalid("cash valuation overflow"))?;
    let difference = reconciled
        .checked_sub(total)
        .ok_or(Invalid("cash reconciliation overflow"))?;
    if difference.abs() > Decimal::new(1, 2) {
        return Err(Invalid(
            "native cash does not reconcile to the report base summary",
        ));
    }
    Ok(Snapshot {
        as_of,
        usd: Currency::new(usd),
        cad: Currency::new(cad),
        settled_usd: settled_usd.map(Currency::new),
        settled_cad: settled_cad.map(Currency::new),
        reported_total_usd: Currency::new(total),
        cad_to_usd,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const CSV: &str = "CurrencyPrimary,EndingCash,BaseCurrency,ReportDate,SettledCash\nBASE_SUMMARY,2750,USD,20261002,2600\nCAD,1000,USD,20261002,800\nUSD,2000,USD,20261002,2000\nSymbol,Quantity\nABC,30\n";
    fn parse_fixture(raw: &str) -> Result<Snapshot, Error> {
        parse(
            raw.as_bytes(),
            Date::from_ymd(2026, 10, 2).unwrap(),
            Decimal::new(75, 2),
        )
    }

    #[test]
    fn currencies_remain_native_and_summary_is_not_a_second_holding() {
        let snapshot = parse_fixture(CSV).unwrap();
        assert_eq!(snapshot.usd.amount(), Decimal::from(2000));
        assert_eq!(snapshot.cad.amount(), Decimal::from(1000));
        assert_eq!(snapshot.settled_cad.unwrap().amount(), Decimal::from(800));
        assert_eq!(snapshot.reported_total_usd.amount(), Decimal::from(2750));
        let usd_only = CSV
            .replace("2750", "2000")
            .replace("CAD,1000,USD,20261002,800\n", "");
        assert_eq!(
            parse_fixture(&usd_only).unwrap().cad.amount(),
            Decimal::ZERO
        );
    }

    #[test]
    fn incomplete_invalid_or_mixed_snapshot_never_becomes_zero_cash() {
        for raw in [
            String::new(),
            CSV.replace("USD,2000,USD,20261002,2000\n", ""),
            CSV.replace("BASE_SUMMARY,2750,USD,20261002,2600\n", ""),
            CSV.replace("CAD,1000", "CAD,nope"),
            CSV.replace("CAD,1000", "EUR,1000"),
            CSV.replace("CAD,1000", "CAD,-1000"),
            CSV.replace("2750", "2700"),
            CSV.replace("20261002", "20261003"),
            CSV.replace("1000,USD", "1000,CAD"),
            CSV.replace(
                "Symbol,Quantity",
                "USD,2000,USD,20261002,2000\nSymbol,Quantity",
            ),
        ] {
            assert!(parse_fixture(&raw).is_err(), "accepted: {raw}");
        }
        assert!(
            read(
                Path::new("/nonexistent/broker-cash.csv"),
                Date::from_ymd(2026, 10, 2).unwrap(),
                Decimal::ONE
            )
            .is_err()
        );
    }
}
