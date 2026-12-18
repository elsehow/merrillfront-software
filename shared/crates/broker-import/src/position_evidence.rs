//! Verify currency evidence for legacy broker position exports.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use chrono::NaiveDate;
use rust_decimal::Decimal;
use serde::Deserialize;

use crate::flex::{add, sub};
use crate::{decimal, sha256};

const BASIS_TOLERANCE: Decimal = Decimal::from_parts(2, 0, 0, false, 2);

#[derive(Deserialize)]
struct Evidence {
    positions_sha256: Option<String>,
    statement: Option<String>,
    statement_sha256: Option<String>,
}

fn record_matches(row: &csv::StringRecord, prefix: [&str; 3]) -> bool {
    row.len() >= 3 && row.iter().take(3).eq(prefix)
}

fn add_lot(
    totals: &mut BTreeMap<String, (Decimal, Decimal)>,
    symbol: &str,
    quantity: Decimal,
    basis: Decimal,
) -> Result<()> {
    let slot = totals.entry(symbol.to_owned()).or_default();
    *slot = (add(slot.0, quantity)?, add(slot.1, basis)?);
    Ok(())
}

/// Remove the two position-currency warnings only after a complete reconciliation.
pub(crate) fn apply<'a>(
    evidence_path: &Path,
    positions: &Path,
    positions_bytes: &[u8],
    export_date: Option<NaiveDate>,
    lots: impl IntoIterator<Item = (&'a str, Decimal, Decimal)>,
    warnings: &mut Vec<String>,
) -> Result<()> {
    let evidence = match fs::read(evidence_path) {
        Ok(bytes) => serde_yaml::from_slice::<Option<Evidence>>(&bytes)
            .context("invalid position currency evidence")?,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error).context("reading position currency evidence"),
    };
    let Some(evidence) = evidence else {
        return Ok(());
    };
    if evidence.positions_sha256.as_deref() != Some(&sha256(positions_bytes)) {
        return Ok(());
    }

    let statement = evidence_path
        .parent()
        .context("position evidence has no parent directory")?
        .join(
            evidence
                .statement
                .context("position evidence omits the statement")?,
        );
    let statement = fs::read(&statement).with_context(|| {
        format!(
            "reading position evidence statement {}",
            statement.display()
        )
    })?;
    let digest = evidence
        .statement_sha256
        .context("position evidence omits the statement hash")?;
    ensure!(
        sha256(&statement) == digest,
        "Position currency evidence changed; reconcile the statement again"
    );

    let mut reader = csv::ReaderBuilder::new()
        .has_headers(false)
        .flexible(true)
        .from_reader(statement.as_slice());
    let mut currencies = Vec::new();
    let mut periods = Vec::new();
    let mut stated = BTreeMap::new();
    for row in reader.records() {
        let row = row.context("invalid position evidence statement CSV")?;
        if record_matches(&row, ["Account Information", "Data", "Base Currency"]) {
            currencies.push(row.get(3).unwrap_or_default().to_owned());
        } else if record_matches(&row, ["Statement", "Data", "Period"]) {
            periods.push(row.get(3).unwrap_or_default().to_owned());
        } else if record_matches(&row, ["Open Positions", "Data", "Lot"]) {
            ensure!(
                row.len() == 15 && row.get(3) == Some("Stocks") && row.get(4) == Some("USD"),
                "Unsupported security currency in position evidence"
            );
            add_lot(&mut stated, &row[5], decimal(&row[7])?, decimal(&row[10])?)?;
        }
    }
    ensure!(
        currencies == ["USD"],
        "Position evidence must explicitly identify USD account base"
    );
    ensure!(
        periods.len() == 1
            && export_date.is_some()
            && NaiveDate::parse_from_str(&periods[0], "%B %d, %Y").ok() == export_date,
        "Position evidence report date differs from Flex exports"
    );

    let mut actual = BTreeMap::new();
    for (symbol, quantity, basis) in lots {
        add_lot(&mut actual, symbol, quantity, basis)?;
    }
    let reconciles = !stated.is_empty()
        && stated.len() == actual.len()
        && actual.iter().all(|(symbol, (quantity, basis))| {
            stated
                .get(symbol)
                .is_some_and(|(other_quantity, other_basis)| {
                    quantity == other_quantity
                        && sub(*basis, *other_basis)
                            .is_ok_and(|delta| delta.abs() <= BASIS_TOLERANCE)
                })
        });
    ensure!(
        reconciles,
        "Position evidence does not reconcile quantities and basis for every security"
    );
    let name = positions.file_name().unwrap_or_default().to_string_lossy();
    let currency_warnings = [
        format!("{name}: USD account base currency is unverified; include BaseCurrency."),
        format!("{name}: security/payment currency is unverified; include CurrencyPrimary."),
    ];
    warnings.retain(|warning| !currency_warnings.contains(warning));
    Ok(())
}
