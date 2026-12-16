//! Normalize and corroborate dated iShares provider observations.

use std::collections::BTreeMap;
use std::io::Read;

use anyhow::{Context, Result, ensure};
use chrono::NaiveDate;
use serde::Serialize;
use serde_json::{Value, json};

use crate::reference::{self, Cell};
use crate::{sealed_json, sha256};

const MAX_SOURCE_BYTES: usize = 32 * 1024 * 1024;
const TEXT: [&str; 6] = [
    "Ticker",
    "Name",
    "Asset Class",
    "Location",
    "Exchange",
    "Currency",
];
const NUMERIC: [&str; 5] = [
    "Market Value",
    "Notional Value",
    "Quantity",
    "Price",
    "FX Rate",
];
const IDENTIFIERS: [&str; 3] = ["CUSIP", "ISIN", "SEDOL"];
const IMPLEMENTATION: &str = concat!(
    include_str!("ishares_evidence.rs"),
    "\0",
    include_str!("reference.rs"),
    "\0",
    include_str!("xml.rs"),
    "\0",
    include_str!("lib.rs"),
);

type Fields = BTreeMap<&'static str, String>;

#[derive(Serialize)]
struct Observation {
    index: usize,
    fields: Fields,
    identifiers: Fields,
}

#[derive(Serialize)]
struct Observations {
    kind: &'static str,
    as_of: NaiveDate,
    fund_name: String,
    source_sha256: String,
    rows: Vec<Observation>,
}

fn text(cell: &Cell) -> &str {
    match cell {
        Cell::Text(text) | Cell::Numeric { decimal: text } => text.trim(),
    }
}

// A source number is an exact observation. Keep significant decimal digits
// even when the value is too precise for a fixed-scale decimal or a float.
fn normalize_number(source: &str) -> Result<String> {
    let source = source.replace([',', '_'], "");
    let source = source.trim();
    let negative = source.starts_with('-');
    let source = source.strip_prefix(['+', '-']).unwrap_or(source);
    let (mantissa, exponent) = match source.split_once(['e', 'E']) {
        Some((mantissa, exponent)) => (
            mantissa,
            exponent
                .parse::<i64>()
                .context("invalid provider decimal exponent")?,
        ),
        None => (source, 0),
    };
    let (whole, fractional) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{whole}{fractional}");
    ensure!(
        !digits.is_empty() && digits.bytes().all(|digit| digit.is_ascii_digit()),
        "missing, invalid or nonfinite provider number"
    );
    let significant = digits.trim_start_matches('0');
    if significant.is_empty() {
        return Ok(if negative { "-0" } else { "0" }.into());
    }
    let leading_zeroes = i64::try_from(digits.len() - significant.len())?;
    let scale = i64::try_from(whole.len())? - leading_zeroes;
    let point = scale
        .checked_add(exponent)
        .context("oversized provider decimal")?;
    let significant = significant.trim_end_matches('0');
    ensure!(
        point <= 16 || (point == 17 && significant == "1"),
        "oversized provider number"
    );
    let mut result = String::new();
    if negative {
        result.push('-');
    }
    if point <= 0 {
        let zeros = usize::try_from(point.unsigned_abs())?;
        ensure!(
            zeros.saturating_add(significant.len()) <= MAX_SOURCE_BYTES - 2,
            "oversized provider decimal"
        );
        result.push_str("0.");
        result.extend(std::iter::repeat_n('0', zeros));
        result.push_str(significant);
    } else {
        let point = usize::try_from(point)?;
        if point >= significant.len() {
            result.push_str(significant);
            result.extend(std::iter::repeat_n('0', point - significant.len()));
        } else {
            result.push_str(&significant[..point]);
            result.push('.');
            result.push_str(&significant[point..]);
        }
    }
    Ok(result)
}

fn observations(raw: &[u8]) -> Result<Observations> {
    let table = reference::ishares(raw)?;
    let fund_name = table
        .fund_name
        .context("explicit unique provider fund name required")?;
    ensure!(!table.records.is_empty(), "invalid provider row count");
    let mut rows = Vec::with_capacity(table.records.len());
    let mut remaining = MAX_SOURCE_BYTES;
    for (index, record) in table.records.iter().enumerate() {
        let mut fields = BTreeMap::new();
        for key in TEXT {
            let item = record
                .get(key)
                .and_then(Cell::text)
                .context("complete textual observation columns required")?
                .trim();
            ensure!(!item.is_empty(), "empty provider observation field");
            fields.insert(key, item.to_owned());
        }
        for key in NUMERIC {
            let item = record
                .get(key)
                .context("complete numeric observation columns required")?;
            let exact = normalize_number(text(item))?;
            remaining = remaining
                .checked_sub(exact.len())
                .context("expanded decimal fields exceed 32 MiB")?;
            fields.insert(key, exact);
        }
        let mut identifiers = BTreeMap::new();
        for key in IDENTIFIERS {
            if let Some(cell) = record.get(key) {
                let item = cell
                    .text()
                    .context("provider identifiers must be text")?
                    .trim();
                if !matches!(item, "" | "-" | "--") {
                    identifiers.insert(key, item.to_owned());
                }
            }
        }
        rows.push(Observation {
            index,
            fields,
            identifiers,
        });
    }
    Ok(Observations {
        kind: "ishares_source_observations",
        as_of: table.as_of,
        fund_name,
        source_sha256: table.source_sha256,
        rows,
    })
}

pub fn read(raw: &[u8]) -> Result<Value> {
    Ok(serde_json::to_value(observations(raw)?)?)
}

/// Inventory dated USD reporting values while preserving observation receipts.
pub fn inventory(raw: &[u8], evaluated_on: &str) -> Result<Value> {
    let source = observations(raw)?;
    let evaluated_on = NaiveDate::parse_from_str(evaluated_on, "%Y-%m-%d")?;
    let age = evaluated_on.signed_duration_since(source.as_of).num_days();
    ensure!(age >= 0, "future source date");
    let mut categories = BTreeMap::new();
    let mut rows = Vec::with_capacity(source.rows.len());
    for row in &source.rows {
        ensure!(
            row.fields["Currency"] == "USD",
            "USD reporting currency required for dollar inventory"
        );
        let metadata: BTreeMap<_, _> = TEXT
            .iter()
            .map(|&field| (field, &row.fields[field]))
            .collect();
        *categories.entry(&row.fields["Asset Class"]).or_insert(0) += 1;
        rows.push(json!({
            "source_row": row.index,
            "metadata": metadata,
            "identifiers": row.identifiers,
            "market_value_usd": row.fields["Market Value"],
            "notional_value_usd": row.fields["Notional Value"],
        }));
    }
    let source_id = sealed_json::seal(serde_json::to_value(&source)?)?;
    sealed_json::seal(json!({
        "kind": "ishares_evidence_inventory",
        "source_id": source_id["content_sha256"],
        "source_sha256": source.source_sha256,
        "as_of": source.as_of,
        "age_days": age,
        "rows": rows,
        "categories": categories,
        "limitations": ["Values use provider pricing, not necessarily accounting NAV.",
            "Zero market value does not imply zero derivative exposure.",
            "Provider identifiers do not establish issuer relationships."],
    }))
}

pub fn bridge(original_raw: &[u8], enriched_raw: &[u8]) -> Result<Value> {
    let original = observations(original_raw)?;
    let enriched = observations(enriched_raw)?;
    ensure!(
        original.as_of == enriched.as_of,
        "same-date evidence required"
    );
    ensure!(
        original.fund_name == enriched.fund_name,
        "same fund required"
    );
    let mut sources = BTreeMap::new();
    let mut candidates = BTreeMap::<_, Vec<_>>::new();
    for row in &original.rows {
        *sources.entry(&row.fields).or_insert(0) += 1;
    }
    for row in &enriched.rows {
        candidates.entry(&row.fields).or_default().push(row);
    }
    let mut rows = Vec::with_capacity(original.rows.len());
    let mut statuses = BTreeMap::new();
    let no_identifiers = BTreeMap::new();
    // Bound the report even when both files repeat an identical observation.
    let mut remaining_links = MAX_SOURCE_BYTES / std::mem::size_of::<Value>();
    for row in &original.rows {
        let matches = candidates.get(&row.fields).map_or(&[][..], Vec::as_slice);
        remaining_links = remaining_links
            .checked_sub(matches.len())
            .context("too many ambiguous evidence pairs")?;
        let mut identifiers = &no_identifiers;
        let status = if sources[&row.fields] > 1 || matches.len() > 1 {
            "ambiguous_observation"
        } else if let [matched] = matches {
            let observed = &matched.identifiers;
            if row
                .identifiers
                .iter()
                .any(|(key, value)| observed.get(key).is_some_and(|other| other != value))
            {
                "identifier_conflict"
            } else if observed.is_empty() {
                "identifiers_absent"
            } else {
                identifiers = observed;
                "corroborated_provider_identifiers"
            }
        } else {
            "no_exact_observation"
        };
        *statuses.entry(status).or_insert(0) += 1;
        rows.push(json!({
            "source_row": row.index,
            "status": status,
            "identifiers": identifiers,
            "evidence_rows": matches.iter().map(|row| row.index).collect::<Vec<_>>(),
        }));
    }
    Ok(json!({
        "kind": "ishares_same_date_bridge",
        "as_of": original.as_of,
        "original_sha256": original.source_sha256,
        "enriched_sha256": enriched.source_sha256,
        "implementation_sha256": sha256(IMPLEMENTATION.as_bytes()),
        "rows": rows,
        "statuses": statuses,
        "verified_issuer_relationships": false,
        "recommendation_eligible": false,
    }))
}

/// The Python adapter streams a big-endian four-byte length and the two exports.
pub fn bridge_stream(input: impl Read) -> Result<Value> {
    let (original, enriched) = reference::read_pair(input)?;
    bridge(&original, &enriched)
}
