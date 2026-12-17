//! Corroborate identifiers using the same-date Vanguard dated holdings exports.

use std::collections::{BTreeMap, HashMap};
use std::sync::LazyLock;

use anyhow::{Context, Result, ensure};
use chrono::NaiveDate;
use num_bigint::{BigInt, BigUint};
use regex::Regex;
use serde::Serialize;
use serde_json::{Value, json};

use crate::reference::{Object, decode, field, objects, text};
use crate::{sealed_json, sha256};

const MAX_ROWS: usize = 100_000;
static DOLLARS: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^\$(?:0|[1-9][0-9]*|[1-9][0-9]{0,2}(?:,[0-9]{3})+)(?:\.[0-9]{1,6})?$").unwrap()
});

type Identifiers = BTreeMap<&'static str, String>;

pub(crate) struct DisplayDecimal {
    pub(crate) coefficient: BigInt,
    pub(crate) exponent: i32,
    pub(crate) negative_zero: bool,
}

impl DisplayDecimal {
    pub(crate) fn parse(source: &str) -> Result<Self> {
        ensure!(source.len() <= 256, "oversized source decimal");
        let source = source.replace('_', "");
        let source = source.trim();
        let negative = source.starts_with('-');
        let source = source.strip_prefix(['-', '+']).unwrap_or(source);
        let (mantissa, exponent) = match source.split_once(['e', 'E']) {
            Some((mantissa, exponent)) => (mantissa, exponent.parse::<i32>()?),
            None => (source, 0),
        };
        let (whole, fractional) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        let digits = format!("{whole}{fractional}");
        ensure!(
            !digits.is_empty() && digits.bytes().all(|digit| digit.is_ascii_digit()),
            "invalid source decimal"
        );
        let exponent = exponent
            .checked_sub(i32::try_from(fractional.len())?)
            .context("oversized source decimal exponent")?;
        ensure!(
            exponent.abs_diff(0) <= 1024,
            "oversized source decimal exponent"
        );
        let magnitude = digits.parse::<BigInt>()?;
        let negative_zero = negative && magnitude == BigInt::ZERO;
        let coefficient = if negative { -magnitude } else { magnitude };
        Ok(Self {
            coefficient,
            exponent,
            negative_zero,
        })
    }

    pub(crate) fn receipt_text(&self) -> String {
        let digits = self.coefficient.magnitude().to_string();
        let sign = if self.negative_zero || self.coefficient < BigInt::ZERO {
            "-"
        } else {
            ""
        };
        let point = digits.len() as i32 + self.exponent;
        // Match the existing receipt's Decimal formatting, including its
        // retained scale and the threshold for scientific notation.
        if self.exponent > 0 || point <= -6 {
            let adjusted = point - 1;
            let (leading, fractional) = digits.split_at(1);
            let dot = if fractional.is_empty() { "" } else { "." };
            format!("{sign}{leading}{dot}{fractional}E{adjusted:+}")
        } else if point <= 0 {
            format!(
                "{sign}0.{}{digits}",
                "0".repeat(point.unsigned_abs() as usize)
            )
        } else if self.exponent < 0 {
            let (whole, fractional) = digits.split_at(point as usize);
            format!("{sign}{whole}.{fractional}")
        } else {
            format!("{sign}{digits}")
        }
    }

    fn quantum(&self) -> String {
        Self {
            coefficient: BigInt::from(1),
            exponent: self.exponent,
            negative_zero: false,
        }
        .receipt_text()
    }

    fn outside_display_precision(&self, reported: &Self) -> bool {
        let exponent = self.exponent.min(reported.exponent);
        let ten = BigUint::from(10_u8);
        let actual_scale = ten.pow(self.exponent.abs_diff(exponent));
        let reported_scale = ten.pow(reported.exponent.abs_diff(exponent));
        let difference = &self.coefficient * BigInt::from(actual_scale)
            - &reported.coefficient * BigInt::from(reported_scale.clone());
        difference.magnitude() * 2_u8 > reported_scale
    }
}

#[derive(Serialize)]
pub(crate) struct ReportedDollars {
    pub(crate) value: String,
    pub(crate) display_quantum: String,
    pub(crate) source_text: String,
}

pub(crate) fn displayed_dollars(source: &str) -> Result<(DisplayDecimal, ReportedDollars)> {
    ensure!(
        DOLLARS.is_match(source),
        "unsupported displayed dollar value"
    );
    let value = DisplayDecimal::parse(&source[1..].replace(',', ""))?;
    let ceiling = BigInt::from(10_u8).pow(15 + value.exponent.unsigned_abs());
    ensure!(
        value.coefficient <= ceiling,
        "reported dollar value exceeds bounds"
    );
    let receipt = ReportedDollars {
        value: value.receipt_text(),
        display_quantum: value.quantum(),
        source_text: source.to_owned(),
    };
    Ok((value, receipt))
}

fn identifiers(row: &Object<'_>) -> Result<Identifiers> {
    let mut result = BTreeMap::new();
    for key in ["cusip", "sedol", "isin"] {
        if let Some(value) = optional_text(row, key, "identifiers must be unmodified text")? {
            ensure!(value.trim() == value, "identifiers must be unmodified text");
            if !value.is_empty() {
                result.insert(key, value);
            }
        }
    }
    Ok(result)
}

fn optional_text(row: &Object<'_>, field: &str, error: &str) -> Result<Option<String>> {
    match row.get(field).map(|raw| raw.get()) {
        None | Some("null") => Ok(None),
        Some(raw) => serde_json::from_str(raw)
            .map(Some)
            .with_context(|| error.to_owned()),
    }
}

fn numeric_text(row: &Object<'_>, field: &str) -> Result<Option<String>> {
    let Some(raw) = row.get(field).map(|value| value.get()) else {
        return Ok(None);
    };
    match raw.as_bytes().first() {
        Some(b'"') => Ok(Some(serde_json::from_str(raw)?)),
        Some(b'-' | b'0'..=b'9') if raw.contains(['.', 'e', 'E']) => {
            Ok(Some(DisplayDecimal::parse(raw)?.receipt_text()))
        }
        Some(b'-' | b'0'..=b'9') => Ok(Some(if raw == "-0" { "0" } else { raw }.to_owned())),
        _ if raw == "null" => Ok(None),
        _ => anyhow::bail!("invalid Vanguard {field}"),
    }
}

#[derive(Serialize)]
struct AuditRow {
    primary_index: usize,
    identifiers: Identifiers,
    name: Option<String>,
    status: &'static str,
    #[serde(flatten)]
    matched: Option<Matched>,
}

#[derive(Serialize)]
struct Matched {
    supplement_index: usize,
    supplement_identifiers: Identifiers,
    security_type: Option<String>,
    reported_value: Option<ReportedDollars>,
    source_quantities: SourceQuantities,
    #[serde(skip_serializing_if = "Option::is_none")]
    quantity_display_quantum: Option<String>,
    primary_value_missing: bool,
}

#[derive(Serialize)]
struct SourceQuantities {
    primary: Option<String>,
    supplement: Option<String>,
}

fn check_values(
    primary: &Object<'_>,
    supplement: &Object<'_>,
    supplement_index: usize,
    supplement_identifiers: &Identifiers,
) -> Result<(&'static str, Matched)> {
    let mut status = "corroborated";
    let primary_value = numeric_text(primary, "marketValue")?;
    let primary_value = primary_value.as_deref().filter(|value| !value.is_empty());
    let mut reported_value = None;
    let displayed_value = optional_text(
        supplement,
        "marketValueBaseCurrency",
        "unsupported displayed dollar value",
    )?;
    if let Some(source) = displayed_value.filter(|value| !value.is_empty()) {
        let (amount, display) = displayed_dollars(&source)?;
        if let Some(value) = primary_value {
            let precise = DisplayDecimal::parse(value).context("invalid primary market value")?;
            ensure!(
                precise.coefficient >= BigInt::ZERO,
                "invalid primary market value"
            );
            if precise.outside_display_precision(&amount) {
                status = "market_value_conflict";
            }
        }
        reported_value = Some(display);
    }

    let source_quantities = SourceQuantities {
        primary: numeric_text(primary, "quantity")?,
        supplement: numeric_text(supplement, "shareQuantity")?,
    };
    let mut quantity_display_quantum = None;
    if let (Some(a), Some(b)) = (
        source_quantities
            .primary
            .as_deref()
            .filter(|value| !value.is_empty()),
        source_quantities
            .supplement
            .as_deref()
            .filter(|value| !value.is_empty()),
    ) {
        let a = DisplayDecimal::parse(a).context("invalid source quantity")?;
        let b = DisplayDecimal::parse(&b.replace(',', "")).context("invalid source quantity")?;
        quantity_display_quantum = Some(b.quantum());
        if a.outside_display_precision(&b) {
            status = "quantity_conflict";
        }
    }
    let matched = Matched {
        supplement_index,
        supplement_identifiers: supplement_identifiers.clone(),
        security_type: optional_text(supplement, "securityType", "invalid Vanguard security type")?,
        reported_value,
        source_quantities,
        quantity_display_quantum,
        primary_value_missing: primary_value.is_none(),
    };
    Ok((status, matched))
}

fn identifier_pairs(identifiers: &Identifiers) -> Vec<(&str, &str)> {
    identifiers
        .iter()
        .map(|(key, value)| (*key, value.as_str()))
        .collect()
}

fn supplement_index(identifiers: &[Identifiers]) -> HashMap<Vec<(&str, &str)>, Option<usize>> {
    let mut index = HashMap::new();
    for (row, identifiers) in identifiers.iter().enumerate() {
        let fields = identifier_pairs(identifiers);
        // Each row has at most three strong identifiers. Index its nonempty
        // subsets so a primary row must match every supplied identifier.
        for mask in 1..1 << fields.len() {
            let key = fields
                .iter()
                .enumerate()
                .filter_map(|(column, pair)| (mask & (1 << column) != 0).then_some(*pair))
                .collect::<Vec<_>>();
            index
                .entry(key)
                .and_modify(|previous| *previous = None)
                .or_insert(Some(row));
        }
    }
    index
}

/// Reproduce the v1 audit from separately pinned original provider bytes.
pub fn compare(
    primary: &[u8],
    supplement: &[u8],
    primary_sha256: &str,
    supplement_sha256: &str,
) -> Result<Value> {
    ensure!(
        sha256(primary) == primary_sha256 && sha256(supplement) == supplement_sha256,
        "retained source hash mismatch"
    );
    let primary: Object<'_> = serde_json::from_str(decode(primary)?)?;
    let supplement: Object<'_> = serde_json::from_str(decode(supplement)?)?;
    let details: Object<'_> = serde_json::from_str(field(&supplement, "holdingDetails")?.get())?;
    let stamp = text(&primary, "latestEffectiveDate")?;
    let as_of = NaiveDate::parse_from_str(&stamp, "%Y-%m-%d")?;
    let supplement_date = NaiveDate::parse_from_str(&text(&details, "asOfDate")?, "%m/%d/%Y")?;
    ensure!(as_of == supplement_date, "holdings dates differ");
    let holdings: Object<'_> = serde_json::from_str(field(&primary, &as_of.to_string())?.get())?;
    let left = objects(&holdings, "equity")?;
    let right = objects(&details, "equityHoldings")?;
    ensure!(
        !left.is_empty() && !right.is_empty() && left.len().max(right.len()) <= MAX_ROWS,
        "empty or oversized holdings source"
    );

    let right_ids = right.iter().map(identifiers).collect::<Result<Vec<_>>>()?;
    let index = supplement_index(&right_ids);
    let mut uses = vec![0; right.len()];
    let mut rows = Vec::with_capacity(left.len());
    for (primary_index, primary) in left.iter().enumerate() {
        let identifiers = identifiers(primary)?;
        let pair = index
            .get(&identifier_pairs(&identifiers))
            .copied()
            .flatten();
        let (status, matched) = match pair {
            Some(j) => {
                uses[j] += 1;
                let (status, matched) = check_values(primary, &right[j], j, &right_ids[j])?;
                (status, Some(matched))
            }
            None => ("missing_or_ambiguous_identifiers", None),
        };
        rows.push(AuditRow {
            primary_index,
            identifiers,
            name: optional_text(primary, "holdingName", "invalid Vanguard holding name")?,
            status,
            matched,
        });
    }

    let mut counts = BTreeMap::new();
    for row in &mut rows {
        if row
            .matched
            .as_ref()
            .is_some_and(|matched| uses[matched.supplement_index] > 1)
        {
            row.status = "duplicate_primary_identity";
        }
        *counts.entry(row.status).or_insert(0) += 1;
    }
    sealed_json::seal(json!({
        "kind": "vanguard_dated_export_bridge",
        "schema_version": 1,
        "as_of": as_of,
        "primary_sha256": primary_sha256,
        "supplement_sha256": supplement_sha256,
        "primary_rows": left.len(),
        "supplement_rows": right.len(),
        "counts": counts,
        "rows": rows,
        "unused_supplement_indices": uses.iter().enumerate()
            .filter_map(|(index, count)| (*count == 0).then_some(index)).collect::<Vec<_>>(),
        "issuer_assertions_created": false,
        "provider_bytes_modified": false,
    }))
}
