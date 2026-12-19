//! US federal ordinary income tax — IRC § 1 rate brackets.
//!
//! Loads the vendored statutory bracket table for the requested
//! `(filing_status, year)` pair and folds taxable income through the
//! progressive brackets via [`BracketTable::tax_owed`].
//!
//! `(MarriedJoint, 2026)`, `(QualifyingSurvivingSpouse, 2026)` (== MFJ table,
//! IRC § 2(a)), and `(Single, 2026)` are wired up (ADR 0097 — survivor
//! filing-status state machine); `MarriedSeparate` / `HeadOfHousehold` return
//! [`UsTaxError::FilingStatusUnsupported`] until their YAML data is vendored.

use crate::brackets::{BracketTable, parse_bracket_sequence};
use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// IRS filing-status enum. Matches IRC § 1(a)–(d) plus § 2(a)/(b).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FilingStatus {
    MarriedJoint,
    MarriedSeparate,
    Single,
    HeadOfHousehold,
    /// Qualifying Surviving Spouse (IRC § 2(a), formerly "qualifying
    /// widow(er)"). The QSS rate schedule and standard deduction EQUAL the
    /// MFJ figures (§ 2(a)), so this status reads the MFJ vendored table
    /// (ADR 0097). It applies for <=2 tax years after a spouse's death when a
    /// dependent child qualifies.
    QualifyingSurvivingSpouse,
}

#[derive(Debug, Error)]
pub enum UsTaxError {
    #[error("no bracket data vendored for tax year {0}")]
    NoBracketData(i32),
    #[error("filing status {0:?} not yet supported by vendored data")]
    FilingStatusUnsupported(FilingStatus),
    #[error("malformed bracket YAML: {0}")]
    Malformed(String),
}

pub(crate) fn standard_deduction_from_doc(
    doc: &serde_yaml::Value,
) -> Result<Currency<USD>, UsTaxError> {
    doc["standard_deduction"]
        .as_i64()
        .and_then(Decimal::from_i64)
        .map(Currency::new)
        .ok_or_else(|| UsTaxError::Malformed("`standard_deduction` missing or not i64".into()))
}

pub(crate) fn parse_ordinary_brackets(
    doc: &serde_yaml::Value,
    year: i32,
) -> Result<BracketTable<USD>, UsTaxError> {
    parse_bracket_sequence::<USD>(doc, year).map_err(|e| UsTaxError::Malformed(e.0))
}
