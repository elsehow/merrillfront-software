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

/// Compute US federal ordinary income tax owed on `taxable` income
/// for the given `filing` status and `year`.
///
/// Authority: IRC §1 (rate brackets on taxable income).
///
/// `taxable` is post-deduction taxable income (i.e. AGI − standard /
/// itemized deduction − QBI etc.). This function performs the bracket
/// fold only; AGI computation, deduction selection, and credits live
/// in higher-level orchestration.
pub fn compute_ordinary_tax(
    taxable: Currency<USD>,
    filing: FilingStatus,
    year: i32,
) -> Result<Currency<USD>, UsTaxError> {
    let table = load_brackets(filing, year)?;
    Ok(table.tax_owed(taxable))
}

/// Load the ordinary-income bracket table for the given
/// `(filing_status, year)` pair from vendored YAML.
///
/// Authority: IRC §1 (rate brackets); IRC §1(f) (inflation indexing
/// of the bracket thresholds).
///
/// `(MarriedJoint, 2026)`, `(QualifyingSurvivingSpouse, 2026)` (== MFJ table,
/// IRC § 2(a)), and `(Single, 2026)` are supported (ADR 0097 — survivor
/// phase). `MarriedSeparate` / `HeadOfHousehold` remain unvendored and return
/// [`UsTaxError::FilingStatusUnsupported`]; other years return
/// [`UsTaxError::NoBracketData`].
pub fn load_brackets(filing: FilingStatus, year: i32) -> Result<BracketTable<USD>, UsTaxError> {
    if year != 2026 {
        return Err(UsTaxError::NoBracketData(year));
    }
    parse_ordinary_brackets(brackets_doc_for(filing)?, year)
}

/// The vendored bracket+standard-deduction YAML for `filing` (ADR 0097).
/// MFJ and QSS (§ 2(a) — numerically equal) read the MFJ table; Single reads
/// the Single table; unsupported statuses error.
pub(crate) fn brackets_doc_for(
    filing: FilingStatus,
) -> Result<&'static serde_yaml::Value, UsTaxError> {
    match filing {
        FilingStatus::MarriedJoint | FilingStatus::QualifyingSurvivingSpouse => {
            Ok(super::brackets_doc_2026())
        }
        FilingStatus::Single => Ok(super::brackets_doc_single_2026()),
        FilingStatus::MarriedSeparate | FilingStatus::HeadOfHousehold => {
            Err(UsTaxError::FilingStatusUnsupported(filing))
        }
    }
}

/// Standard deduction for `(filing, year)`, loaded from the vendored bracket
/// YAML (`standard_deduction` field). Authority: IRC § 63(c)(2),
/// § 63(c)(7) (post-OBBBA permanent), inflation-adjusted under § 1(f) /
/// § 63(c)(4). MFJ/QSS and Single (2026) are vendored (ADR 0097); other
/// combinations return the same errors as [`load_brackets`].
pub fn standard_deduction(filing: FilingStatus, year: i32) -> Result<Currency<USD>, UsTaxError> {
    if year != 2026 {
        return Err(UsTaxError::NoBracketData(year));
    }
    standard_deduction_from_doc(brackets_doc_for(filing)?)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_unknown_year() {
        let err = compute_ordinary_tax(
            Currency::<USD>::new(Decimal::new(100_000, 0)),
            FilingStatus::MarriedJoint,
            2024,
        )
        .unwrap_err();
        assert!(matches!(err, UsTaxError::NoBracketData(2024)));
    }

    #[test]
    fn rejects_unsupported_filing_status() {
        // MarriedSeparate is still unvendored (ADR 0097 vendored only
        // Single + MFJ/QSS for the survivor phase).
        let err = compute_ordinary_tax(
            Currency::<USD>::new(Decimal::new(100_000, 0)),
            FilingStatus::MarriedSeparate,
            2026,
        )
        .unwrap_err();
        assert!(matches!(
            err,
            UsTaxError::FilingStatusUnsupported(FilingStatus::MarriedSeparate)
        ));
    }

    /// ADR 0097: Single 2026 is vendored — std deduction $16,100 (half MFJ),
    /// and Single ordinary tax exceeds MFJ on the same taxable income.
    #[test]
    fn single_2026_is_vendored_and_narrower_than_mfj() {
        assert_eq!(
            standard_deduction(FilingStatus::Single, 2026).unwrap(),
            Currency::<USD>::new(Decimal::new(16_100, 0))
        );
        let taxable = Currency::<USD>::new(Decimal::new(200_000, 0));
        let single = compute_ordinary_tax(taxable, FilingStatus::Single, 2026).unwrap();
        let mfj = compute_ordinary_tax(taxable, FilingStatus::MarriedJoint, 2026).unwrap();
        assert!(
            single.amount() > mfj.amount(),
            "Single brackets are narrower => more tax: single {} vs mfj {}",
            single.amount(),
            mfj.amount()
        );
    }

    /// ADR 0097: QSS (IRC § 2(a)) reads the MFJ table — byte-identical.
    #[test]
    fn qss_equals_mfj() {
        let taxable = Currency::<USD>::new(Decimal::new(200_000, 0));
        assert_eq!(
            compute_ordinary_tax(taxable, FilingStatus::QualifyingSurvivingSpouse, 2026).unwrap(),
            compute_ordinary_tax(taxable, FilingStatus::MarriedJoint, 2026).unwrap()
        );
        assert_eq!(
            standard_deduction(FilingStatus::QualifyingSurvivingSpouse, 2026).unwrap(),
            standard_deduction(FilingStatus::MarriedJoint, 2026).unwrap()
        );
    }

    #[test]
    fn ordinary_tax_is_usd_typed() {
        let taxable = Currency::<USD>::new(Decimal::new(100_000, 0));
        let tax: Currency<USD> =
            compute_ordinary_tax(taxable, FilingStatus::MarriedJoint, 2026).unwrap();
        assert!(tax.amount() > Decimal::ZERO);
    }
}
