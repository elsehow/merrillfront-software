//! CA federal income tax computation.
//!
//! Authority:
//!   - ITA § 117(2)  — federal rate brackets
//!   - ITA § 117.1   — annual indexation
//!   - ITA § 118(1.1) — Basic Personal Amount (BPA) + high-income phaseout
//!
//! The Basic Personal Amount is a **non-refundable credit** valued at the
//! lowest marginal rate, *not* a deduction. The canonical CRA T1 mechanic
//! is therefore:
//!
//! ```text
//! net_tax = brackets(taxable_income) - BPA(taxable_income) * lowest_rate
//! ```
//!
//! Treating the BPA as a deduction (`taxable - BPA`) only coincides with
//! the credit form when income is entirely in the lowest bracket; for any
//! crossover into the 20.5% bracket the two diverge by a few hundred
//! dollars. This module implements the credit form per § 118(1.1).

use crate::brackets::{BracketTable, parse_bracket_sequence};
use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;
use std::sync::LazyLock;

use super::CaTaxError;

/// Federal Basic Personal Amount with high-income phaseout. ITA § 118(1.1).
///
/// Returns the (non-refundable) BPA dollar figure for the given income.
/// Linear phaseout from `max` at incomes ≤ `phaseout_start` down to `min`
/// at incomes ≥ `phaseout_end`.
///
/// The income argument is load-bearing: the BPA is income-dependent above
/// the 4th-bracket threshold per the 2019 federal enhancement legislation.
pub fn basic_personal_amount(taxable_income: Currency<CAD>, tax_year: i32) -> Currency<CAD> {
    let taxable_income = taxable_income.amount();
    if tax_year != 2026 {
        return Currency::new(Decimal::ZERO);
    }
    let yaml = super::brackets_doc_2026();
    let bpa = &yaml["basic_personal_amount"];
    let (max, min, start, end) = match (
        bpa["max"].as_i64().and_then(Decimal::from_i64),
        bpa["min"].as_i64().and_then(Decimal::from_i64),
        bpa["phaseout_start"].as_i64().and_then(Decimal::from_i64),
        bpa["phaseout_end"].as_i64().and_then(Decimal::from_i64),
    ) {
        (Some(a), Some(b), Some(c), Some(d)) => (a, b, c, d),
        _ => return Currency::new(Decimal::ZERO),
    };
    Currency::new(crate::income::bpa(taxable_income, max, min, start, end))
}

/// Tax on taxable income using progressive bracket dispatch only.
/// Does **not** apply the BPA credit — see [`compute_federal_tax_net`].
///
/// Authority: ITA §117(2) (federal rate brackets); ITA §117.1 (annual
/// indexation of bracket thresholds).
pub fn compute_federal_tax_on_taxable(
    taxable_income: Currency<CAD>,
    tax_year: i32,
) -> Result<Currency<CAD>, CaTaxError> {
    let table = load_brackets(tax_year)?;
    Ok(table.tax_owed(taxable_income))
}

/// Net federal tax after the Basic Personal Amount non-refundable credit.
/// ITA § 117 + § 118(1.1):
///
/// ```text
/// net_tax = max(0, brackets(taxable_income) - BPA(taxable_income) * lowest_rate)
/// ```
///
/// This compatibility helper assumes net income equals taxable income. Returns
/// with a prior-year loss deduction use `income::ca_income` with both bases.
/// The BPA is non-refundable (ITA §118(1)): when the bracket tax falls below
/// the BPA credit (tiny incomes), the result floors at zero rather than
/// producing a phantom refund.
pub fn compute_federal_tax_net(
    taxable_income: Currency<CAD>,
    tax_year: i32,
) -> Result<Currency<CAD>, CaTaxError> {
    let policy = crate::income::CaPolicy::load(tax_year)?;
    Ok(Currency::new(
        crate::income::ca_income(taxable_income.amount(), taxable_income.amount(), &policy).federal,
    ))
}

/// Lowest federal marginal rate for `tax_year` (loaded from YAML, not
/// hardcoded). 14% for 2026 post-Budget-2025 rate cut.
///
/// Authority: ITA §117(2) (the lowest bracket's marginal rate is the
/// valuation rate for non-refundable credits under §118(1.1)).
pub fn lowest_marginal_rate(tax_year: i32) -> Result<Decimal, CaTaxError> {
    let table = load_brackets(tax_year)?;
    Ok(table
        .brackets()
        .first()
        .map(|b| b.marginal_rate.value())
        .unwrap_or(Decimal::ZERO))
}

/// Top federal bracket threshold — the income above which the charitable
/// donation credit's 33% high-income tier applies (ITA § 118.1(3), the
/// "high-income" donation rate boundary, equal to the top § 117(2) bracket
/// threshold).
pub fn top_bracket_threshold(tax_year: i32) -> Result<Currency<CAD>, CaTaxError> {
    let table = load_brackets(tax_year)?;
    Ok(table
        .brackets()
        .last()
        .map(|b| b.threshold)
        .unwrap_or_else(|| Currency::new(Decimal::ZERO)))
}

/// The materialized 2026 federal `BracketTable<CAD>`, built once per process.
///
/// `load_brackets` previously re-walked the cached `serde_yaml::Value` and
/// rebuilt the `Vec<Bracket>` (with `Decimal::from_i64`/`from_f64` per entry)
/// on *every* call — per turn, per member, per jurisdiction. The brackets are
/// static 2026 constants, so materialize them exactly once here and hand back a
/// `&'static` reference (merrillfront-j515.6).
///
/// Panics on first access if the vendored YAML is malformed — same failure mode
/// as [`super::brackets_doc_2026`], which already `.expect()`s on the raw doc.
static BRACKETS_2026: LazyLock<BracketTable<CAD>> = LazyLock::new(|| {
    parse_bracket_sequence::<CAD>(super::brackets_doc_2026(), 2026)
        .expect("vendored data/tax/ca/brackets_2026.yaml has malformed `brackets`")
});

pub(crate) fn load_brackets(tax_year: i32) -> Result<&'static BracketTable<CAD>, CaTaxError> {
    if tax_year != 2026 {
        return Err(CaTaxError::NoBracketData(tax_year));
    }
    Ok(&BRACKETS_2026)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_unknown_year() {
        use domain::currency::{CAD, Currency};
        let err =
            compute_federal_tax_on_taxable(Currency::<CAD>::new(Decimal::new(80_000, 0)), 2024)
                .unwrap_err();
        assert_eq!(err, CaTaxError::NoBracketData(2024));
    }

    #[test]
    fn lowest_rate_2026_is_fourteen_percent() {
        let r = lowest_marginal_rate(2026).unwrap();
        // 14% — post-Budget-2025 rate cut.
        assert_eq!(r, Decimal::from_f64(0.140).unwrap());
    }

    #[test]
    fn federal_net_is_cad_typed() {
        use domain::currency::{CAD, Currency};
        let income = Currency::<CAD>::new(Decimal::new(100_000, 0));
        let net: Currency<CAD> = compute_federal_tax_net(income, 2026).unwrap();
        assert!(net.amount() > Decimal::ZERO);
    }
}
