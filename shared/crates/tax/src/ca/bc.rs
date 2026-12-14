//! BC Provincial income tax.
//!
//! Authority:
//!   - BC Income Tax Act § 4(2)  — provincial rate brackets
//!   - BC Income Tax Act § 4.1   — annual indexation (paused 2027-2030 by
//!     Budget 2026)
//!   - BC Income Tax Act § 4.3   — basic personal tax credit (applied by income::ca_income)
//!
//! Budget 2026 raised the lowest bracket rate from 5.06% to 5.60% and set
//! the 1st-bracket top at $50,363 after a 2.2% indexation from 2025.
//! Indexation is paused for tax years 2027-2030 per the same budget.

use crate::brackets::{BracketTable, parse_bracket_sequence};
use domain::currency::{CAD, Currency};
use std::sync::LazyLock;

use super::CaTaxError;

/// Parsed `data/tax/bc/brackets_2026.yaml`, embedded at compile time via
/// `include_str!` and parsed exactly once. Keeps `crates/tax` pure (no
/// runtime filesystem reads) and deployable outside its build tree
/// (merrillfront-9zk.72). Panics on first access if the YAML is malformed.
pub(crate) fn brackets_doc_2026() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/bc/brackets_2026.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/bc/brackets_2026.yaml is malformed")
    });
    &DOC
}

/// Compute BC provincial tax on `taxable_income` for `tax_year` via
/// progressive bracket dispatch. BC ITA § 4(2).
///
/// Does **not** apply the basic personal tax credit (§ 4.3) — that lands
/// in `income::ca_income`, shared by annual settlement and the bridge.
pub fn compute_bc_tax(
    taxable_income: Currency<CAD>,
    tax_year: i32,
) -> Result<Currency<CAD>, CaTaxError> {
    let table = load_brackets(tax_year)?;
    Ok(table.tax_owed(taxable_income))
}

/// Lowest BC marginal rate — the rate the BC charitable donation credit applies
/// to the first $200 of gifts. Authority: BC ITA § 4.4 (charitable credit
/// "appropriate percentage" = lowest provincial rate).
pub fn lowest_marginal_rate(tax_year: i32) -> Result<rust_decimal::Decimal, CaTaxError> {
    let table = load_brackets(tax_year)?;
    Ok(table
        .brackets()
        .first()
        .map(|b| b.marginal_rate.value())
        .unwrap_or(rust_decimal::Decimal::ZERO))
}

/// Highest BC marginal rate — the donation-credit rate for eligible gifts
/// above $200, limited by taxable income above the top provincial threshold.
/// Authority: BC ITA § 4.4 (charitable credit "highest percentage").
pub fn highest_marginal_rate(tax_year: i32) -> Result<rust_decimal::Decimal, CaTaxError> {
    let table = load_brackets(tax_year)?;
    Ok(table
        .brackets()
        .last()
        .map(|b| b.marginal_rate.value())
        .unwrap_or(rust_decimal::Decimal::ZERO))
}

/// BC ITA §4.4: rate on donations above $200 that do not qualify for
/// the highest rate under the provincial taxable-income test.
pub(crate) fn charitable_mid_rate(tax_year: i32) -> Result<rust_decimal::Decimal, CaTaxError> {
    load_rate(tax_year, "charitable_credit_mid_rate")
}

/// BC provincial dividend tax credit on an already-grossed-up eligible
/// dividend. BC ITA § 4.69. For 2026 the rate is 12.00% of the grossed-up
/// amount.
///
/// Callers feed this the same federally-grossed-up base that drives the BC
/// bracket dispatch, so the BC DTC offsets BC tax on the inflated base — the
/// provincial mirror of the federal DTC ([`super::dividends`]).
pub fn eligible_dividend_tax_credit(
    grossed_up: rust_decimal::Decimal,
    tax_year: i32,
) -> Result<rust_decimal::Decimal, CaTaxError> {
    let rate = load_rate(tax_year, "bc_dividend_tax_credit_eligible")?;
    Ok(grossed_up * rate)
}

/// BC provincial dividend tax credit on an already-grossed-up non-eligible
/// dividend. BC ITA § 4.69. For 2026 the rate is 1.96% of the grossed-up
/// amount.
///
/// As with [`eligible_dividend_tax_credit`], callers feed the federally-
/// grossed-up base so the BC DTC offsets BC tax on the same inflated base.
pub fn non_eligible_dividend_tax_credit(
    grossed_up: rust_decimal::Decimal,
    tax_year: i32,
) -> Result<rust_decimal::Decimal, CaTaxError> {
    let rate = load_rate(tax_year, "bc_dividend_tax_credit_non_eligible")?;
    Ok(grossed_up * rate)
}

/// Load a scalar BC rate key from the vendored 2026 YAML. Mirrors the federal
/// `load_rate` in [`super::dividends`]; year-gated so the same `tax_year`
/// dispatch protects callers when BC revisits these statutory percentages.
fn load_rate(tax_year: i32, key: &str) -> Result<rust_decimal::Decimal, CaTaxError> {
    use rust_decimal::prelude::FromPrimitive;
    if tax_year != 2026 {
        return Err(CaTaxError::NoBracketData(tax_year));
    }
    let rate_f64 = brackets_doc_2026()[key]
        .as_f64()
        .ok_or_else(|| CaTaxError::Malformed(format!("`{key}` missing or not f64")))?;
    rust_decimal::Decimal::from_f64(rate_f64)
        .ok_or_else(|| CaTaxError::Malformed(format!("`{key}` not representable as Decimal")))
}

/// The materialized 2026 BC `BracketTable<CAD>`, built once per process.
///
/// `load_brackets` previously re-walked the cached `serde_yaml::Value` and
/// rebuilt the `Vec<Bracket>` (with `Decimal::from_i64`/`from_f64` per entry)
/// on *every* call — per turn, per member, per jurisdiction. The brackets are
/// static 2026 constants, so materialize them exactly once here and hand back a
/// `&'static` reference (merrillfront-j515.6).
///
/// Panics on first access if the vendored YAML is malformed — same failure mode
/// as [`brackets_doc_2026`], which already `.expect()`s on the raw doc.
static BRACKETS_2026: LazyLock<BracketTable<CAD>> = LazyLock::new(|| {
    parse_bracket_sequence::<CAD>(brackets_doc_2026(), 2026)
        .expect("vendored data/tax/bc/brackets_2026.yaml has malformed `brackets`")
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
    use rust_decimal::Decimal;

    #[test]
    fn rejects_unknown_year() {
        let err = compute_bc_tax(Currency::<CAD>::new(Decimal::new(50_000, 0)), 2099).unwrap_err();
        assert_eq!(err, CaTaxError::NoBracketData(2099));
    }
}
