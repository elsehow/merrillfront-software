//! CA capital gains.
//!
//! Authority:
//!   - ITA § 38(a) — 50% (one-half) inclusion rate on capital gains/losses
//!   - ITA § 54    — "adjusted cost base" (ACB) definition
//!
//! The June 2024 federal-budget proposal to raise the inclusion rate to
//! 66.67% on annual gains above $250K was deferred (Finance announcement
//! 2025-01-31) and then cancelled (Finance announcement 2025-03-21). For
//! tax year 2026 the flat 50% rate per ITA § 38(a) remains in force.
//! See `data/tax/ca/brackets_2026.yaml` (`capital_gains_inclusion_rate`)
//! and its PROVENANCE for the citation chain.
//!
//! The inclusion rate is loaded from the vendored YAML rather than
//! hard-coded so that year-aware callers (matching the existing
//! `compute_*_tax(_, tax_year)` signatures in this crate) keep working
//! if Parliament revisits inclusion in a future budget cycle.

use super::CaTaxError;
use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;

/// Taxable capital gain (or allowable capital loss, signed) per ITA § 38(a).
///
/// `proceeds - acb` yields the raw gain (negative for a loss); the
/// statutory inclusion rate is applied uniformly to gains and losses.
/// For 2026 the inclusion rate is 50% per § 38(a).
pub fn taxable_capital_gain(
    proceeds: Currency<CAD>,
    acb: Currency<CAD>,
    tax_year: i32,
) -> Result<Currency<CAD>, CaTaxError> {
    let raw_gain = proceeds.amount() - acb.amount();
    let inclusion = inclusion_rate(tax_year)?;
    Ok(Currency::new(raw_gain * inclusion))
}

/// Statutory capital-gains inclusion rate for `tax_year`, loaded from
/// `data/tax/ca/brackets_{year}.yaml`. 50% for 2026 per ITA § 38(a).
pub fn inclusion_rate(tax_year: i32) -> Result<Decimal, CaTaxError> {
    if tax_year != 2026 {
        return Err(CaTaxError::NoBracketData(tax_year));
    }
    let rate_f64 = super::brackets_doc_2026()["capital_gains_inclusion_rate"]
        .as_f64()
        .ok_or_else(|| {
            CaTaxError::Malformed("`capital_gains_inclusion_rate` missing or not f64".into())
        })?;
    Decimal::from_f64(rate_f64).ok_or_else(|| {
        CaTaxError::Malformed("`capital_gains_inclusion_rate` not representable".into())
    })
}
