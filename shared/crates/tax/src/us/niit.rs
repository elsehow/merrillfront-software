//! US Net Investment Income Tax.
//! Authority: IRC §1411 — 3.8% surtax on investment income above MAGI thresholds.
//!
//! Thresholds are statutorily fixed and NOT inflation-indexed; same in
//! 2026 as in 2013 (the year NIIT took effect).

use super::federal::FilingStatus;
use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use std::str::FromStr;

/// NIIT: 3.8% on the lesser of (a) net investment income, or
/// (b) MAGI over the filing-status threshold.
///
/// IRC §1411(a)(1)(B) — rate and base.
/// IRC §1411(b) — thresholds: $250K MFJ/QSS, $200K Single/HoH, $125K MFS.
///
/// The threshold is selected by `filing` (ADR 0097): the survivor phase drops
/// from the $250K MFJ threshold to $200K Single, a real survivor-tax increase.
/// QSS (§ 2(a)) shares the MFJ surviving-spouse threshold. The thresholds are
/// statutorily fixed (NOT inflation-indexed) — same in 2026 as 2013 — so
/// `tax_year` is unused.
pub fn compute_niit(
    magi: Currency<USD>,
    net_investment_income: Currency<USD>,
    filing: FilingStatus,
    tax_year: i32,
) -> Result<Currency<USD>, super::federal::UsTaxError> {
    let _ = tax_year; // NIIT is year-invariant (not inflation-indexed).
    let (threshold, rate) = parameters(filing);
    Ok(Currency::new(crate::income::niit(
        magi.amount(),
        net_investment_income.amount(),
        threshold,
        rate,
    )))
}

/// IRC §1411(b)(1): statutory filing thresholds and surtax rate.
pub fn parameters(filing: FilingStatus) -> (Decimal, Decimal) {
    let threshold = match filing {
        FilingStatus::MarriedJoint | FilingStatus::QualifyingSurvivingSpouse => {
            Decimal::new(250_000, 0)
        }
        FilingStatus::Single | FilingStatus::HeadOfHousehold => Decimal::new(200_000, 0),
        FilingStatus::MarriedSeparate => Decimal::new(125_000, 0),
    };
    let rate = Decimal::from_str("0.038").expect("compile-time decimal literal");

    (threshold, rate)
}
