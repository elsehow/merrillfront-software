//! US Net Investment Income Tax.
//! Authority: IRC §1411 — 3.8% surtax on investment income above MAGI thresholds.
//!
//! Thresholds are statutorily fixed and NOT inflation-indexed; same in
//! 2026 as in 2013 (the year NIIT took effect).

use super::federal::FilingStatus;

use rust_decimal::Decimal;
use std::str::FromStr;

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
