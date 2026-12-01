//! IRS Pub 17 (2026 ed) Tax Computation Worksheet — MFJ. Literal
//! transcription of the bracket walk from the published worksheet,
//! using the 2026 inflation-adjusted thresholds per Rev. Proc. 2025-32
//! § 4.01 Table 1.

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use std::str::FromStr;

/// 2026 MFJ ordinary income tax per IRC §1(j)(2)(A), bracket schedule
/// from Rev. Proc. 2025-32 Table 1.
pub fn us_mfj_tax_2026_naive(taxable_income: Currency<USD>) -> Currency<USD> {
    let taxable_income = taxable_income.amount();
    if taxable_income <= Decimal::ZERO {
        return Currency::new(Decimal::ZERO);
    }
    let thresholds: [(Decimal, Decimal); 7] = [
        (
            Decimal::ZERO,
            Decimal::from_str("0.10").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(24_800, 0),
            Decimal::from_str("0.12").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(100_800, 0),
            Decimal::from_str("0.22").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(211_400, 0),
            Decimal::from_str("0.24").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(403_550, 0),
            Decimal::from_str("0.32").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(512_450, 0),
            Decimal::from_str("0.35").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(768_700, 0),
            Decimal::from_str("0.37").expect("compile-time decimal literal"),
        ),
    ];
    let mut tax = Decimal::ZERO;
    for i in 0..thresholds.len() {
        let (lower, rate) = thresholds[i];
        if taxable_income <= lower {
            break;
        }
        let upper = if i + 1 < thresholds.len() {
            thresholds[i + 1].0
        } else {
            taxable_income
        };
        let slice = std::cmp::min(taxable_income, upper) - lower;
        tax += slice * rate;
    }
    Currency::new(tax)
}
