//! CA capital gains 50% inclusion.
//!
//! Authority: ITA § 38(a) — 50% (one-half) inclusion rate;
//!            ITA § 54   — "adjusted cost base" (ACB) definition.

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use tax::ca::cap_gains::taxable_capital_gain;

#[test]
fn cap_gain_50pct_inclusion_2026() {
    // Sell $50K with ACB $30K → raw gain $20K → taxable gain $10K (50%).
    let taxable = taxable_capital_gain(
        Currency::<CAD>::new(Decimal::new(50_000, 0)),
        Currency::<CAD>::new(Decimal::new(30_000, 0)),
        2026,
    )
    .unwrap()
    .amount();
    assert_eq!(taxable, Decimal::new(10_000, 0));
}

#[test]
fn cap_loss_50pct_inclusion_2026() {
    // Sell $20K with ACB $30K → raw loss $10K → allowable loss $5K (50%).
    let taxable = taxable_capital_gain(
        Currency::<CAD>::new(Decimal::new(20_000, 0)),
        Currency::<CAD>::new(Decimal::new(30_000, 0)),
        2026,
    )
    .unwrap()
    .amount();
    assert_eq!(taxable, Decimal::new(-5_000, 0));
}

#[test]
fn zero_gain_zero_taxable_2026() {
    let taxable = taxable_capital_gain(
        Currency::<CAD>::new(Decimal::new(30_000, 0)),
        Currency::<CAD>::new(Decimal::new(30_000, 0)),
        2026,
    )
    .unwrap()
    .amount();
    assert_eq!(taxable, Decimal::ZERO);
}
