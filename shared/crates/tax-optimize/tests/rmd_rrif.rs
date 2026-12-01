//! RMD (IRC §401(a)(9), SECURE 2.0) + RRIF (ITA §146.3) mandatory-
//! distribution scheduling tests.

use domain::currency::{CAD, Currency, USD};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromStr;
use tax_optimize::rmd_rrif::{ca_rrif_minimum, us_rmd_required};

use test_support::{cad, usd};
#[test]
fn us_rmd_at_age_72_is_zero() {
    let rmd = us_rmd_required(72, usd(1_000_000));
    assert_eq!(rmd, Currency::zero());
}

#[test]
fn us_rmd_at_age_73_uses_26_5_divisor() {
    // $1M / 26.5 = $37,735.85
    let rmd = us_rmd_required(73, usd(1_000_000));
    let expected =
        Currency::<USD>::new(Decimal::new(1_000_000, 0) / Decimal::from_str("26.5").unwrap());
    assert_eq!(rmd, expected);
    // Sanity: ~$37,735.84
    let tol = Decimal::new(10, 2); // $0.10
    assert!((rmd.amount() - Decimal::from_str("37735.85").unwrap()).abs() < tol);
}

#[test]
fn ca_rrif_at_age_70_is_zero() {
    let r = ca_rrif_minimum(70, cad(500_000));
    assert_eq!(r, Currency::zero());
}

#[test]
fn ca_rrif_at_age_71_uses_5_28_pct() {
    // $500K × 5.28% = $26,400
    let r = ca_rrif_minimum(71, cad(500_000));
    let expected =
        Currency::<CAD>::new(Decimal::new(500_000, 0) * Decimal::from_str("0.0528").unwrap());
    assert_eq!(r, expected);
    assert_eq!(r, cad(26_400));
}

#[test]
fn ca_rrif_at_age_100_capped_at_20_pct() {
    // $500K × 20% = $100K
    let r = ca_rrif_minimum(100, cad(500_000));
    assert_eq!(r, cad(100_000));
}

#[test]
fn us_rmd_at_age_120_plus_uses_age_120_divisor() {
    // Age 130 should use the 120+ divisor (2.0) → $500K / 2.0 = $250K
    let r = us_rmd_required(130, usd(500_000));
    assert_eq!(r, usd(250_000));
}
