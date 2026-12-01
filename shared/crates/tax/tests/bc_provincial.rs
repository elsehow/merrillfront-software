//! BC provincial tax — worked examples.
//!
//! Authority: BC Income Tax Act § 4(2) — provincial rate brackets.
//!
//! 2026 brackets (per BC Budget 2026, post-amendment):
//!   - $0       -> 5.60%
//!   - $50,363  -> 7.70%
//!   - $100,728 -> 10.50%
//!   - $115,648 -> 12.29%
//!   - $140,430 -> 14.70%
//!   - $190,405 -> 16.80%
//!   - $265,545 -> 20.50%

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use tax::ca::bc::{compute_bc_tax, eligible_dividend_tax_credit, non_eligible_dividend_tax_credit};

#[test]
fn bc_50k_taxable_income_2026() {
    // $50K is entirely in the 1st bracket (1st bracket tops at $50,363 in 2026).
    // Tax = 5.60% × $50,000 = $2,800.
    let tax = compute_bc_tax(Currency::<CAD>::new(Decimal::new(50_000, 0)), 2026)
        .unwrap()
        .amount();
    let expected = Decimal::new(2_800, 0);
    let tol = Decimal::new(100, 2); // ±$1
    assert!(
        (tax - expected).abs() < tol,
        "got {tax} expected {expected}"
    );
}

#[test]
fn bc_60k_crosses_into_2nd_bracket_2026() {
    // $60K crosses the 1st-bracket top ($50,363):
    //   5.60% × $50,363 = $2,820.328
    //   7.70% × ($60,000 - $50,363) = 7.70% × $9,637 = $742.049
    // Total: $3,562.377
    let tax = compute_bc_tax(Currency::<CAD>::new(Decimal::new(60_000, 0)), 2026)
        .unwrap()
        .amount();
    let expected = Decimal::new(3_562_377, 3);
    let tol = Decimal::new(100, 2); // ±$1
    assert!(
        (tax - expected).abs() < tol,
        "got {tax} expected {expected}"
    );
}

#[test]
fn bc_zero_income_zero_tax() {
    assert_eq!(
        compute_bc_tax(Currency::<CAD>::new(Decimal::ZERO), 2026)
            .unwrap()
            .amount(),
        Decimal::ZERO
    );
}

#[test]
fn bc_unknown_year_errors() {
    assert!(compute_bc_tax(Currency::<CAD>::new(Decimal::new(50_000, 0)), 2099).is_err());
}

#[test]
fn bc_eligible_dtc_12pct_of_grossed_up_2026() {
    // BC ITA § 4.69: eligible DTC = 12.00% of the grossed-up amount.
    // $1,380 grossed-up → $165.60.
    let dtc = eligible_dividend_tax_credit(Decimal::new(1_380, 0), 2026).unwrap();
    let expected = Decimal::new(16_560, 2);
    let tol = Decimal::new(10, 2); // ±$0.10
    assert!(
        (dtc - expected).abs() < tol,
        "got {dtc} expected ~{expected}"
    );
}

#[test]
fn bc_non_eligible_dtc_1_96pct_of_grossed_up_2026() {
    // BC ITA § 4.69: non-eligible DTC = 1.96% of the grossed-up amount.
    // $1,150 grossed-up → $22.54.
    let dtc = non_eligible_dividend_tax_credit(Decimal::new(1_150, 0), 2026).unwrap();
    let expected = Decimal::new(2_254, 2);
    let tol = Decimal::new(10, 2); // ±$0.10
    assert!(
        (dtc - expected).abs() < tol,
        "got {dtc} expected ~{expected}"
    );
}

#[test]
fn bc_dtc_unknown_year_errors() {
    assert!(eligible_dividend_tax_credit(Decimal::new(1_380, 0), 2099).is_err());
    assert!(non_eligible_dividend_tax_credit(Decimal::new(1_150, 0), 2099).is_err());
}
