//! CA dividend gross-up + federal DTC (eligible + non-eligible).
//!
//! Authority: ITA § 82(1)(b)(ii) — 38% eligible gross-up;
//!            ITA § 121(2)       — 15.0198% eligible DTC on grossed-up amount;
//!            ITA § 82(1)(b)(i)  — 15% non-eligible gross-up;
//!            ITA § 121(1)       — 9.0301% non-eligible DTC on grossed-up amount.

use rust_decimal::Decimal;
use tax::ca::dividends::{
    eligible_dividend_grossed_up, eligible_dividend_tax_credit, non_eligible_dividend_grossed_up,
    non_eligible_dividend_tax_credit,
};

#[test]
fn eligible_div_gross_up_38pct_2026() {
    // $1,000 actual eligible dividend → $1,380 taxable (38% gross-up).
    let grossed = eligible_dividend_grossed_up(Decimal::new(1_000, 0), 2026).unwrap();
    assert_eq!(grossed, Decimal::new(1_380, 0));
}

#[test]
fn eligible_div_dtc_on_grossed_up_2026() {
    // DTC = 15.0198% × $1,380 grossed-up = $207.27324.
    let dtc = eligible_dividend_tax_credit(Decimal::new(1_380, 0), 2026).unwrap();
    // 1380 * 0.150198 = 207.27324 → mantissa 20727324, scale 5.
    let expected = Decimal::new(20_727_324, 5);
    let tol = Decimal::new(10, 2); // ±$0.10
    assert!(
        (dtc - expected).abs() < tol,
        "got {dtc}, expected ~{expected}"
    );
}

#[test]
fn full_dividend_pipeline_2026() {
    // $1,000 cash → $1,380 grossed-up → DTC $207.27.
    // Net effect: pay tax on $1,380 at marginal rate, claim $207.27 DTC.
    let cash = Decimal::new(1_000, 0);
    let grossed = eligible_dividend_grossed_up(cash, 2026).unwrap();
    let dtc = eligible_dividend_tax_credit(grossed, 2026).unwrap();
    assert_eq!(grossed, Decimal::new(1_380, 0));
    let expected_dtc = Decimal::new(20_727_324, 5);
    let tol = Decimal::new(10, 2); // ±$0.10
    assert!((dtc - expected_dtc).abs() < tol);
}

#[test]
fn non_eligible_div_gross_up_15pct_2026() {
    // $1,000 actual non-eligible dividend → $1,150 taxable (15% gross-up).
    let grossed = non_eligible_dividend_grossed_up(Decimal::new(1_000, 0), 2026).unwrap();
    assert_eq!(grossed, Decimal::new(1_150, 0));
}

#[test]
fn non_eligible_div_dtc_on_grossed_up_2026() {
    // DTC = 9.0301% × $1,150 grossed-up = $103.84615.
    let dtc = non_eligible_dividend_tax_credit(Decimal::new(1_150, 0), 2026).unwrap();
    // 1150 * 0.090301 = 103.846150 → ≈ $103.85.
    let expected = Decimal::new(10_384_615, 5);
    let tol = Decimal::new(10, 2); // ±$0.10
    assert!(
        (dtc - expected).abs() < tol,
        "got {dtc}, expected ~{expected}"
    );
}

#[test]
fn rejects_unknown_year() {
    let err = eligible_dividend_grossed_up(Decimal::new(1_000, 0), 2024).unwrap_err();
    assert_eq!(err, tax::ca::CaTaxError::NoBracketData(2024));
    let err = non_eligible_dividend_grossed_up(Decimal::new(1_000, 0), 2024).unwrap_err();
    assert_eq!(err, tax::ca::CaTaxError::NoBracketData(2024));
}
