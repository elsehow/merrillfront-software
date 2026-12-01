//! Authority: ITA § 117 (rate brackets); § 117.1 (annual indexation);
//! § 118(1.1) (basic personal amount + high-income phaseout).
//!
//! Worked example: Canadian-resident individual with $80,000 employment
//! income, no other items, claims only the BPA non-refundable credit.

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use tax::ca::federal::{
    basic_personal_amount, compute_federal_tax_net, compute_federal_tax_on_taxable,
};

#[test]
fn ca_federal_80k_employment_income_2026() {
    let income = Currency::<CAD>::new(Decimal::new(80_000, 0));

    // BPA: $80K is well below the $181,440 phaseout start, so full BPA = $16,452.
    let bpa = basic_personal_amount(income, 2026).amount();
    assert_eq!(bpa, Decimal::new(16_452, 0));

    // Tax on taxable income (progressive brackets, NO BPA deduction):
    //   14%   × $58,523                = $ 8,193.2200
    //   20.5% × ($80,000 - $58,523)    = $ 4,402.7850
    //                            total = $12,596.0050
    let gross_tax = compute_federal_tax_on_taxable(income, 2026)
        .unwrap()
        .amount();
    let expected_gross = Decimal::new(12_596_005, 3);
    let tol = Decimal::new(100, 2); // ±$1
    assert!(
        (gross_tax - expected_gross).abs() < tol,
        "got gross {} expected {}",
        gross_tax,
        expected_gross
    );

    // Net tax = gross - BPA × lowest_rate
    //        = $12,596.0050 - $16,452 × 0.14
    //        = $12,596.0050 - $ 2,303.28
    //        = $10,292.7250
    let net_tax = compute_federal_tax_net(income, 2026).unwrap().amount();
    let expected_net = Decimal::new(10_292_725, 3);
    assert!(
        (net_tax - expected_net).abs() < tol,
        "got net {} expected {}",
        net_tax,
        expected_net
    );
}

#[test]
fn ca_federal_net_clamps_at_zero_below_bpa() {
    // The BPA is a non-refundable credit (ITA §118(1)): when the bracket tax
    // on a tiny income is below the BPA credit, the unused portion does NOT
    // become a refund. Net federal tax must clamp at zero, never go negative.
    //
    // $5,000 income: gross = $5,000 × 14% = $700.00.
    // BPA credit = $16,452 × 14% = $2,303.28 > gross → clamp to 0.
    let income = Currency::<CAD>::new(Decimal::new(5_000, 0));
    let net_tax = compute_federal_tax_net(income, 2026).unwrap().amount();
    assert_eq!(
        net_tax,
        Decimal::ZERO,
        "BPA is non-refundable; net federal tax must not go negative (got {net_tax})"
    );
}

#[test]
fn bpa_phaseout_high_income() {
    // BPA at the top phaseout point ($258,482+) returns the minimum.
    let high_income = Currency::<CAD>::new(Decimal::new(300_000, 0));
    let bpa = basic_personal_amount(high_income, 2026).amount();
    assert_eq!(bpa, Decimal::new(14_829, 0));
}

#[test]
fn bpa_phaseout_midrange() {
    // BPA at exactly midway through the phaseout range should equal
    // the midpoint of max and min.
    // Phaseout: $181,440 → $258,482. Midpoint = $219,961.
    let mid_income = Currency::<CAD>::new(Decimal::new(219_961, 0));
    let bpa = basic_personal_amount(mid_income, 2026).amount();
    let max = Decimal::new(16_452, 0);
    let min = Decimal::new(14_829, 0);
    let expected_mid = (max + min) / Decimal::new(2, 0);
    let tol = Decimal::new(100, 2); // ±$1
    assert!(
        (bpa - expected_mid).abs() < tol,
        "got bpa {} expected mid {}",
        bpa,
        expected_mid
    );
}
