//! US Net Investment Income Tax — IRC §1411 tests.
//!
//! Authority: IRC §1411 — 3.8% surtax on net investment income above
//! filing-status MAGI thresholds. Thresholds are statutorily fixed
//! ($250K MFJ, $200K Single/HoH, $125K MFS) and NOT inflation-indexed.

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use tax::us::federal::FilingStatus;
use tax::us::niit::compute_niit;

#[test]
fn niit_below_threshold_zero() {
    // MFJ threshold $250K. MAGI = $200K → no NIIT regardless of investment income.
    let magi = Currency::<USD>::new(Decimal::new(200_000, 0));
    let nii = Currency::<USD>::new(Decimal::new(50_000, 0));
    assert_eq!(
        compute_niit(magi, nii, FilingStatus::MarriedJoint, 2026)
            .unwrap()
            .amount(),
        Decimal::ZERO
    );
}

#[test]
fn niit_above_threshold() {
    // MAGI = $300K → $50K over threshold. NII = $80K.
    // Tax base = min($50K, $80K) = $50K. NIIT = 3.8% × $50K = $1,900.
    let magi = Currency::<USD>::new(Decimal::new(300_000, 0));
    let nii = Currency::<USD>::new(Decimal::new(80_000, 0));
    let expected = Decimal::new(1_900, 0);
    assert_eq!(
        compute_niit(magi, nii, FilingStatus::MarriedJoint, 2026)
            .unwrap()
            .amount(),
        expected
    );
}

#[test]
fn niit_capped_by_nii_2026() {
    // MAGI = $400K (well over $250K threshold; excess = $150K),
    // but NII = only $20K. Tax base = min($150K, $20K) = $20K.
    // NIIT = 3.8% × $20K = $760. Exercises the min(excess_magi, nii)
    // clause where NII binds rather than the MAGI excess.
    let magi = Currency::<USD>::new(Decimal::new(400_000, 0));
    let nii = Currency::<USD>::new(Decimal::new(20_000, 0));
    let expected = Decimal::new(760, 0);
    assert_eq!(
        compute_niit(magi, nii, FilingStatus::MarriedJoint, 2026)
            .unwrap()
            .amount(),
        expected
    );
}

/// ADR 0097: the survivor (Single) NIIT threshold is $200K, not $250K. A MAGI
/// of $220K with $50K NII is below the MFJ threshold (NIIT $0) but $20K over the
/// Single threshold => NIIT 3.8% × min($20K,$50K) = $760.
#[test]
fn niit_single_threshold_is_200k() {
    let magi = Currency::<USD>::new(Decimal::new(220_000, 0));
    let nii = Currency::<USD>::new(Decimal::new(50_000, 0));
    assert_eq!(
        compute_niit(magi, nii, FilingStatus::MarriedJoint, 2026)
            .unwrap()
            .amount(),
        Decimal::ZERO,
        "MFJ: $220K MAGI is below the $250K threshold"
    );
    assert_eq!(
        compute_niit(magi, nii, FilingStatus::Single, 2026)
            .unwrap()
            .amount(),
        Decimal::new(760, 0),
        "Single: $220K MAGI is $20K over the $200K threshold"
    );
}
