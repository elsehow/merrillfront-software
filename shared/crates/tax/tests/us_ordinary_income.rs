//! Pub-17-style worked example for US federal ordinary income tax
//! plus a monotonicity property test.
//!
//! Expected value derived from the 2026 MFJ brackets vendored in
//! `data/tax/us/brackets_2026.yaml` (per IRS Rev. Proc. 2025-32):
//!
//!   standard_deduction (MFJ): $32,200
//!   brackets: 0/10% | 24,800/12% | 100,800/22% | 211,400/24%
//!            | 403,550/32% | 512,450/35% | 768,700/37%
//!
//! Worked example (Pub 17 style):
//!   AGI:           $195,000
//!   standard ded:  $32,200
//!   taxable:       $162,800
//!
//!   10% × ($24,800  −  $0)       =  $2,480.00
//!   12% × ($100,800 − $24,800)   = 12% × $76,000  =  $9,120.00
//!   22% × ($162,800 − $100,800)  = 22% × $62,000  = $13,640.00
//!                                                  ----------
//!   tax owed                                     = $25,240.00
//!
//! Tolerance: ±$10 (per task spec; covers any f64→Decimal rounding
//! from the YAML rate values).

use domain::currency::{Currency, USD};
use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::us::federal::{FilingStatus, compute_ordinary_tax};

#[test]
fn pub17_worked_example_mfj_basic() {
    let agi = Decimal::new(195_000, 0);
    let std_ded = Decimal::new(32_200, 0);
    let taxable = agi - std_ded;

    let tax = compute_ordinary_tax(
        Currency::<USD>::new(taxable),
        FilingStatus::MarriedJoint,
        2026,
    )
    .expect("MFJ 2026")
    .amount();

    let expected = Decimal::new(25_240, 0);
    let tol = Decimal::new(10, 0);
    let diff = (tax - expected).abs();
    assert!(
        diff <= tol,
        "tax = {tax}, expected = {expected} (±{tol}); diff = {diff}",
    );
}

proptest! {
    /// Tax owed is monotone non-decreasing in taxable income over
    /// [$0, $2M]. Sanity check the bracket fold.
    #[test]
    fn us_ordinary_monotonic(
        a in 0u64..2_000_000,
        b in 0u64..2_000_000,
    ) {
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        let tax_lo = compute_ordinary_tax(
            Currency::<USD>::new(Decimal::new(lo as i64, 0)),
            FilingStatus::MarriedJoint,
            2026,
        ).expect("MFJ 2026").amount();
        let tax_hi = compute_ordinary_tax(
            Currency::<USD>::new(Decimal::new(hi as i64, 0)),
            FilingStatus::MarriedJoint,
            2026,
        ).expect("MFJ 2026").amount();
        prop_assert!(tax_lo <= tax_hi, "tax({lo}) = {tax_lo} > tax({hi}) = {tax_hi}");
    }
}
