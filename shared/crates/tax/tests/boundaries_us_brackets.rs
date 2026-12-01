//! Boundary tests for US federal MFJ ordinary-income brackets, tax year 2026.
//!
//! Thresholds from `data/tax/us/brackets_2026.yaml` (IRS Rev. Proc. 2025-32,
//! § 1(j)(2)(A) MFJ rate brackets). The bottom bracket starts at $0 and
//! does not need a ±$1 test — it's not a "boundary" between two rates.
//! Boundaries 1..=6 cover the six interior bracket transitions:
//!
//!     10% | 24,800 | 12% | 100,800 | 22% | 211,400 | 24%
//!         | 403,550 | 32% | 512,450 | 35% | 768,700 | 37%
//!
//! Each emitted test asserts (a) monotonicity at the boundary and
//! (b) continuity (jump < $1, since `Δincome × top_rate ≤ $2 × 0.37`).

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use tax::us::federal::{FilingStatus, compute_ordinary_tax};

tax::boundary_cases!(
    us_mfj_2026,
    |income: Decimal| compute_ordinary_tax(
        Currency::<USD>::new(income),
        FilingStatus::MarriedJoint,
        2026
    )
    .unwrap()
    .amount(),
    thresholds = [
        (1, Decimal::new(24_800, 0)),
        (2, Decimal::new(100_800, 0)),
        (3, Decimal::new(211_400, 0)),
        (4, Decimal::new(403_550, 0)),
        (5, Decimal::new(512_450, 0)),
        (6, Decimal::new(768_700, 0)),
    ],
    invariant = |below: Decimal, at: Decimal, above: Decimal| {
        assert!(
            below <= at,
            "us_mfj_2026: tax(t-$1) = {below} > tax(t) = {at} (non-monotone at boundary)"
        );
        assert!(
            at <= above,
            "us_mfj_2026: tax(t) = {at} > tax(t+$1) = {above} (non-monotone at boundary)"
        );
        let jump = above - below;
        assert!(
            jump < Decimal::new(1, 0),
            "us_mfj_2026: discontinuous jump {jump} across ±$1 boundary (expected < $1)"
        );
    },
);
