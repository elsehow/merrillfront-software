//! Boundary tests for BC provincial brackets, tax year 2026.
//!
//! Thresholds from `data/tax/bc/brackets_2026.yaml` (BC Budget 2026 +
//! 2.2% indexation of the 2025 schedule, BC ITA § 4(2)). Seven marginal
//! rates post-Budget-2026 (lowest raised from 5.06% to 5.60%). Bottom
//! bracket starts at $0; boundaries 1..=6 cover the six interior
//! transitions:
//!
//!     5.60% | 50,363 | 7.70% | 100,728 | 10.50% | 115,648 | 12.29%
//!           | 140,430 | 14.70% | 190,405 | 16.80% | 265,545 | 20.50%

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use tax::ca::bc::compute_bc_tax;

tax::boundary_cases!(
    bc_provincial_2026,
    |income: Decimal| compute_bc_tax(Currency::<CAD>::new(income), 2026)
        .unwrap()
        .amount(),
    thresholds = [
        (1, Decimal::new(50_363, 0)),
        (2, Decimal::new(100_728, 0)),
        (3, Decimal::new(115_648, 0)),
        (4, Decimal::new(140_430, 0)),
        (5, Decimal::new(190_405, 0)),
        (6, Decimal::new(265_545, 0)),
    ],
    invariant = |below: Decimal, at: Decimal, above: Decimal| {
        assert!(
            below <= at,
            "bc_provincial_2026: tax(t-$1) = {below} > tax(t) = {at} (non-monotone at boundary)"
        );
        assert!(
            at <= above,
            "bc_provincial_2026: tax(t) = {at} > tax(t+$1) = {above} (non-monotone at boundary)"
        );
        let jump = above - below;
        assert!(
            jump < Decimal::new(1, 0),
            "bc_provincial_2026: discontinuous jump {jump} across ±$1 boundary (expected < $1)"
        );
    },
);
