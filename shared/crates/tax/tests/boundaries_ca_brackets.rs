//! Boundary tests for CA federal ordinary-income brackets, tax year 2026.
//!
//! Thresholds from `data/tax/ca/brackets_2026.yaml` (CRA indexation +
//! ITA § 117(2)). Five marginal rates post-Budget-2025 (the lowest dropped
//! from 15% to 14% in 2025; full 14% applies for 2026). The bottom bracket
//! starts at $0; boundaries 1..=4 cover the four interior transitions:
//!
//!     14% | 58,523 | 20.5% | 117,045 | 26% | 181,440 | 29% | 258,482 | 33%
//!
//! `compute_federal_tax_on_taxable` does **not** apply the BPA credit
//! (which would introduce a separate phaseout discontinuity around
//! $181,440–$258,482); we test the bracket-fold-only function here. The
//! BPA's own piecewise-linear shape is exercised separately in
//! `ca_ordinary_income.rs`.

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use tax::ca::federal::compute_federal_tax_on_taxable;

tax::boundary_cases!(
    ca_federal_2026,
    |income: Decimal| compute_federal_tax_on_taxable(Currency::<CAD>::new(income), 2026)
        .unwrap()
        .amount(),
    thresholds = [
        (1, Decimal::new(58_523, 0)),
        (2, Decimal::new(117_045, 0)),
        (3, Decimal::new(181_440, 0)),
        (4, Decimal::new(258_482, 0)),
    ],
    invariant = |below: Decimal, at: Decimal, above: Decimal| {
        assert!(
            below <= at,
            "ca_federal_2026: tax(t-$1) = {below} > tax(t) = {at} (non-monotone at boundary)"
        );
        assert!(
            at <= above,
            "ca_federal_2026: tax(t) = {at} > tax(t+$1) = {above} (non-monotone at boundary)"
        );
        let jump = above - below;
        assert!(
            jump < Decimal::new(1, 0),
            "ca_federal_2026: discontinuous jump {jump} across ±$1 boundary (expected < $1)"
        );
    },
);
