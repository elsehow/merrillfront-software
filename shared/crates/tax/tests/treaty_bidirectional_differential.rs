//! Differential bidirectional FTC test.
//!
//! Authority: US-Canada Treaty Article XXIV (mutual relief from
//! double taxation); IRC §904; ITA §126(1).
//!
//! Property: total household tax = max(T_us_raw, T_ca_raw) regardless
//! of which jurisdiction's FTC is computed first. The treaty's
//! bidirectional FTC mechanism ensures no double taxation AND no
//! under-collection — the higher of the two jurisdiction-rate taxes
//! is what gets paid.
//!
//! Algebra:
//!   Path A (US-first, CA claims FTC):
//!     total_a = T_us_raw + (T_ca_raw - min(T_us_raw, T_ca_raw))
//!             = T_us_raw + max(0, T_ca_raw - T_us_raw)
//!             = max(T_us_raw, T_ca_raw)
//!   Path B (CA-first, US claims FTC):
//!     total_b = T_ca_raw + (T_us_raw - min(T_ca_raw, T_us_raw))
//!             = T_ca_raw + max(0, T_us_raw - T_ca_raw)
//!             = max(T_us_raw, T_ca_raw)
//!
//! Both totals reduce to `max(T_us_raw, T_ca_raw)`, so the household's
//! liability is invariant to compute order.

use domain::currency::{CAD, Currency, USD};
use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::ca::federal::compute_federal_tax_net;
use tax::treaty::article_xxiv::compute_ftc;
use tax::us::federal::{FilingStatus, compute_ordinary_tax};

/// Total household tax via Path A: US is "source" / first-collector,
/// CA (residence) claims an FTC for the US-paid amount.
fn total_path_a(us_raw: Decimal, ca_raw: Decimal) -> Decimal {
    let ca_ftc = compute_ftc(Currency::<USD>::new(us_raw), Currency::<USD>::new(ca_raw)).amount();
    let ca_after_ftc = ca_raw - ca_ftc;
    us_raw + ca_after_ftc
}

/// Total household tax via Path B: CA is "source" / first-collector,
/// US (residence) claims an FTC for the CA-paid amount.
fn total_path_b(us_raw: Decimal, ca_raw: Decimal) -> Decimal {
    let us_ftc = compute_ftc(Currency::<USD>::new(ca_raw), Currency::<USD>::new(us_raw)).amount();
    let us_after_ftc = us_raw - us_ftc;
    ca_raw + us_after_ftc
}

#[test]
fn bidirectional_ftc_consistent_when_ca_higher() {
    // Realistic dual-filer 2026 MFJ with $195K combined income, CA-resident.
    // US side: AGI $195K - std_ded $32,200 = taxable $162,800.
    // CA side: net federal tax = brackets($195K) - BPA credit.
    //
    // Compute via engine (don't hard-code; let engine produce the raw values).
    let combined_income = Decimal::new(195_000, 0);
    let us_taxable = combined_income - Decimal::new(32_200, 0);
    let us_raw = compute_ordinary_tax(
        Currency::<USD>::new(us_taxable),
        FilingStatus::MarriedJoint,
        2026,
    )
    .expect("MFJ 2026 brackets vendored")
    .amount();

    // CA federal net tax on full combined income (BPA applied internally).
    let ca_raw = compute_federal_tax_net(Currency::<CAD>::new(combined_income), 2026)
        .expect("CA 2026 brackets vendored")
        .amount();

    // CA federal is higher than US federal at this income level (the
    // 20.5%/26% Canadian middle brackets exceed the US 22% with a much
    // smaller standard-deduction equivalent).
    assert!(
        ca_raw > us_raw,
        "test scenario expects CA > US; got us={us_raw}, ca={ca_raw}"
    );

    let a = total_path_a(us_raw, ca_raw);
    let b = total_path_b(us_raw, ca_raw);
    let diff = (a - b).abs();
    assert!(
        diff < Decimal::new(1, 0),
        "Path A {a} vs Path B {b} diverge by {diff}"
    );

    // Both equal max(us_raw, ca_raw) = ca_raw in this case.
    assert_eq!(a, ca_raw);
    assert_eq!(b, ca_raw);
}

#[test]
fn bidirectional_ftc_consistent_when_us_higher() {
    // Synthetic case where US > CA. With realistic 2026 schedules CA federal
    // typically exceeds US federal at most incomes; hand-set values let us
    // exercise the opposite branch of the algebra.
    let us_raw = Decimal::new(30_000, 0);
    let ca_raw = Decimal::new(20_000, 0);

    let a = total_path_a(us_raw, ca_raw);
    let b = total_path_b(us_raw, ca_raw);
    assert_eq!(a, b);
    assert_eq!(a, Decimal::new(30_000, 0)); // = max
}

#[test]
fn bidirectional_ftc_consistent_when_equal() {
    // Symmetric: T_us_raw == T_ca_raw; both paths give the same total
    // (= the common raw value), and one jurisdiction's FTC exactly
    // wipes out its tax.
    let us_raw = Decimal::new(15_000, 0);
    let ca_raw = Decimal::new(15_000, 0);

    let a = total_path_a(us_raw, ca_raw);
    let b = total_path_b(us_raw, ca_raw);
    assert_eq!(a, b);
    assert_eq!(a, Decimal::new(15_000, 0));
}

proptest! {
    /// Property test over a wide range of synthetic raw values:
    /// total household tax is path-invariant and equals
    /// max(T_us_raw, T_ca_raw).
    #[test]
    fn bidirectional_ftc_proptest_via_synthetic_values(
        us in 0u32..1_000_000,
        ca in 0u32..1_000_000,
    ) {
        let us_raw = Decimal::new(us as i64, 0);
        let ca_raw = Decimal::new(ca as i64, 0);
        let a = total_path_a(us_raw, ca_raw);
        let b = total_path_b(us_raw, ca_raw);
        prop_assert_eq!(a, b);
        prop_assert_eq!(a, std::cmp::max(us_raw, ca_raw));
    }
}
