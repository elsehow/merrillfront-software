//! ACB projection per ITA § 54 + § 47(1) identical-properties pooling.
//!
//! Authority:
//!   - ITA § 54 — "adjusted cost base"
//!   - ITA § 47(1) — identical properties: pooled per-unit ACB

use domain::currency::{CAD, Currency};
use domain::id::MemberId;
use domain::quantity::{Quantity, Share};
use rust_decimal::Decimal;
use tax::ca::acb::AcbProjection;

fn buy(
    acb: &mut AcbProjection<Share>,
    owner: MemberId,
    security: &str,
    units: Quantity<Share>,
    unit_cost: Currency<CAD>,
) {
    acb.observe_exact_cost(owner, security, units.into(), unit_cost * units);
}

#[test]
fn acb_after_two_buys_at_different_prices() {
    // Buy 100 units @ $10 (pool: 100 units, ACB $10/u, total $1000).
    // Buy 100 units @ $20 (pool: 200 units, ACB $15/u, total $3000).
    // Identical properties (ITA § 47(1)) → weighted-average per-unit ACB.
    let owner = MemberId::new();
    let mut acb = AcbProjection::<Share>::new();
    buy(
        &mut acb,
        owner,
        "AAPL",
        Quantity::<Share>::new(Decimal::new(100, 0)),
        Currency::<CAD>::new(Decimal::new(10, 0)),
    );
    buy(
        &mut acb,
        owner,
        "AAPL",
        Quantity::<Share>::new(Decimal::new(100, 0)),
        Currency::<CAD>::new(Decimal::new(20, 0)),
    );
    assert_eq!(
        acb.units(owner, "AAPL"),
        Quantity::<Share>::new(Decimal::new(200, 0))
    );
    assert_eq!(
        acb.acb_per_unit(owner, "AAPL"),
        Currency::<CAD>::new(Decimal::new(15, 0))
    );
    assert_eq!(
        acb.total_acb(owner, "AAPL"),
        Currency::<CAD>::new(Decimal::new(3000, 0))
    );
}

#[test]
fn identical_property_is_pooled_for_one_taxpayer_not_the_household() {
    let alice = MemberId::new();
    let bob = MemberId::new();
    let mut acb = AcbProjection::<Share>::new();
    let units = |n| Quantity::<Share>::new(Decimal::from(n));
    let cad = |n| Currency::<CAD>::new(Decimal::from(n));
    // Two custodians' purchases map to Alice, not to two account IDs.
    buy(&mut acb, alice, "verified-property-A", units(100), cad(10));
    buy(&mut acb, alice, "verified-property-A", units(100), cad(20));
    buy(&mut acb, bob, "verified-property-A", units(100), cad(40));
    buy(&mut acb, alice, "verified-property-B", units(100), cad(90));
    assert_eq!(acb.acb_per_unit(alice, "verified-property-A"), cad(15));
    assert_eq!(acb.acb_per_unit(bob, "verified-property-A"), cad(40));
    assert_eq!(acb.acb_per_unit(alice, "verified-property-B"), cad(90));
    assert_eq!(acb.total_acb(alice, "verified-property-A"), cad(3000));
    assert_eq!(acb.total_acb(bob, "verified-property-A"), cad(4000));
}

#[test]
fn invalid_acquisition_cannot_change_the_pool() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    let alice = MemberId::new();
    let bob = MemberId::new();
    let mut acb = AcbProjection::<Share>::new();
    let units = |n| Quantity::<Share>::new(Decimal::from(n));
    let cad = |n| Currency::<CAD>::new(Decimal::from(n));
    buy(&mut acb, alice, "X", units(5), cad(10));
    buy(&mut acb, bob, "X", units(100), cad(20));
    for (quantity, cost) in [(0, 10), (-1, 10), (1, -1)] {
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                buy(&mut acb, alice, "X", units(quantity), cad(cost));
            }))
            .is_err()
        );
        assert_eq!(acb.units(alice, "X"), units(5));
        assert_eq!(acb.total_acb(alice, "X"), cad(50));
        assert_eq!(acb.units(bob, "X"), units(100));
    }
}
