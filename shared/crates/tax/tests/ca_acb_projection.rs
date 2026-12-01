//! ACB projection per ITA § 54 + § 47(1) identical-properties pooling.
//!
//! Authority:
//!   - ITA § 54 — "adjusted cost base"
//!   - ITA § 47(1) — identical properties: pooled per-unit ACB

use domain::currency::{CAD, Currency};
use domain::id::MemberId;
use domain::quantity::{Quantity, Share};
use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::ca::acb::AcbProjection;

#[test]
fn carryover_rounds_the_combined_unit_cost_once_and_preserves_units() {
    // Each source cost is representable, but their sum needs rounding. The
    // exact pooled basis is 5 + 1.5e-28, which rounds to 5 + 2e-28 (ties/even).
    // Rounding the total first instead produces 5, or rejects the carryover.
    for reverse in [false, true] {
        let owners = [MemberId::new(), MemberId::new()];
        let mut acb = AcbProjection::<Share>::new();
        for (owner, basis) in owners.into_iter().zip([
            Decimal::from_str_exact("0.0000000000000000000000000003").unwrap(),
            Decimal::TEN,
        ]) {
            acb.observe_buy(
                owner,
                "A",
                Quantity::new(Decimal::ONE),
                Currency::new(basis),
            );
        }
        let (from, to) = if reverse {
            (owners[1], owners[0])
        } else {
            (owners[0], owners[1])
        };
        acb.carry_pool_cost(from, to, "A").unwrap();
        assert_eq!(acb.units(from, "A").amount(), Decimal::ZERO);
        assert_eq!(acb.units(to, "A").amount(), Decimal::TWO);
        assert_eq!(
            acb.acb_per_unit(to, "A").amount(),
            Decimal::from_str_exact("5.0000000000000000000000000002").unwrap()
        );
    }
}

#[test]
fn carryover_overflow_leaves_both_source_pools_unchanged() {
    let owners = [MemberId::new(), MemberId::new()];
    let mut acb = AcbProjection::<Share>::new();
    for owner in owners {
        acb.observe_buy(
            owner,
            "A",
            Quantity::new(Decimal::ONE),
            Currency::new(Decimal::MAX),
        );
    }
    let before = acb.clone();
    assert!(acb.carry_pool_cost(owners[0], owners[1], "A").is_err());
    assert_eq!(acb, before);
}

#[test]
fn acb_after_two_buys_at_different_prices() {
    // Buy 100 units @ $10 (pool: 100 units, ACB $10/u, total $1000).
    // Buy 100 units @ $20 (pool: 200 units, ACB $15/u, total $3000).
    // Identical properties (ITA § 47(1)) → weighted-average per-unit ACB.
    let owner = MemberId::new();
    let mut acb = AcbProjection::<Share>::new();
    acb.observe_buy(
        owner,
        "AAPL",
        Quantity::<Share>::new(Decimal::new(100, 0)),
        Currency::<CAD>::new(Decimal::new(10, 0)),
    );
    acb.observe_buy(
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
fn acb_after_partial_sale() {
    // Following the two buys above: sell 50 units @ $25.
    //   Proceeds      = 50 × $25  = $1250
    //   ACB consumed  = 50 × $15  = $750
    //   Raw gain      = $1250 − $750 = $500
    // Remaining pool: 150 units, per-unit ACB unchanged at $15
    // (ITA § 47(1) — identical properties re-average only on acquisition).
    let owner = MemberId::new();
    let mut acb = AcbProjection::<Share>::new();
    acb.observe_buy(
        owner,
        "AAPL",
        Quantity::<Share>::new(Decimal::new(100, 0)),
        Currency::<CAD>::new(Decimal::new(10, 0)),
    );
    acb.observe_buy(
        owner,
        "AAPL",
        Quantity::<Share>::new(Decimal::new(100, 0)),
        Currency::<CAD>::new(Decimal::new(20, 0)),
    );
    let realized = acb.observe_sell(
        owner,
        "AAPL",
        Quantity::<Share>::new(Decimal::new(50, 0)),
        Currency::<CAD>::new(Decimal::new(25, 0)),
    );
    assert_eq!(
        realized.proceeds,
        Currency::<CAD>::new(Decimal::new(1250, 0))
    );
    assert_eq!(realized.gain, Currency::<CAD>::new(Decimal::new(500, 0)));
    assert_eq!(
        acb.units(owner, "AAPL"),
        Quantity::<Share>::new(Decimal::new(150, 0))
    );
    assert_eq!(
        acb.acb_per_unit(owner, "AAPL"),
        Currency::<CAD>::new(Decimal::new(15, 0))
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
    acb.observe_buy(alice, "verified-property-A", units(100), cad(10));
    acb.observe_buy(alice, "verified-property-A", units(100), cad(20));
    acb.observe_buy(bob, "verified-property-A", units(100), cad(40));
    acb.observe_buy(alice, "verified-property-B", units(100), cad(90));
    assert_eq!(acb.acb_per_unit(alice, "verified-property-A"), cad(15));
    assert_eq!(acb.acb_per_unit(bob, "verified-property-A"), cad(40));
    assert_eq!(acb.acb_per_unit(alice, "verified-property-B"), cad(90));
    // Either custodian's sale uses Alice's common ACB; no spouse pooling.
    let sale = acb.observe_sell(alice, "verified-property-A", units(50), cad(25));
    assert_eq!(sale.gain, cad(500));
    assert_eq!(acb.units(alice, "verified-property-A"), units(150));
    assert_eq!(acb.total_acb(alice, "verified-property-A"), cad(2250));
    assert_eq!(acb.total_acb(bob, "verified-property-A"), cad(4000));
    // Complete exit then a fresh acquisition must not resurrect old basis.
    acb.observe_sell(alice, "verified-property-A", units(150), cad(25));
    acb.observe_buy(alice, "verified-property-A", units(3), cad(7));
    assert_eq!(acb.acb_per_unit(alice, "verified-property-A"), cad(7));
}

#[test]
fn invalid_disposal_cannot_consume_another_owners_units() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    let alice = MemberId::new();
    let bob = MemberId::new();
    let mut acb = AcbProjection::<Share>::new();
    let units = |n| Quantity::<Share>::new(Decimal::from(n));
    let cad = |n| Currency::<CAD>::new(Decimal::from(n));
    acb.observe_buy(alice, "X", units(5), cad(10));
    acb.observe_buy(bob, "X", units(100), cad(20));
    for (quantity, proceeds) in [(6, 30), (0, 30), (-1, 30), (1, -1)] {
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                acb.observe_sell(alice, "X", units(quantity), cad(proceeds));
            }))
            .is_err()
        );
        assert_eq!(acb.units(alice, "X"), units(5));
        assert_eq!(acb.total_acb(alice, "X"), cad(50));
        assert_eq!(acb.units(bob, "X"), units(100));
    }
    for (quantity, cost) in [(0, 10), (-1, 10), (1, -1)] {
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                acb.observe_buy(alice, "X", units(quantity), cad(cost));
            }))
            .is_err()
        );
        assert_eq!(acb.units(alice, "X"), units(5));
        assert_eq!(acb.total_acb(alice, "X"), cad(50));
    }
}

proptest! {
    /// ACB conservation across random trade sequences.
    ///
    /// Invariant:
    ///     current_total_acb == sum_buy_dollars − sum_acb_consumed
    /// where `acb_consumed = sell_units × per_unit_acb_at_time_of_sale`.
    ///
    /// Per ITA § 47(1), per-unit ACB does **not** change on partial sale,
    /// so snapshotting it before the sell is conceptually the same as
    /// after; we snapshot before for clarity.
    #[test]
    fn acb_conservation_holds_across_random_trades(
        seed in any::<u64>(),
        n_trades in 1usize..20,
    ) {
        use rand::{Rng, SeedableRng};
        let mut rng = rand::rngs::StdRng::seed_from_u64(seed);
        let mut acb = AcbProjection::<Share>::new();
        let owner = MemberId::new();

        let mut total_buy_dollars = Currency::<CAD>::zero();
        let mut total_acb_consumed = Currency::<CAD>::zero();

        for _ in 0..n_trades {
            let units = Quantity::<Share>::new(Decimal::new(rng.gen_range(1..100), 0));
            let price = Currency::<CAD>::new(Decimal::new(rng.gen_range(1..100), 0));
            let do_buy = rng.gen_bool(0.7) || acb.units(owner, "X").amount().is_zero();

            if do_buy {
                acb.observe_buy(owner, "X", units, price);
                total_buy_dollars = total_buy_dollars + price * units;
            } else {
                let available = Quantity::new(acb.units(owner, "X").amount().to_decimal().unwrap());
                let sell_units = std::cmp::min(units, available);
                if sell_units.amount() > Decimal::ZERO {
                    // Snapshot per-unit ACB BEFORE the sell (unchanged after
                    // per § 47(1) — snapshot is for invariant clarity).
                    let per_unit_before = acb.acb_per_unit(owner, "X");
                    acb.observe_sell(owner, "X", sell_units, price);
                    total_acb_consumed = total_acb_consumed + per_unit_before * sell_units;
                }
            }
        }

        let current_total = acb.total_acb(owner, "X");
        let invariant = total_buy_dollars - total_acb_consumed;
        let eps = Decimal::new(1, 2); // $0.01 tolerance for Decimal rounding
        prop_assert!(
            (current_total.amount() - invariant.amount()).abs() < eps,
            "current_total={}, invariant={}, total_buy_dollars={}, total_acb_consumed={}",
            current_total.amount(), invariant.amount(),
            total_buy_dollars.amount(), total_acb_consumed.amount()
        );
    }
}
