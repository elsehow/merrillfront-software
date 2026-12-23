//! Worked cases with invented numbers for the order of a walk and the walk
//! itself in `books::choice`. One share is 10 units here, and money is in
//! cents.

use books::choice::{distance, rank, reached_before, walk, whole_shares, Item, Lot, Rank};

const UNIT: u64 = 10;

/// `units` at 700 cents a share, bought for `cost` cents.
fn lot(units: u64, cost: u128, short: bool, acquired: u64) -> Lot {
    Lot {
        security: 0,
        bond: false,
        units,
        price: 70,
        cost,
        short,
        acquired,
    }
}

/// An invented sleeve. The distances from cost, in the order of the list: a
/// gain of 1/7, a loss of 1/7 held short-term, 3/70, a loss of 1/7 held
/// long-term and older than the first, and half a share at its cost.
fn sleeve() -> [Lot; 5] {
    [
        lot(30, 1_800, false, 200),
        lot(20, 1_600, true, 900),
        lot(40, 2_680, false, 300),
        lot(10, 800, false, 100),
        lot(5, 350, false, 50),
    ]
}

fn ranks() -> Vec<Rank> {
    (0..5)
        .map(|at| rank(sleeve()[at], UNIT, at).unwrap())
        .collect()
}

/// The whole shares of the first four lots; the fifth has none.
fn items() -> Vec<Item> {
    assert!(whole_shares(sleeve()[4], UNIT, 4).is_none());
    (0..4)
        .map(|at| whole_shares(sleeve()[at], UNIT, at).unwrap())
        .collect()
}

const ORDER: [usize; 4] = [2, 3, 0, 1];

#[test]
fn a_distance_is_in_trillionths_of_the_worth_rounded_down() {
    assert_eq!(distance(700, 600), Some(142_857_142_857));
    assert_eq!(distance(700, 800), Some(142_857_142_857));
    assert_eq!(distance(700, 700), Some(0));
    assert_eq!(distance(1, 3), Some(2_000_000_000_000));
    assert_eq!(distance(0, 3), None);
    assert_eq!(distance(u128::MAX, 0), None);
    assert_eq!(distance(1, u128::MAX), None);
}

#[test]
fn equal_costs_tie_whatever_the_lots_sizes() {
    let one = rank(lot(10, 600, false, 1), UNIT, 0).unwrap();
    let many = rank(lot(70, 4_200, false, 1), UNIT, 1).unwrap();
    assert_eq!(one.distance, many.distance);
}

#[test]
fn a_walk_reaches_the_nearest_then_long_term_then_the_oldest_and_parts_last() {
    let ranks = ranks();
    let mut order: Vec<usize> = (0..5).collect();
    order.sort_by(|a, b| {
        if reached_before(ranks[*a], ranks[*b]) {
            std::cmp::Ordering::Less
        } else {
            std::cmp::Ordering::Greater
        }
    });
    assert_eq!(order, [2, 3, 0, 1, 4]);
    assert!(!reached_before(ranks[0], ranks[0]));
}

#[test]
fn lots_alike_in_everything_go_by_reference() {
    let a = rank(lot(10, 600, false, 1), UNIT, 3).unwrap();
    let b = rank(lot(10, 600, false, 1), UNIT, 4).unwrap();
    assert!(reached_before(a, b));
    assert!(!reached_before(b, a));
}

#[test]
fn a_walk_stops_at_the_first_share_that_is_enough() {
    let items = items();
    // Four shares are worth 2,800, one more 3,500.
    assert_eq!(walk(&items, &ORDER, 0), Some(vec![0, 0, 0, 0]));
    assert_eq!(walk(&items, &ORDER, 1), Some(vec![0, 0, 1, 0]));
    assert_eq!(walk(&items, &ORDER, 2_100), Some(vec![0, 0, 3, 0]));
    assert_eq!(walk(&items, &ORDER, 2_101), Some(vec![0, 0, 4, 0]));
    assert_eq!(walk(&items, &ORDER, 3_501), Some(vec![1, 0, 4, 1]));
    // Everything is worth 7,000.
    assert_eq!(walk(&items, &ORDER, 7_000), Some(vec![3, 2, 4, 1]));
    assert_eq!(walk(&items, &ORDER, 9_000), Some(vec![3, 2, 4, 1]));
}

#[test]
fn the_last_share_brings_its_part_along() {
    let mut items = items();
    items[2].last = 350;
    // Four shares and the half come to 3,150, so nothing more is needed.
    assert_eq!(walk(&items, &ORDER, 3_150), Some(vec![0, 0, 4, 0]));
    assert_eq!(walk(&items, &ORDER, 3_151), Some(vec![0, 0, 4, 1]));
}

#[test]
fn an_order_that_is_not_the_walks_gives_nothing() {
    let items = items();
    for order in [
        &[2, 0, 3, 1][..],
        &[2, 3, 0],
        &[2, 3, 0, 0],
        &[2, 3, 0, 4],
        &[2, 2, 0, 1],
    ] {
        assert_eq!(walk(&items, order, 1), None);
    }
}

#[test]
fn a_figure_that_does_not_fit_gives_nothing() {
    let mut items = items();
    items[2].each = u128::MAX;
    assert_eq!(walk(&items, &ORDER, u128::MAX), Some(vec![0, 0, 1, 0]));
    items[2].each = u128::MAX / 2;
    assert_eq!(walk(&items, &ORDER, u128::MAX), Some(vec![0, 0, 3, 0]));
    items[2].each = u128::MAX / 4;
    items[2].last = u128::MAX;
    assert_eq!(walk(&items, &ORDER, u128::MAX), None);
    items[2].count = 0;
    assert_eq!(walk(&items, &ORDER, 1), None);
}
