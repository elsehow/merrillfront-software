//! Worked cases with invented numbers for the company steps in
//! `books::companies`. One share is 10 units and worth 10 dollars.

use books::choice::{Offer, Rank, CENT};
use books::companies::{trim, Companies, Terms, WHOLE};

const UNIT: u64 = 10;
const HALF: u64 = WHOLE / 2;

/// `left` units of `security`, whose cost is `apart` trillionths of its worth
/// away from it.
fn offer(at: usize, security: usize, left: u64, apart: u64) -> Offer {
    Offer {
        rank: Rank {
            under: left < UNIT,
            distance: apart as u128,
            short: false,
            acquired: 0,
            reference: at,
        },
        security,
        price: 100 * CENT,
        left,
        entire: true,
    }
}

/// Security 0 is a stock of company 0 and security 1 a fund that holds
/// company 1 alone; the benchmark holds half of each. The household has 140
/// dollars of company 0 and 60 of company 1: all its stock.
fn household() -> Companies {
    Companies {
        of: vec![vec![WHOLE, 0], vec![0, WHOLE]],
        direct: vec![Some(0), None],
        benchmark: vec![HALF, HALF],
        has: vec![14_000 * WHOLE as u128, 6_000 * WHOLE as u128],
        stock: 20_000,
        policy: 19_000,
    }
}

fn terms() -> Terms {
    Terms {
        price: 150_000_000_000,
        floor: 100_000_000_000,
        trading: 1_000_000_000,
        order: 500 * CENT,
        cap: Some(2_000),
        buys: true,
    }
}

/// Two shares of the stock at their cost and three a tenth from it.
fn stock() -> Vec<Offer> {
    vec![offer(0, 0, 20, 0), offer(1, 0, 30, 100_000_000_000)]
}

#[test]
fn the_band_the_excess_and_the_cap_each_take_the_cheapest_lot() {
    // One share is for bonds. Another at its cost is within the price for the
    // excess, the dearer lot is not. Company 0 is then 30 dollars above its
    // part, and two dearer shares bring it to the cap of 20.
    let sold = trim(&household(), &terms(), &stock(), UNIT, 1_000).unwrap();
    assert_eq!(sold.band, [10, 0]);
    assert_eq!(sold.chosen, [20, 0]);
    assert_eq!(sold.excess, [20, 0]);
    assert_eq!(sold.sold, [20, 20]);
    assert_eq!(sold.beyond, [false, false]);
}

#[test]
fn a_company_no_lot_can_bring_back_is_named_and_the_rest_goes_on() {
    // Only the lot at its cost is offered: company 0 stays 30 dollars above
    // and company 1 as far below, and no lot is left for either.
    let sold = trim(&household(), &terms(), &stock()[..1], UNIT, 1_000).unwrap();
    assert_eq!(sold.sold, [20]);
    assert_eq!(sold.beyond, [true, true]);
    // When the benchmark fund cannot be bought, only the band sells.
    let barred = Terms {
        buys: false,
        ..terms()
    };
    let sold = trim(&household(), &barred, &stock(), UNIT, 1_000).unwrap();
    assert_eq!(sold.sold, [10, 0]);
    assert_eq!(sold.beyond, [true, true]);
}

#[test]
fn a_security_sold_only_for_less_than_an_order_is_left_out() {
    let small = Terms {
        order: 2_001 * CENT,
        cap: None,
        ..terms()
    };
    let sold = trim(&household(), &small, &stock(), UNIT, 0).unwrap();
    assert_eq!(sold.chosen, [20, 0]);
    assert_eq!(sold.sold, [0, 0]);
    assert!(sold.beyond.is_empty());
    // So is what the band takes of it with the excess; the band then sells of
    // it only the share it needs, as no other security is left to sell.
    let sold = trim(&household(), &small, &stock(), UNIT, 1_000).unwrap();
    assert_eq!(sold.chosen, [20, 0]);
    assert_eq!(sold.excess, [0, 0]);
    assert_eq!(sold.sold, [10, 0]);
}

#[test]
fn the_band_sells_more_of_a_large_order_instead_of_a_small_one() {
    // The band takes the one share of the stock, for its excess, and four of
    // the fund. The stock's order is too small: the fund gives a fifth share.
    let offers = [offer(0, 0, 10, 0), offer(1, 1, 60, 100_000_000_000)];
    let terms = Terms {
        order: 3_000 * CENT,
        cap: None,
        ..terms()
    };
    let sold = trim(&household(), &terms, &offers, UNIT, 5_000).unwrap();
    assert_eq!(sold.band, [10, 40]);
    assert_eq!(sold.excess, [0, 40]);
    assert_eq!(sold.enough, [0, 50]);
    assert_eq!(sold.sold, [0, 50]);
}

#[test]
fn when_every_order_is_small_the_band_sells_the_security_that_brings_the_most() {
    // Two shares of the stock and three of the fund are each less than an
    // order. The fund alone brings the three the band needs.
    let offers = [offer(0, 0, 20, 0), offer(1, 1, 30, 100_000_000_000)];
    let terms = Terms {
        order: 10_000 * CENT,
        cap: None,
        ..terms()
    };
    let sold = trim(&household(), &terms, &offers, UNIT, 3_000).unwrap();
    assert_eq!(sold.band, [20, 10]);
    assert_eq!(sold.excess, [0, 0]);
    assert_eq!(sold.sold, [0, 30]);
    // Of two that bring enough, the one nearest its cost.
    let sold = trim(&household(), &terms, &offers, UNIT, 2_000).unwrap();
    assert_eq!(sold.sold, [20, 0]);
    // A lot held back has nothing left: nearer its cost than any other, it does
    // not make the fund the nearest.
    let held = Offer {
        left: 0,
        entire: false,
        ..offer(0, 1, 20, 0)
    };
    let [stock, fund] = [
        offer(1, 0, 20, 50_000_000_000),
        offer(2, 1, 30, 100_000_000_000),
    ];
    let sold = trim(&household(), &terms, &[held, stock, fund], UNIT, 2_000).unwrap();
    assert_eq!(sold.sold, [0, 20, 0]);
    // When it is not enough the band stays short.
    let sold = trim(&household(), &terms, &offers, UNIT, 4_000).unwrap();
    assert_eq!(sold.band, [20, 20]);
    assert_eq!(sold.sold, [0, 30]);
}

#[test]
fn past_the_excess_the_band_sells_the_lots_nearest_their_cost() {
    // Every lot is of the fund that lacks no company: none removes excess.
    let fund = [offer(0, 1, 20, 0), offer(1, 1, 30, 100_000_000_000)];
    let free = Terms {
        cap: None,
        ..terms()
    };
    let sold = trim(&household(), &free, &fund, UNIT, 2_500).unwrap();
    assert_eq!(sold.band, [20, 10]);
    assert_eq!(sold.sold, [20, 10]);
}

#[test]
fn a_figure_that_does_not_fit_gives_nothing() {
    assert!(trim(&household(), &terms(), &stock(), UNIT, u64::MAX).is_none());
    let huge = Companies {
        has: vec![u128::MAX, 0],
        ..household()
    };
    assert!(trim(&huge, &terms(), &stock(), UNIT, 1_000).is_none());
}
