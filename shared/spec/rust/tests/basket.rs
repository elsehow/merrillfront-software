//! Worked cases with invented numbers for the sale and purchase checks in
//! `books::basket`. One share is 10 units here, so 25 units is two and a half
//! shares.

use books::basket::{
    band_shortfall, check_buys, check_losses, check_sales, outside, Bought, HeldLot, Loss, Related,
    Sale, Sold,
};

const UNIT: u64 = 10;

fn sold(lot: usize, units: u64) -> Sold {
    Sold { lot, units }
}

/// Three lots: two of security 7 (30 and 20 units) and one of security 8 (50).
fn lots() -> ([u64; 3], [usize; 3]) {
    ([30, 20, 50], [7, 7, 8])
}

#[test]
fn whole_and_partial_sales_of_whole_shares_are_admissible() {
    let (held, of) = lots();
    assert_eq!(check_sales(&held, &of, UNIT, &[]), (0, 0));
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(0, 10), sold(2, 50)]),
        (0, 0)
    );
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(1, 20), sold(0, 30)]),
        (0, 0)
    );
}

#[test]
fn a_sale_that_names_no_lot_is_refused() {
    let (held, of) = lots();
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(0, 10), sold(3, 10)]),
        (1, 1)
    );
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(usize::MAX, 1)]),
        (1, 0)
    );
}

#[test]
fn rows_that_disagree_or_a_zero_unit_are_refused() {
    let (held, _) = lots();
    assert_eq!(check_sales(&held, &[7, 7], UNIT, &[sold(0, 10)]), (1, 0));
    assert_eq!(check_sales(&held, &[7, 7, 8], 0, &[]), (1, 0));
}

#[test]
fn a_lot_named_twice_is_refused_at_the_second_sale() {
    let (held, of) = lots();
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(2, 10), sold(0, 10), sold(2, 10)]),
        (2, 2)
    );
    // Even when the second sale would be empty: naming the lot again comes first.
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(1, 10), sold(1, 0)]),
        (2, 1)
    );
}

#[test]
fn a_sale_of_nothing_or_of_more_than_the_lot_holds_is_refused() {
    let (held, of) = lots();
    assert_eq!(check_sales(&held, &of, UNIT, &[sold(0, 0)]), (3, 0));
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(2, 10), sold(1, 21)]),
        (3, 1)
    );
    assert_eq!(check_sales(&held, &of, UNIT, &[sold(0, u64::MAX)]), (3, 0));
}

#[test]
fn part_of_a_share_needs_every_lot_of_the_security_sold_in_full() {
    let (held, of) = lots();
    // 25 units is part of a share, and lot 1 of the same security is not sold.
    assert_eq!(check_sales(&held, &of, UNIT, &[sold(0, 25)]), (4, 0));
    // Lot 1 is sold, but only in part.
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(0, 25), sold(1, 10)]),
        (4, 0)
    );
    // The same security in full: lot 0 sold in full at 30 units, lot 1 in full at 20.
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(0, 30), sold(1, 20)]),
        (0, 0)
    );
    // Lot 0 holds 25 units of a share and a half; selling it all with lot 1 is fine.
    assert_eq!(
        check_sales(&[25, 20], &[7, 7], UNIT, &[sold(0, 25), sold(1, 20)]),
        (0, 0)
    );
    // A lot of another security does not matter.
    assert_eq!(
        check_sales(&[25, 20], &[7, 8], UNIT, &[sold(0, 25)]),
        (0, 0)
    );
    // Lot 1 of the same security is not sold, though lot 2 of another is.
    assert_eq!(
        check_sales(&[25, 20, 50], &[7, 7, 8], UNIT, &[sold(2, 50), sold(0, 25)]),
        (4, 1)
    );
}

#[test]
fn the_first_partial_share_is_the_one_reported() {
    // Lots 1 and 3 are not sold in full, so the part-share sales of both
    // securities are refused. The earlier of the two sales is reported, whichever
    // security's lot comes first.
    let held = [25, 20, 15, 40];
    let of = [7, 7, 8, 8];
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(2, 15), sold(0, 25), sold(1, 10)]),
        (4, 0)
    );
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(1, 10), sold(0, 25), sold(2, 15)]),
        (4, 1)
    );
}

#[test]
fn the_earlier_reasons_come_before_the_part_share_reason() {
    let (held, of) = lots();
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(0, 25), sold(9, 1)]),
        (1, 1)
    );
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(0, 25), sold(0, 1)]),
        (2, 1)
    );
    assert_eq!(
        check_sales(&held, &of, UNIT, &[sold(0, 25), sold(1, 0)]),
        (3, 1)
    );
}

#[test]
fn a_lot_holding_nothing_cannot_be_sold_in_full() {
    assert_eq!(check_sales(&[25, 0], &[7, 7], UNIT, &[sold(0, 25)]), (4, 0));
}

fn loss(security: usize, day: u64) -> Loss {
    Loss { security, day }
}

#[test]
fn distinct_purchases_clear_of_every_bar_and_loss_are_admissible() {
    assert_eq!(check_buys(&[], &[], &[], 1000, 30), (0, 0));
    assert_eq!(
        check_buys(&[1, 2, 3], &[4], &[loss(5, 990), loss(1, 969)], 1000, 30),
        (0, 0)
    );
}

#[test]
fn a_barred_security_is_refused() {
    assert_eq!(check_buys(&[1, 4, 3], &[9, 4], &[], 1000, 30), (1, 1));
    // The bar comes before a loss on the same security.
    assert_eq!(check_buys(&[4], &[4], &[loss(4, 1000)], 1000, 30), (1, 0));
}

#[test]
fn a_loss_within_the_window_is_refused_on_both_boundary_days() {
    // The window is thirty days, both ends included, looking back only.
    assert_eq!(check_buys(&[1], &[], &[loss(1, 1000)], 1000, 30), (2, 0));
    assert_eq!(check_buys(&[1], &[], &[loss(1, 970)], 1000, 30), (2, 0));
    assert_eq!(check_buys(&[1], &[], &[loss(1, 969)], 1000, 30), (0, 0));
    // A loss dated after today is not a recent loss.
    assert_eq!(check_buys(&[1], &[], &[loss(1, 1001)], 1000, 30), (0, 0));
    // Another security's loss does not count.
    assert_eq!(check_buys(&[1], &[], &[loss(2, 1000)], 1000, 30), (0, 0));
    // A zero window admits only today.
    assert_eq!(check_buys(&[1], &[], &[loss(1, 999)], 1000, 0), (0, 0));
    assert_eq!(check_buys(&[1], &[], &[loss(1, 1000)], 1000, 0), (2, 0));
}

#[test]
fn a_loss_is_found_among_many() {
    let losses = [loss(5, 1000), loss(6, 100), loss(1, 5), loss(1, 995)];
    assert_eq!(check_buys(&[2, 1], &[], &losses, 1000, 30), (2, 1));
}

#[test]
fn a_second_purchase_of_a_security_is_refused() {
    assert_eq!(check_buys(&[1, 2, 1], &[], &[], 1000, 30), (3, 2));
    assert_eq!(check_buys(&[2, 2], &[], &[], 1000, 30), (3, 1));
}

#[test]
fn extreme_days_do_not_overflow() {
    assert_eq!(
        check_buys(&[1], &[], &[loss(1, 0)], u64::MAX, u64::MAX),
        (2, 0)
    );
    assert_eq!(
        check_buys(&[1], &[], &[loss(1, 0)], u64::MAX, u64::MAX - 1),
        (0, 0)
    );
    assert_eq!(
        check_buys(&[1], &[], &[loss(1, u64::MAX)], 0, u64::MAX),
        (0, 0)
    );
}

// The loss check. Invented lots: lot 0 is security 1 in pool 10 acquired on day
// 1000, lot 1 is security 2 in pool 20 on day 500, lot 2 is security 3 in pool 30
// on day 500 and lot 3 is security 4 in pool 40 on day 100.
const TODAY: u64 = 1000;
const WINDOW: u64 = 31;

fn lots_held() -> [HeldLot; 4] {
    [
        HeldLot {
            security: 1,
            pool: 10,
            day: 1000,
        },
        HeldLot {
            security: 2,
            pool: 20,
            day: 500,
        },
        HeldLot {
            security: 3,
            pool: 30,
            day: 500,
        },
        HeldLot {
            security: 4,
            pool: 40,
            day: 100,
        },
    ]
}

/// A sale of `lot` that gains 100 in US dollars and has no Canadian result.
fn gain(lot: usize) -> Sale {
    Sale {
        lot,
        gross: 1000,
        commission: 10,
        cost: 890,
        canadian: false,
        ca_negative: false,
        ca_proceeds: 0,
        ca_cost0: 0,
        ca_cost1: 0,
        ca_cost2: 0,
    }
}

/// A sale of `lot` at a US loss of one cent, with no Canadian result.
fn us_loss(lot: usize) -> Sale {
    Sale {
        cost: 991,
        ..gain(lot)
    }
}

/// A sale of `lot` that gains in US dollars and has the Canadian proceeds and
/// costs given.
fn canadian(lot: usize, proceeds: u64, costs: [u64; 3]) -> Sale {
    Sale {
        canadian: true,
        ca_proceeds: proceeds,
        ca_cost0: costs[0],
        ca_cost1: costs[1],
        ca_cost2: costs[2],
        ..gain(lot)
    }
}

fn check(sales: &[Sale], buys: &[Bought], related: &[Related]) -> (u8, usize) {
    check_losses(sales, &lots_held(), buys, related, TODAY, WINDOW)
}

#[test]
fn gains_and_no_sales_are_admissible_beside_anything() {
    let everything = [
        Bought {
            security: 1,
            pool: 10,
        },
        Bought {
            security: 2,
            pool: 20,
        },
    ];
    assert_eq!(check(&[], &everything, &[]), (0, 0));
    assert_eq!(check(&[gain(0), gain(1)], &everything, &[]), (0, 0));
    // A Canadian result that gains in all three scenarios.
    assert_eq!(
        check(&[canadian(0, 500, [500, 400, 0])], &everything, &[]),
        (0, 0)
    );
}

#[test]
fn a_sale_that_names_no_lot_is_refused_whatever_it_is() {
    assert_eq!(check(&[gain(0), gain(4)], &[], &[]), (1, 1));
    assert_eq!(check(&[gain(usize::MAX)], &[], &[]), (1, 0));
    assert_eq!(check_losses(&[gain(0)], &[], &[], &[], 0, 0), (1, 0));
}

#[test]
fn a_gain_of_exactly_zero_is_not_a_loss() {
    // 1000 - 10 = 990: a cost of 990 is a gain of zero, 991 is a loss.
    let zero = Sale {
        cost: 990,
        ..gain(0)
    };
    let buys = [Bought {
        security: 1,
        pool: 10,
    }];
    assert_eq!(check(&[zero], &buys, &[]), (0, 0));
    assert_eq!(check(&[us_loss(0)], &buys, &[]), (2, 0));
    // A commission above the proceeds is a loss, with no cost at all.
    let fees = Sale {
        gross: 5,
        commission: 6,
        cost: 0,
        ..gain(0)
    };
    assert_eq!(check(&[fees], &buys, &[]), (2, 0));
    let even = Sale {
        gross: 6,
        commission: 6,
        cost: 0,
        ..gain(0)
    };
    assert_eq!(check(&[even], &buys, &[]), (0, 0));
}

#[test]
fn the_largest_amounts_neither_overflow_nor_panic() {
    let big = Sale {
        gross: u64::MAX,
        commission: u64::MAX,
        cost: u64::MAX,
        ..gain(0)
    };
    let buys = [Bought {
        security: 1,
        pool: 10,
    }];
    assert_eq!(check(&[big], &buys, &[]), (2, 0));
    let flat = Sale {
        gross: u64::MAX,
        commission: 0,
        cost: u64::MAX,
        ..gain(0)
    };
    assert_eq!(check(&[flat], &buys, &[]), (0, 0));
    assert_eq!(
        check_losses(&[big], &lots_held(), &[], &[], u64::MAX, u64::MAX),
        (3, 0)
    );
}

#[test]
fn a_loss_beside_a_purchase_of_its_security_is_refused() {
    let buys = [
        Bought {
            security: 9,
            pool: 90,
        },
        Bought {
            security: 2,
            pool: 91,
        },
    ];
    assert_eq!(check(&[gain(1), us_loss(1)], &buys, &[]), (2, 1));
    // The purchase of another security is no bar by itself.
    assert_eq!(check(&[us_loss(3)], &buys, &[]), (0, 0));
}

#[test]
fn a_purchase_of_the_pool_bars_only_a_canadian_loss() {
    let buys = [Bought {
        security: 9,
        pool: 20,
    }];
    // A US-only loss ignores the pool.
    assert_eq!(check(&[us_loss(1)], &buys, &[]), (0, 0));
    // A Canadian loss of the same lot is barred by it.
    assert_eq!(check(&[canadian(1, 100, [101, 0, 0])], &buys, &[]), (2, 0));
    // A US loss with a Canadian gain ignores the pool too.
    let mixed = Sale {
        cost: 991,
        ..canadian(1, 100, [100, 50, 0])
    };
    assert_eq!(check(&[mixed], &buys, &[]), (0, 0));
    // A US gain with a Canadian loss does not.
    assert_eq!(check(&[canadian(1, 100, [0, 0, 101])], &buys, &[]), (2, 0));
}

#[test]
fn each_canadian_cost_alone_makes_a_loss_and_equal_is_not() {
    let buys = [Bought {
        security: 9,
        pool: 20,
    }];
    assert_eq!(
        check(&[canadian(1, 100, [100, 100, 100])], &buys, &[]),
        (0, 0)
    );
    assert_eq!(check(&[canadian(1, 100, [101, 0, 0])], &buys, &[]), (2, 0));
    assert_eq!(check(&[canadian(1, 100, [0, 101, 0])], &buys, &[]), (2, 0));
    assert_eq!(check(&[canadian(1, 100, [0, 0, 101])], &buys, &[]), (2, 0));
}

#[test]
fn negative_canadian_proceeds_are_a_loss_even_beside_costs_of_zero() {
    let buys = [Bought {
        security: 9,
        pool: 20,
    }];
    let negative = Sale {
        ca_negative: true,
        ca_proceeds: 3,
        ..canadian(1, 0, [0, 0, 0])
    };
    assert_eq!(check(&[negative], &buys, &[]), (2, 0));
    // Proceeds of zero against costs of zero are a gain of zero.
    assert_eq!(check(&[canadian(1, 0, [0, 0, 0])], &buys, &[]), (0, 0));
    // A Canadian result that does not exist is not read, whatever its fields.
    let none = Sale {
        canadian: false,
        ..negative
    };
    assert_eq!(check(&[none], &buys, &[]), (0, 0));
}

#[test]
fn a_recent_lot_of_the_same_security_refuses_a_loss_and_the_sold_lot_counts() {
    // Lot 0 was acquired today, and is sold at a loss: the sold lot itself is recent.
    assert_eq!(check(&[us_loss(0)], &[], &[]), (3, 0));
    // Lot 1 is old, but a recent lot of its security is added.
    let mut lots = lots_held();
    assert_eq!(
        check_losses(&[us_loss(1)], &lots, &[], &[], TODAY, WINDOW),
        (0, 0)
    );
    lots[3].security = 2;
    lots[3].day = 990;
    assert_eq!(
        check_losses(&[us_loss(1)], &lots, &[], &[], TODAY, WINDOW),
        (3, 0)
    );
}

#[test]
fn the_window_reaches_exactly_its_radius_on_either_side() {
    let mut lots = lots_held();
    lots[3].security = 2;
    let sales = [us_loss(1)];
    let refused =
        |day: u64| check_losses(&sales, &lots_with(&lots, day), &[], &[], TODAY, WINDOW).0;
    assert_eq!(refused(TODAY - WINDOW), 3);
    assert_eq!(refused(TODAY - WINDOW - 1), 0);
    assert_eq!(refused(TODAY + WINDOW), 3);
    assert_eq!(refused(TODAY + WINDOW + 1), 0);
    assert_eq!(refused(TODAY), 3);
    // A window of zero reaches only today.
    let today = |day: u64| check_losses(&sales, &lots_with(&lots, day), &[], &[], TODAY, 0).0;
    assert_eq!(
        (today(TODAY), today(TODAY - 1), today(TODAY + 1)),
        (3, 0, 0)
    );
}

fn lots_with(lots: &[HeldLot; 4], day: u64) -> [HeldLot; 4] {
    let mut lots = *lots;
    lots[3].day = day;
    lots
}

#[test]
fn a_recent_lot_of_a_related_security_refuses_a_loss_one_way_only() {
    // Lot 3 (security 4, day 100) is made recent; security 2 is related to 4.
    let lots = lots_with(&lots_held(), 1010);
    let related = [Related { a: 2, b: 4 }];
    assert_eq!(
        check_losses(&[us_loss(1)], &lots, &[], &related, TODAY, WINDOW),
        (3, 0)
    );
    // Not the other way round, and not for a pair that is not listed.
    assert_eq!(
        check_losses(&[us_loss(2)], &lots, &[], &related, TODAY, WINDOW),
        (0, 0)
    );
    let swapped = [Related { a: 4, b: 2 }];
    assert_eq!(
        check_losses(&[us_loss(1)], &lots, &[], &swapped, TODAY, WINDOW),
        (0, 0)
    );
    // A related lot outside the window does not matter.
    let old = lots_with(&lots_held(), 100);
    assert_eq!(
        check_losses(&[us_loss(1)], &old, &[], &related, TODAY, WINDOW),
        (0, 0)
    );
}

#[test]
fn a_purchase_of_a_related_security_refuses_a_loss_one_way_only() {
    // Lot 1 is security 2. A purchase of security 5 bars its loss when the pair
    // lists the sold security first.
    let buys = [Bought {
        security: 5,
        pool: 50,
    }];
    let related = [Related { a: 2, b: 5 }];
    assert_eq!(check(&[us_loss(1)], &buys, &related), (2, 0));
    assert_eq!(check(&[us_loss(1)], &buys, &[]), (0, 0));
    assert_eq!(
        check(&[us_loss(1)], &buys, &[Related { a: 5, b: 2 }]),
        (0, 0)
    );
    // A gain is not refused, nor a loss on another security.
    assert_eq!(check(&[gain(1)], &buys, &related), (0, 0));
    assert_eq!(check(&[us_loss(2)], &buys, &related), (0, 0));
}

#[test]
fn a_recent_lot_of_the_pool_refuses_only_a_canadian_loss() {
    let mut lots = lots_held();
    lots[3].pool = 20;
    lots[3].day = 1005;
    assert_eq!(
        check_losses(&[us_loss(1)], &lots, &[], &[], TODAY, WINDOW),
        (0, 0)
    );
    let ca = canadian(1, 100, [101, 0, 0]);
    assert_eq!(check_losses(&[ca], &lots, &[], &[], TODAY, WINDOW), (3, 0));
}

#[test]
fn the_first_sale_that_is_refused_is_reported_with_its_reason() {
    let buys = [Bought {
        security: 2,
        pool: 91,
    }];
    // The first loss (lot 3, nothing recent) passes; the second is refused by a purchase;
    // the third (lot 0, recent) would be refused by a lot.
    assert_eq!(
        check(&[us_loss(3), gain(0), us_loss(1), us_loss(0)], &buys, &[]),
        (2, 2)
    );
    assert_eq!(
        check(&[us_loss(3), us_loss(0), us_loss(1)], &buys, &[]),
        (3, 1)
    );
    // A purchase comes before a recent lot for the same sale.
    let both = [Bought {
        security: 1,
        pool: 11,
    }];
    assert_eq!(check(&[us_loss(0)], &both, &[]), (2, 0));
}

// The band measure.
const HH: u64 = 1_000_000;

#[test]
fn inside_the_band_nothing_is_outside() {
    assert_eq!(outside(HH, 800_000, 780_000, 820_000), 0);
    assert_eq!(outside(HH, 780_000, 780_000, 820_000), 0);
    assert_eq!(outside(HH, 820_000, 780_000, 820_000), 0);
    assert_eq!(outside(0, 0, 780_000, 820_000), 0);
}

#[test]
fn outside_is_the_least_amount_to_add_or_remove() {
    assert_eq!(outside(HH, 779_999, 780_000, 820_000), 1);
    assert_eq!(outside(HH, 700_000, 780_000, 820_000), 80_000);
    assert_eq!(outside(HH, 820_001, 780_000, 820_000), 1);
    assert_eq!(outside(HH, 900_000, 780_000, 820_000), 80_000);
    // A fraction rounds up to the next whole unit: 0.3 of a unit below.
    assert_eq!(outside(3, 0, 100_000, 900_000), 1);
    assert_eq!(outside(7, 8, 100_000, 900_000), 2);
    // Stock above the household: all of it above the band.
    assert_eq!(outside(10, 100, 0, 1_000_000), 90);
}

#[test]
fn a_bound_out_of_order_or_over_one_million_is_read_as_stated() {
    // An upper bound over one million is one million; a lower bound over the
    // upper bound is the upper bound.
    assert_eq!(outside(100, 50, 0, 5_000_000), 0);
    assert_eq!(outside(100, 150, 0, 5_000_000), 50);
    assert_eq!(outside(100, 50, 900_000, 800_000), 30);
    assert_eq!(outside(100, 95, 900_000, 800_000), 15);
    assert_eq!(outside(100, 50, u32::MAX, u32::MAX), 50);
}

#[test]
fn the_largest_amounts_have_no_overflow_and_the_distance_fits() {
    assert_eq!(outside(u64::MAX, 0, u32::MAX, u32::MAX), u64::MAX);
    assert_eq!(outside(u64::MAX, u64::MAX, 0, 0), u64::MAX);
    assert_eq!(outside(u64::MAX, u64::MAX, 0, 1_000_000), 0);
    assert_eq!(outside(0, u64::MAX, 0, 1_000_000), u64::MAX);
}

#[test]
fn after_trading_the_band_is_the_destinations_when_stock_opened_outside_the_triggers() {
    let band = |opening: u64, closing: u64| {
        band_shortfall(HH, opening, closing, 780_000, 790_000, 810_000, 820_000)
    };
    // Opened above the upper trigger: closing between destination and trigger is outside.
    assert_eq!(band(900_000, 815_000), 5_000);
    assert_eq!(band(900_000, 810_000), 0);
    assert_eq!(band(900_000, 785_000), 5_000);
    // Opened below the lower trigger.
    assert_eq!(band(700_000, 789_999), 1);
    assert_eq!(band(700_000, 790_000), 0);
    // Opened on a trigger or inside: the triggers apply.
    assert_eq!(band(820_000, 815_000), 0);
    assert_eq!(band(780_000, 770_000), 10_000);
    assert_eq!(band(800_000, 830_000), 10_000);
    assert_eq!(band(800_000, 800_000), 0);
    // One unit past the trigger is outside it.
    assert_eq!(band(820_001, 815_000), 5_000);
    assert_eq!(band(779_999, 785_000), 5_000);
}
