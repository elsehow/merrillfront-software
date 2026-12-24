//! Worked cases with invented numbers for the order of a walk and the walk
//! itself in `books::choice`. One share is 10 units here, and money is in
//! cents.

use books::broker_cash::{Bought, Charges, Quote};
use books::choice::{
    asked, brings, could_lose, distance, exchange, invest, needs, order, purchases, raise, rank,
    reached_before, sell_down, set_aside, shift, split_spare, turns, units_sold, walk,
    whole_shares, Holding, Item, Lot, Offer, Rank, Sheltered, Sold, Spend, CENT,
};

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

/// The whole shares of the first four lots, in the order of a walk: the third,
/// the fourth, the first and the second. The fifth has none.
fn items() -> Vec<Item> {
    assert!(whole_shares(sleeve()[4], UNIT, 4).is_none());
    [2, 3, 0, 1]
        .into_iter()
        .map(|at| whole_shares(sleeve()[at], UNIT, at).unwrap())
        .collect()
}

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
    assert_eq!(walk(&items, 0), Some(vec![0, 0, 0, 0]));
    assert_eq!(walk(&items, 1), Some(vec![1, 0, 0, 0]));
    assert_eq!(walk(&items, 2_100), Some(vec![3, 0, 0, 0]));
    assert_eq!(walk(&items, 2_101), Some(vec![4, 0, 0, 0]));
    assert_eq!(walk(&items, 3_501), Some(vec![4, 1, 1, 0]));
    // Everything is worth 7,000.
    assert_eq!(walk(&items, 7_000), Some(vec![4, 1, 3, 2]));
    assert_eq!(walk(&items, 9_000), Some(vec![4, 1, 3, 2]));
    assert_eq!(walk(&[], 1), Some(vec![]));
}

#[test]
fn the_last_share_brings_its_part_along() {
    let mut items = items();
    items[0].last = 350;
    // Four shares and the half come to 3,150, so nothing more is needed.
    assert_eq!(walk(&items, 3_150), Some(vec![4, 0, 0, 0]));
    assert_eq!(walk(&items, 3_151), Some(vec![4, 1, 0, 0]));
}

#[test]
fn items_out_of_order_or_repeated_give_nothing() {
    let [a, b, c, d] = items()[..] else {
        panic!("four lots have a whole share")
    };
    for wrong in [[b, a, c, d], [a, b, d, c], [a, a, b, c]] {
        assert_eq!(walk(&wrong, 1), None);
    }
}

#[test]
fn a_figure_that_does_not_fit_gives_nothing() {
    let mut items = items();
    items[0].each = u128::MAX;
    assert_eq!(walk(&items, u128::MAX), Some(vec![1, 0, 0, 0]));
    items[0].each = u128::MAX / 2;
    assert_eq!(walk(&items, u128::MAX), Some(vec![3, 0, 0, 0]));
    items[0].each = u128::MAX / 4;
    items[0].last = u128::MAX;
    assert_eq!(walk(&items, u128::MAX), None);
    // An item with no piece is passed by, unless it would bring something.
    items[0].count = 0;
    assert_eq!(walk(&items, 1), None);
    items[0].last = 0;
    assert_eq!(walk(&items, 1), Some(vec![0, 1, 0, 0]));
}

/// An invented sleeve in the order of its walk, one share worth 100: two
/// shares and a half of a security, three shares of another, a share and four
/// tenths of the first, and half a share of a third.
fn offers() -> Vec<Offer> {
    let offer = |at: usize, security, left| Offer {
        rank: Rank {
            under: left < UNIT,
            distance: 0,
            short: false,
            acquired: 0,
            reference: at,
        },
        security,
        price: 10,
        left,
        entire: true,
    };
    vec![
        offer(0, 0, 25),
        offer(1, 1, 30),
        offer(2, 0, 14),
        offer(3, 2, 5),
    ]
}

#[test]
fn the_last_whole_share_of_a_security_brings_all_its_parts() {
    let offers = offers();
    let sold = |need| sell_down(&offers, UNIT, need).unwrap();
    assert_eq!(sold(0), [0, 0, 0, 0]);
    assert_eq!(sold(101), [20, 0, 0, 0]);
    assert_eq!(sold(500), [20, 30, 0, 0]);
    // The share of the third lot brings its four tenths and the first's half.
    assert_eq!(sold(501), [25, 30, 14, 0]);
    assert_eq!(sold(690), [25, 30, 14, 0]);
    // A security with no whole share goes as one piece, after all the others.
    assert_eq!(sold(691), [25, 30, 14, 5]);
    assert_eq!(sold(10_000), [25, 30, 14, 5]);
}

#[test]
fn a_security_with_a_lot_that_may_not_go_entire_keeps_its_parts() {
    let mut offers = offers();
    offers[0].entire = false;
    offers[3].entire = false;
    assert_eq!(sell_down(&offers, UNIT, 10_000), Some(vec![20, 30, 10, 0]));
    assert_eq!(
        units_sold(&offers, UNIT, &[2, 0, 1, 0]),
        Some(vec![20, 0, 10, 0])
    );
}

#[test]
fn a_sale_of_the_last_whole_share_alone_brings_the_parts_too() {
    let mut offers = offers();
    offers[0].left = 5;
    assert_eq!(
        units_sold(&offers, UNIT, &[0, 0, 1, 0]),
        Some(vec![5, 0, 14, 0])
    );
    assert_eq!(
        units_sold(&offers, UNIT, &[0, 1, 0, 0]),
        Some(vec![0, 10, 0, 0])
    );
    assert_eq!(
        units_sold(&offers, UNIT, &[0, 0, 0, 0]),
        Some(vec![0, 0, 0, 0])
    );
    assert_eq!(units_sold(&offers, 0, &[0, 0, 0, 0]), None);
    assert_eq!(units_sold(&offers, UNIT, &[0]), None);
    assert_eq!(units_sold(&offers, UNIT, &[u64::MAX, 0, 0, 0]), None);
}

#[test]
fn a_sleeve_out_of_order_or_too_dear_is_not_sold() {
    let mut wrong = offers();
    wrong.swap(0, 1);
    assert_eq!(sell_down(&wrong, UNIT, 1), None);
    let mut dear = offers();
    dear[0].price = u128::MAX / 5;
    assert_eq!(sell_down(&dear, UNIT, 1), None);
    assert_eq!(sell_down(&offers(), 0, 1), None);
    assert_eq!(sell_down(&[], UNIT, 1), Some(vec![]));
}

#[test]
fn a_review_moves_stock_only_past_a_trigger_and_to_the_nearer_destination() {
    let band = [500_000, 550_000, 650_000, 700_000];
    let shift = |stock| shift(band, 10_000, stock);
    assert_eq!(shift(7_000), (0, 0));
    assert_eq!(shift(7_001), (501, 0));
    assert_eq!(shift(7_100), (600, 0));
    assert_eq!(shift(5_000), (0, 0));
    assert_eq!(shift(4_999), (0, 501));
    assert_eq!(shift(4_900), (0, 600));
}

#[test]
fn the_taxable_account_does_what_the_exchanges_left_with_cash_before_bonds() {
    let what = |shift, moved, spare, buys| {
        asked(shift, moved, spare, buys).map(|a| (a.stock, a.cash, a.bonds))
    };
    assert_eq!(what((600, 0), 50, 200, true), Some((550, 0, 0)));
    assert_eq!(what((600, 0), 50, 200, false), Some((550, 0, 0)));
    assert_eq!(what((0, 600), 100, 200, true), Some((0, 200, 300)));
    assert_eq!(what((0, 600), 100, 900, true), Some((0, 500, 0)));
    assert_eq!(what((0, 600), 100, 200, false), Some((0, 0, 0)));
    assert_eq!(what((0, 0), 0, 200, true), Some((0, 0, 0)));
    assert_eq!(what((600, 0), 601, 0, true), None);
    assert_eq!(what((0, 600), 601, 0, true), None);
}

#[test]
fn spare_cash_brings_stock_to_its_target_and_the_rest_goes_to_bonds() {
    let split = |stock, spare, buys_stock, buys_bonds| {
        split_spare(1_000_000, stock, 600_000, spare, buys_stock, buys_bonds)
    };
    assert_eq!(split(540_000, 90_000, true, true), (60_000, 30_000));
    assert_eq!(split(540_000, 50_000, true, true), (50_000, 0));
    assert_eq!(split(600_000, 90_000, true, true), (0, 90_000));
    assert_eq!(split(1_000_001, 90_000, true, true), (0, 90_000));
    // The part of a fund that cannot be bought stays cash.
    assert_eq!(split(540_000, 90_000, false, true), (0, 30_000));
    assert_eq!(split(540_000, 90_000, true, false), (60_000, 0));
}

/// A fund at `mark` cents a share, its limit ten cents higher.
fn fund(mark: u64) -> Option<Quote> {
    Some(Quote {
        security: 0,
        mark: mark.into(),
        mark_scale: 2,
        limit: mark + 10,
        most: 0,
    })
}

#[test]
fn bonds_are_bought_first_and_what_a_whole_share_leaves_buys_stock() {
    let charges = Charges {
        minimum: 100,
        per_share: 1,
        fee_scale: 2,
        spread: 1,
        spread_scale: 3,
        unit: 1_000_000_000,
    };
    let spend = Spend {
        stock_sold: 45_000 * CENT,
        bonds_sold: 0,
        for_bonds: 20_000,
        cash_to_stock: 60_000,
        cash_to_bonds: 30_000,
        power: 120_000,
        set_aside: 25_000,
    };
    let bought = |spend, bonds, stock| {
        let bills = purchases(spend, bonds, stock, &charges).unwrap();
        let shares = |fund: Option<Bought>| fund.map(|bought| bought.shares);
        (shares(bills.bonds), shares(bills.stock), bills.left)
    };
    let (bonds, stock) = (fund(3_000), fund(4_000));
    // The buying power settles the purchase of stock: `OneBasketBuysExample.lean`.
    assert_eq!(bought(spend, bonds, stock), (Some(16), Some(17), 3_354));
    // With more of it the budgets do: 87,000 cents buy 21 shares.
    let rich = Spend {
        power: 500_000,
        ..spend
    };
    assert_eq!(bought(rich, bonds, stock).1, Some(21));
    // With 2,000 cents less the rest of the bonds' budget would not reach it.
    let less = Spend {
        cash_to_stock: 58_999,
        cash_to_bonds: 28_000,
        ..rich
    };
    assert_eq!(bought(less, bonds, stock).1, Some(20));
    // What is set aside for stock bonds may not spend.
    let aside = Spend {
        set_aside: 100_000,
        ..spend
    };
    assert_eq!(bought(aside, bonds, stock).0, Some(6));
    // The budget of a fund that cannot be bought stays cash.
    assert_eq!(
        bought(rich, None, stock),
        (None, Some(21), 500_000 - 84_394)
    );
    assert_eq!(
        bought(rich, bonds, None),
        (Some(16), None, 500_000 - 48_308)
    );
    // A worth that does not fit gives nothing.
    let vast = Spend {
        cash_to_bonds: u64::MAX,
        ..spend
    };
    assert!(purchases(vast, bonds, stock, &charges).is_none());
}

/// Orders cost a dollar at least and a cent a share, and a thousandth of their
/// worth.
fn per_share() -> Charges {
    Charges {
        minimum: 100,
        per_share: 1,
        fee_scale: 2,
        spread: 1,
        spread_scale: 3,
        unit: UNIT,
    }
}

#[test]
fn an_order_is_booked_in_whole_cents_once() {
    let booked = |units, worth| order(Sold { units, worth }, &per_share());
    assert_eq!(booked(10, 5_000 * CENT), Some((5_000, 100, 5)));
    assert_eq!(booked(2_000, 5_000 * CENT), Some((5_000, 200, 5)));
    // Half a cent goes to the even one.
    assert_eq!(booked(10, 4_500 * CENT), Some((4_500, 100, 4)));
    assert_eq!(booked(10, 5_500 * CENT), Some((5_500, 100, 6)));
    assert_eq!(booked(10, 2 * CENT + CENT / 2), Some((2, 100, 0)));
    // An order of nothing costs nothing.
    assert_eq!(booked(0, 0), Some((0, 0, 0)));
    // A figure that does not fit gives nothing.
    let dear = Charges {
        spread: 10,
        ..per_share()
    };
    let vast = Sold {
        units: 10,
        worth: u128::MAX,
    };
    assert_eq!(order(vast, &dear), None);
}

#[test]
fn what_the_review_brings_beyond_the_bonds_is_set_aside_for_stock() {
    let sold = |cents: u128| Sold {
        units: 10,
        worth: cents * CENT,
    };
    let orders = [sold(5_000), sold(2_000)];
    assert_eq!(set_aside(&orders, 0, &per_share()), Some(6_793));
    assert_eq!(set_aside(&orders, 1_200 * CENT, &per_share()), Some(5_593));
    assert_eq!(set_aside(&orders, 6_900 * CENT, &per_share()), Some(0));
    assert_eq!(set_aside(&[], 0, &per_share()), Some(0));
}

#[test]
fn the_sheltered_accounts_give_in_order_the_least_that_nets_what_is_missing() {
    let first = Sheltered {
        cash: 100,
        bond: 100,
        stock: 0,
        withheld: 0,
        buys_stock: true,
        buys_bonds: true,
    };
    let second = Sheltered {
        cash: 50,
        bond: 400,
        stock: 500,
        withheld: 250_000_000_000,
        ..first
    };
    let gives = |accounts: &[Sheltered], need| {
        let (given, short) = turns(accounts, need).unwrap();
        let given: Vec<_> = given
            .iter()
            .map(|turn| (turn.cash, turn.bond, turn.stock, turn.net))
            .collect();
        (given, short)
    };
    let both = [first, second];
    assert_eq!(
        gives(&both, 500),
        (vec![(100, 100, 0, 200), (50, 350, 0, 300)], 0)
    );
    assert_eq!(
        gives(&both, 150),
        (vec![(100, 50, 0, 150), (0, 0, 0, 0)], 0)
    );
    // All 950 of the second net 712: a withheld half cent goes to the even one.
    assert_eq!(
        gives(&both, 2_000),
        (vec![(100, 100, 0, 200), (50, 400, 500, 712)], 1_088)
    );
    // Nothing arrives from an account withheld whole.
    let whole = Sheltered {
        withheld: 1_000_000_000_000,
        ..second
    };
    assert!(turns(&[whole], 1).is_none());
}

#[test]
fn the_cash_to_keep_is_raised_at_the_first_share_whose_booked_cents_cover_it() {
    // One share at 5,000 cents, then five of another security at 60, and a
    // dollar an order: `OneBasketCashExample.lean`.
    let place = |reference| Rank {
        under: false,
        distance: 0,
        short: false,
        acquired: 0,
        reference,
    };
    let offer = |reference, cents: u128, left| Offer {
        rank: place(reference),
        security: reference,
        price: cents * CENT / UNIT as u128,
        left,
        entire: true,
    };
    let offers = [offer(0, 5_000, 10), offer(1, 60, 50)];
    let charges = Charges {
        per_share: 0,
        spread: 0,
        ..per_share()
    };
    let nothing = Sold { units: 0, worth: 0 };
    let sold = |before: &[Sold], cash, keep| {
        let raised = raise(&offers, UNIT, before, cash, keep, &charges);
        raised.map(|raised| (raised.sold, raised.short))
    };
    let new = [nothing; 2];
    assert_eq!(sold(&new, 0, 0), Some((vec![0, 0], 0)));
    assert_eq!(sold(&new, 0, 4_900), Some((vec![10, 0], 0)));
    // One share more leaves less, 4,860 cents, and two more leave 4,920.
    assert_eq!(sold(&new, 0, 4_870), Some((vec![10, 0], 0)));
    assert_eq!(sold(&new, 0, 4_901), Some((vec![10, 20], 0)));
    assert_eq!(sold(&new, 80, 4_981), Some((vec![10, 20], 0)));
    // All there is leaves 5,100.
    assert_eq!(sold(&new, 0, 5_100), Some((vec![10, 50], 0)));
    assert_eq!(sold(&new, 0, 6_000), Some((vec![10, 50], 900)));
    // An order the review already placed pays its charge once.
    let placed = Sold {
        units: 10,
        worth: 60 * CENT,
    };
    assert_eq!(sold(&[nothing, placed], 0, 4_920), Some((vec![10, 10], 0)));
    // A security with no order row, or a share of no units, gives nothing.
    assert_eq!(sold(&[nothing], 0, 1), None);
    assert!(raise(&offers, 0, &new, 0, 1, &charges).is_none());
}

#[test]
fn sheltered_accounts_invest_and_exchange_but_buy_no_barred_fund() {
    let open = Sheltered {
        cash: 700,
        stock: 5_000,
        bond: 900,
        withheld: 0,
        buys_stock: true,
        buys_bonds: true,
    };
    let barred = Sheltered {
        cash: 500,
        stock: 4_000,
        bond: 3_000,
        buys_stock: false,
        ..open
    };
    let last = Sheltered {
        cash: 0,
        stock: 0,
        bond: 4_000,
        ..open
    };
    let accounts = [open, barred, last];
    let (bought, stock) = invest(&accounts, 100_000, 60_000, 610_000).unwrap();
    assert_eq!(
        (&bought[..], stock),
        (&[(700, 0), (0, 200), (0, 0)][..], 60_700)
    );
    let order = [0, 1, 2];
    let given = exchange(&accounts, &bought, &order, false, 2_000).unwrap();
    assert_eq!(given, (vec![900, 0, 1_100], 0));
    // Selling stock, the second may buy its bond fund; what none can give is left.
    let given = exchange(&accounts, &bought, &[1, 0], true, 10_000).unwrap();
    assert_eq!(given, (vec![4_000, 5_700], 300));
    // An order that names no account, or a stock that does not fit, gives nothing.
    assert!(exchange(&accounts, &bought, &[3], true, 1).is_none());
    assert!(exchange(&accounts, &bought[..1], &[1], true, 1).is_none());
    assert!(invest(&[open], u64::MAX, u64::MAX, 1_000_000).unwrap().0 == [(0, 700)]);
}

#[test]
fn a_lot_could_lose_unless_a_share_brings_its_cost_and_the_margin() {
    const RATE: u64 = 1_000_000_000_000;
    let charges = Charges {
        minimum: 40,
        per_share: 0,
        fee_scale: 2,
        spread: 0,
        spread_scale: 0,
        unit: 10,
    };
    // A share worth 10,000 cents brings 9,960 after 40 of charges.
    let share = Sold {
        units: 10,
        worth: 10_000 * CENT,
    };
    assert_eq!(brings(share, &charges), Some(9_960));
    let small = Sold {
        units: 10,
        worth: 39 * CENT,
    };
    assert_eq!(brings(small, &charges), None);
    let held = |cost, lots| Holding {
        units: 30,
        cost,
        lots,
    };
    // Seven cents, and one more for the lot's own cost.
    assert_eq!(needs(RATE, 10, held(3 * 9_952, 1)), Some(9_960));
    assert_eq!(needs(RATE, 10, held(3 * 9_952 + 1, 1)), Some(9_961));
    // A cent for each doubling of the lots that share the cost.
    assert_eq!(needs(RATE, 10, held(3 * 9_949, 15)), Some(9_960));
    assert_eq!(needs(RATE, 10, held(3 * 9_949, 16)), Some(9_961));
    // Half as many of the other country's cents.
    assert_eq!(needs(2 * RATE, 10, held(3 * 4_975, 1)), Some(9_966));
    assert_eq!(needs(2 * RATE, 10, held(3 * 4_976, 1)), Some(9_968));
    // No cents are enough at no rate, or of a lot of nothing.
    assert_eq!(needs(0, 10, held(0, 1)), None);
    let nothing = Holding {
        units: 0,
        cost: 0,
        lots: 1,
    };
    assert_eq!(needs(RATE, 0, nothing), None);
    // Alone the share bears the 40 cents, as one of four 10, and else none.
    let could = |pieces, us, canadian| could_lose(share, pieces, &charges, (us, canadian));
    assert_eq!(could(Some(1), 9_960, 9_961), (false, true));
    assert_eq!(could(Some(4), 9_991, 9_990), (true, false));
    assert_eq!(could(Some(3), 9_986, 9_987), (false, true));
    assert_eq!(could(None, 10_000, 10_001), (false, true));
    // What cannot be told could lose, unless it needs nothing.
    assert_eq!(could(Some(0), 1, 0), (true, false));
    assert_eq!(could_lose(small, Some(1), &charges, (1, 0)), (true, false));
}
