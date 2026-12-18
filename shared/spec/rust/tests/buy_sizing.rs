//! Worked cases with invented numbers for the whole-cent sizing of purchases
//! in `books::broker_cash`. Amounts are in cents unless a name says otherwise.

use books::broker_cash::{
    buying_power, cost, limit_price, price, remaining, size, Charges, Quote, SaleRow,
};

const UNIT: u64 = 1_000_000_000;

/// A fund marked at $10.00 with a $10.10 limit price.
fn fund(most: u64) -> Quote {
    Quote {
        security: 3,
        mark: 1000,
        mark_scale: 2,
        limit: 1010,
        most,
    }
}

/// A commission of one cent a share (no minimum) and no spread.
fn per_share_cent() -> Charges {
    Charges {
        minimum: 0,
        per_share: 1,
        fee_scale: 2,
        spread: 0,
        spread_scale: 0,
        unit: UNIT,
    }
}

#[test]
fn a_fit_to_the_cent_takes_every_wanted_share() {
    // 100 shares: 101,000 at the limit plus 100 of commission.
    let bought = size(101_100, &fund(100), &per_share_cent()).unwrap();
    assert_eq!(bought.shares, 100);
    assert_eq!(bought.row.shares, 100 * UNIT);
    assert_eq!(bought.row.marked, 100_000);
    assert_eq!(bought.row.limit, 101_000);
    assert_eq!(bought.row.commission, 100);
    assert_eq!(cost(&bought.row, bought.spread), Some(101_100));
    assert_eq!(remaining(101_100, &bought), Some(0));
}

#[test]
fn one_cent_short_steps_down_one_share() {
    let bought = size(101_099, &fund(100), &per_share_cent()).unwrap();
    assert_eq!(bought.shares, 99);
    assert_eq!(cost(&bought.row, bought.spread), Some(99 * 1010 + 99));
    assert_eq!(remaining(101_099, &bought), Some(101_099 - 100_089));
}

#[test]
fn the_wanted_shares_cap_the_purchase() {
    let bought = size(1_000_000, &fund(7), &per_share_cent()).unwrap();
    assert_eq!(bought.shares, 7);
}

#[test]
fn a_minimum_commission_is_paid_once_per_order() {
    let charges = Charges {
        minimum: 500,
        ..per_share_cent()
    };
    // Five dollars of commission at every size up to 500 shares.
    assert_eq!(size(3_530, &fund(9), &charges).unwrap().shares, 3);
    assert_eq!(size(3_529, &fund(9), &charges).unwrap().shares, 2);
    let (row, _) = price(&fund(9), &charges, 3).unwrap();
    assert_eq!(row.commission, 500);
}

#[test]
fn a_minimum_that_exceeds_the_power_buys_nothing() {
    let charges = Charges {
        minimum: 500_000,
        ..per_share_cent()
    };
    let bought = size(10_000, &fund(9), &charges).unwrap();
    assert_eq!((bought.shares, bought.row.shares, bought.spread), (0, 0, 0));
    assert_eq!(remaining(10_000, &bought), Some(10_000));
}

#[test]
fn zero_power_buys_nothing() {
    let bought = size(0, &fund(9), &per_share_cent()).unwrap();
    assert_eq!(bought.shares, 0);
    assert_eq!(cost(&bought.row, bought.spread), Some(0));
}

#[test]
fn the_larger_of_the_marked_and_limit_amounts_counts() {
    // A mark of $10.0049 is above a limit of $10.00 (no buffer).
    let quote = Quote {
        security: 0,
        mark: 100_049,
        mark_scale: 4,
        limit: 1000,
        most: 10,
    };
    let charges = Charges {
        per_share: 0,
        ..per_share_cent()
    };
    let (row, spread) = price(&quote, &charges, 10).unwrap();
    assert_eq!((row.marked, row.limit), (10_005, 10_000));
    assert_eq!(cost(&row, spread), Some(10_005));
}

#[test]
fn the_spread_and_the_commission_round_once_to_the_nearest_cent() {
    let quote = Quote {
        security: 0,
        mark: 125,
        mark_scale: 3,
        limit: 13,
        most: 1,
    };
    // 0.125 a share is 12.5 cents: the tie goes to the even 12. A rate of
    // 0.4 gives 5 cents; a commission of $0.125 a share, 12.5 again.
    let charges = Charges {
        minimum: 0,
        per_share: 125,
        fee_scale: 3,
        spread: 4,
        spread_scale: 1,
        unit: UNIT,
    };
    let (row, spread) = price(&quote, &charges, 1).unwrap();
    assert_eq!((row.marked, row.commission, spread), (12, 12, 5));
    let (row, _) = price(&Quote { mark: 135, ..quote }, &charges, 1).unwrap();
    assert_eq!(row.marked, 14);
    let (row, _) = price(&quote, &charges, 3).unwrap();
    assert_eq!((row.marked, row.commission), (38, 38));
}

#[test]
fn a_limit_price_is_the_marked_price_with_the_buffer_to_the_nearest_cent() {
    // $12.3450 with a 2% buffer is $12.5919.
    assert_eq!(limit_price(123_450, 4, 102, 2), Some(1259));
    // Ties go to the even cent: 12.5 and 13.5 cents.
    assert_eq!(limit_price(125, 3, 1, 0), Some(12));
    assert_eq!(limit_price(135, 3, 1, 0), Some(14));
    // Under half a cent is no price at all.
    assert_eq!(limit_price(4, 3, 1, 0), None);
}

#[test]
fn buying_power_is_what_the_sales_and_cash_leave_after_fees_and_the_reserve() {
    let sales = vec![
        SaleRow {
            slot: 0,
            shares: UNIT,
            gross: 5_000,
            commission: 700,
        },
        SaleRow {
            slot: 1,
            shares: UNIT,
            gross: 300,
            commission: 500,
        },
    ];
    assert_eq!(
        buying_power(100_000, 20_000, &sales, 50),
        Some(100_000 + 5_300 - 1_200 - 50 - 20_000)
    );
    // The reserve and the fees together exceed what there is.
    assert_eq!(buying_power(10_000, 20_000, &sales, 50), None);
    assert_eq!(buying_power(0, 0, &[], 0), Some(0));
}

#[test]
fn amounts_outside_the_integer_range_give_none() {
    let sale = SaleRow {
        slot: 0,
        shares: UNIT,
        gross: 1,
        commission: 0,
    };
    assert_eq!(buying_power(u64::MAX, 0, &[sale], 0), None);
    assert_eq!(buying_power(0, u64::MAX, &[], 1), None);
    let huge = Quote {
        mark: u128::MAX,
        mark_scale: 0,
        ..fund(5)
    };
    assert!(price(&huge, &per_share_cent(), 2).is_none());
    assert!(size(1_000_000, &huge, &per_share_cent()).is_none());
    assert!(price(&fund(5), &per_share_cent(), u64::MAX).is_none());
    assert_eq!(limit_price(u128::MAX, 0, 2, 0), None);
    // A zero limit price cannot size anything.
    let free = Quote {
        limit: 0,
        ..fund(5)
    };
    assert!(size(100, &free, &per_share_cent()).is_none());
}
