//! Worked cases with invented numbers for the sale and purchase checks in
//! `books::basket`. One share is 10 units here, so 25 units is two and a half
//! shares.

use books::basket::{check_buys, check_sales, Loss, Sold};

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
