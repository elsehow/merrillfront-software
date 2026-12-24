//! What the proof of `books::basket::check_losses` leaves open: which sale it
//! refuses first, and the reason it gives. Every number is invented.

use books::basket::{check_losses, Bought, HeldLot, Sale};

#[test]
fn the_first_sale_that_is_refused_is_reported_with_its_reason() {
    // Lot 0 was acquired today, lots 1 and 2 long ago; lot 1's security is bought.
    let held = |security, day| HeldLot {
        security,
        pool: security,
        day,
    };
    let lots = [held(1, 1000), held(2, 500), held(3, 500)];
    let sale = |lot, cost| Sale {
        lot,
        gross: 1000,
        commission: 10,
        cost,
        canadian: false,
        ca_negative: false,
        ca_proceeds: 0,
        ca_cost0: 0,
        ca_cost1: 0,
        ca_cost2: 0,
    };
    let (gain, loss) = (|lot| sale(lot, 990), |lot| sale(lot, 991));
    let check = |sales: &[Sale], security| {
        let buys = [Bought {
            security,
            pool: security,
        }];
        check_losses(sales, &lots, &buys, &[], 1000, 31)
    };
    assert_eq!(check(&[loss(2), gain(0), loss(1), loss(0)], 2), (2, 2));
    assert_eq!(check(&[loss(2), loss(0), loss(1)], 2), (3, 1));
    assert_eq!(check(&[gain(0), gain(3)], 2), (1, 1));
    // A purchase comes before a recent lot for the same sale.
    assert_eq!(check(&[loss(0)], 1), (2, 0));
}
