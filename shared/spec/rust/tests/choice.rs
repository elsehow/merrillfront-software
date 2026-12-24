//! What the proof of `books::choice::could_lose` leaves open: that it holds back
//! no lot that could not lose. Every number is invented, and money is in cents.

use books::broker_cash::Charges;
use books::choice::{could_lose, Sold, CENT};

#[test]
fn a_lot_could_lose_only_when_its_part_of_the_minimum_leaves_less_than_it_needs() {
    let charges = Charges {
        minimum: 40,
        per_share: 0,
        fee_scale: 2,
        spread: 0,
        spread_scale: 0,
        unit: 10,
    };
    let share = |cents: u128| Sold {
        units: 10,
        worth: cents * CENT,
    };
    // Alone the share bears the 40 cents, as one of four 10, and else none.
    let could = |pieces, us, canadian| could_lose(share(10_000), pieces, &charges, (us, canadian));
    assert_eq!(could(Some(1), 9_960, 9_961), (false, true));
    assert_eq!(could(Some(4), 9_991, 9_990), (true, false));
    assert_eq!(could(Some(3), 9_986, 9_987), (false, true));
    assert_eq!(could(None, 10_000, 10_001), (false, true));
    // What cannot be told could lose, unless it needs nothing.
    assert_eq!(could(Some(0), 1, 0), (true, false));
    assert_eq!(
        could_lose(share(39), Some(1), &charges, (1, 0)),
        (true, false)
    );
}
