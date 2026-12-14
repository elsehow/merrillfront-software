//! The invented household of `Merrillfront/Core/Books/Examples.lean`, on the
//! Rust books: Ada and Ben, a joint account Ada furnished a quarter of and an
//! account of Ada's own, kept by a country keyed by lot (0) and one that pools
//! (1). Amounts are in cents. The proof is what says the Rust meets the
//! specification; these check the examples come out the same.

#![allow(clippy::inconsistent_digit_grouping, clippy::useless_vec)]

use books::{Books, Key, Part};

const ADA: usize = 0;
const BEN: usize = 1;
const CY: usize = 2;
const BY_LOT: usize = 0;
const POOLED: usize = 1;
const INDEX: usize = 7;

fn part(person: usize, shares: u64) -> Part {
    Part { person, shares }
}

/// Opened with $3,000.00 and $2,000.00; the joint account buys 20 shares for
/// $2,000.00 and Ada's 10 for $1,300.00.
fn bought() -> (Books, usize, usize) {
    let mut books = Books::new(2);
    let joint = books.open_account(vec![false, true], vec![part(ADA, 1), part(BEN, 3)]);
    let own = books.open_account(vec![false, true], vec![part(ADA, 1)]);
    books.deposit(joint, 3_000_00);
    books.deposit(own, 2_000_00);
    assert!(books.acquire(
        joint,
        INDEX,
        739_000,
        20,
        2_000_00,
        &vec![2_000_00, 2_000_00]
    ));
    assert!(books.acquire(own, INDEX, 739_030, 10, 1_300_00, &vec![1_300_00, 1_300_00]));
    (books, joint, own)
}

#[test]
fn each_owner_s_part_enters_their_records() {
    let (books, joint, own) = bought();
    assert_eq!(books.owner_shares(joint, 0, ADA), 5);
    assert_eq!(books.owner_shares(joint, 0, BEN), 15);
    assert_eq!(books.entry(BY_LOT, ADA, Key::Lot(joint, 0)), (5, 500_00));
    assert_eq!(books.entry(BY_LOT, BEN, Key::Lot(joint, 0)), (15, 1_500_00));
    assert_eq!(books.entry(BY_LOT, ADA, Key::Lot(own, 0)), (10, 1_300_00));
    assert_eq!(books.entry(POOLED, ADA, Key::Pool(INDEX)), (15, 1_800_00));
    assert_eq!(books.entry(POOLED, BEN, Key::Pool(INDEX)), (15, 1_500_00));
    assert_eq!(books.cash(joint), 1_000_00);
    assert_eq!(books.cash(own), 700_00);
}

fn gain(sale: &books::Sale, country: usize, person: usize) -> i128 {
    books::amount_of(person, &sale.proceeds) as i128
        - books::amount_of(person, &sale.costs[country]) as i128
}

#[test]
fn under_a_pool_which_block_a_sale_takes_does_not_change_the_gain() {
    let (mut own_sale, _, own) = bought();
    let sold = own_sale.sell(own, 0, 5, 550_00).unwrap();
    assert_eq!(gain(&sold, POOLED, ADA), -50_00);
    assert_eq!(gain(&sold, BY_LOT, ADA), -100_00);
    let (mut joint_sale, joint, _) = bought();
    let sold = joint_sale.sell(joint, 0, 20, 2_200_00).unwrap();
    assert_eq!(gain(&sold, POOLED, ADA), -50_00);
    assert_eq!(gain(&sold, BY_LOT, ADA), 50_00);
    assert_eq!(gain(&sold, POOLED, BEN), 150_00);
    assert_eq!(gain(&sold, BY_LOT, BEN), 150_00);
    assert_eq!(joint_sale.shares(joint, 0), 0);
    assert_eq!(joint_sale.cash(joint), 3_200_00);
}

#[test]
fn a_split_leaves_a_pool_as_it_was() {
    let (mut books, joint, _) = bought();
    assert!(books.split(joint, 0, 8));
    assert_eq!(books.entry(BY_LOT, ADA, Key::Lot(joint, 0)), (3, 300_00));
    assert_eq!(books.entry(BY_LOT, ADA, Key::Lot(joint, 1)), (2, 200_00));
    assert_eq!(books.entry(POOLED, ADA, Key::Pool(INDEX)), (15, 1_800_00));
    assert_eq!(books.slots(joint), 2);
}

#[test]
fn at_a_death_the_shares_pass_to_the_successors() {
    let (mut books, joint, own) = bought();
    // Keyed by lot, Ada's shares go at their value, $120.00 a share; pooled,
    // at their cost.
    books.pass(
        joint,
        0,
        ADA,
        &vec![part(BEN, 1)],
        &vec![5, 0],
        &vec![600_00, 0],
    );
    books.pass(
        own,
        0,
        ADA,
        &vec![part(BEN, 1)],
        &vec![10, 0],
        &vec![1_200_00, 0],
    );
    assert_eq!(books.owner_shares(joint, 0, BEN), 20);
    assert_eq!(books.owner_shares(joint, 0, ADA), 0);
    assert_eq!(books.owner_shares(own, 0, BEN), 10);
    assert_eq!(books.entry(BY_LOT, BEN, Key::Lot(joint, 0)), (20, 2_100_00));
    assert_eq!(books.entry(BY_LOT, BEN, Key::Lot(own, 0)), (10, 1_200_00));
    assert_eq!(books.entry(POOLED, BEN, Key::Pool(INDEX)), (30, 3_300_00));
    assert_eq!(books.entry(POOLED, ADA, Key::Pool(INDEX)), (0, 0));
}

#[test]
fn a_pool_reached_in_part_passes_at_value_and_at_cost() {
    let (mut books, joint, own) = bought();
    // Ada's pool is 15 shares for $1,800.00. Her joint 5 roll over to Ben at
    // their $600.00; her own 10 go to Cy deemed sold at $1,500.00.
    books.pass(joint, 0, ADA, &vec![part(BEN, 1)], &vec![0, 0], &vec![0, 0]);
    books.pass(
        own,
        0,
        ADA,
        &vec![part(CY, 1)],
        &vec![0, 10],
        &vec![0, 1_500_00],
    );
    assert_eq!(books.entry(POOLED, BEN, Key::Pool(INDEX)), (20, 2_100_00));
    assert_eq!(books.entry(POOLED, CY, Key::Pool(INDEX)), (10, 1_500_00));
    assert_eq!(books.entry(POOLED, ADA, Key::Pool(INDEX)), (0, 0));
}

#[test]
fn what_is_refused_changes_nothing() {
    let (mut books, joint, own) = bought();
    assert!(books.sell(joint, 0, 21, 0).is_none());
    assert!(!books.acquire(own, INDEX, 739_000, 1, 700_01, &vec![0, 0]));
    assert!(books
        .rebase(BY_LOT, ADA, Key::Lot(joint, 0), 6, 0)
        .is_none());
    assert!(!books.withdraw(joint, 1_000_01));
    assert!(!books.transfer(joint, own, 1_000_01));
    assert!(!books.defer(BY_LOT, BEN, Key::Lot(own, 0), 1));
    assert_eq!(books.cash(joint), 1_000_00);
    assert_eq!(books.entry(BY_LOT, ADA, Key::Lot(joint, 0)), (5, 500_00));
    assert!(books.transfer(joint, own, 1_000_00));
    assert_eq!((books.cash(joint), books.cash(own)), (0, 1_700_00));
    assert!(books.defer(POOLED, BEN, Key::Pool(INDEX), 25));
    assert_eq!(books.entry(POOLED, BEN, Key::Pool(INDEX)), (15, 1_500_25));
}

#[test]
fn spending_foreign_cash_takes_its_basis_and_leaves_the_rounding_in_the_account() {
    use books::foreign_debit;
    // CashExamples.exchanged: Ada exchanges half of C$10,000.
    assert_eq!(
        foreign_debit(10_000_00, 7_300_00, 5_000_00),
        Some((5_000_00, 3_650_00, 3_650_00))
    );
    let (left, cost, taken) = foreign_debit(3, 5, 1).unwrap();
    assert_eq!((left, cost, taken), (2, 4, 1));
    assert_eq!(foreign_debit(left, cost, left), Some((0, 0, 4)));
    assert_eq!(foreign_debit(1, 0, 1), Some((0, 0, 0)));
    assert_eq!(foreign_debit(0, 0, 0), None);
    assert_eq!(foreign_debit(3, 5, 0), None);
    assert_eq!(foreign_debit(3, 5, 4), None);
    assert_eq!(
        foreign_debit(u64::MAX, u64::MAX, u64::MAX),
        Some((0, 0, u64::MAX))
    );
}
