//! A foreign-currency credit that would round away existing units is refused.
use domain::{
    currency::Currency,
    id::{AccountId, MemberId},
};
use rust_decimal::Decimal;
use tax::us::currency::{BasisMethod, Book, Custody};

#[test]
fn refuse_a_cad_credit_that_would_round_away_existing_units() {
    let account = AccountId::new();
    let held = Custody {
        owner: MemberId::new(),
        units: Currency::new(Decimal::from(7) + Decimal::new(1, 28)),
        cost: Currency::zero(),
    };
    let mut book = Book::from_opening(
        BasisMethod::ConsistentProRataBankAccounts,
        [(account, held)].into(),
    )
    .unwrap();
    // At 8 dollars the coefficient no longer fits in 96 bits at scale 28.
    assert!(
        book.acquire(account, Currency::new(Decimal::ONE), Currency::zero())
            .is_err()
    );
    assert_eq!(book.custody(account).unwrap(), held);
}
