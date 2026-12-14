//! Nominal foreign-currency investment gain reaches only the US tax return.
use domain::{
    currency::{CAD, Currency, USD},
    id::{AccountId, MemberId},
};
use rust_decimal::Decimal;
use tax::{
    Jurisdiction, TaxReturnProjection, TaxYear, lines,
    numeraire::NominalReturnProjection,
    us::currency::{BasisMethod, Book, Custody},
};

#[test]
fn admitted_investment_currency_disposal_preserves_nominal_gain_and_tax_owner() {
    let owner = MemberId::new();
    let other = MemberId::new();
    let account = AccountId::new();
    let mut book = Book::from_opening(
        BasisMethod::ConsistentProRataBankAccounts,
        std::collections::BTreeMap::from([(
            account,
            Custody {
                owner,
                units: Currency::from_f64(1000.),
                cost: Currency::from_f64(700.),
            },
        )]),
    )
    .unwrap();
    let mut us = NominalReturnProjection::new(TaxReturnProjection::<USD>::new_for_member(
        Jurisdiction::Us,
        owner,
    ));
    let mut other_us = TaxReturnProjection::<USD>::new_for_member(Jurisdiction::Us, other);
    let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, owner);
    let mut bc = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Bc, owner);
    let valuation =
        cashflow::accounting::AccountingValuation::new(Decimal::from(2), Decimal::new(8, 1))
            .unwrap();
    let at = domain::time::Date::from_ymd(2026, 10, 5).unwrap();
    for (proceeds, expected_net) in [(400., 50), (250., -50)] {
        let sold = book
            .dispose(
                account,
                Currency::from_f64(500.),
                Currency::from_f64(proceeds),
            )
            .unwrap();
        let fact = sold.investment_tax_observation("explicit-investment-scope".into(), at);
        us.observe_accounted(&fact, valuation);
        other_us.observe(&fact);
        ca.observe(&fact);
        bc.observe(&fact);
        assert_eq!(
            us.return_for_year(TaxYear(2026))
                .as_nominal()
                .line(lines::US_1040_LINE_8Z_CURRENCY)
                .amount(),
            Decimal::from(expected_net)
        );
    }
    for empty in [
        other_us
            .return_for_year(TaxYear(2026))
            .line_items
            .is_empty(),
        ca.return_for_year(TaxYear(2026)).line_items.is_empty(),
        bc.return_for_year(TaxYear(2026)).line_items.is_empty(),
    ] {
        assert!(empty);
    }
    assert_eq!(book.custody(account).unwrap().units, Currency::zero());
    assert_eq!(book.custody(account).unwrap().cost, Currency::zero());
}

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
