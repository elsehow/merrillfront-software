use super::*;

fn day(m: u32, d: u32) -> Date {
    Date::from_ymd(2026, m, d).unwrap()
}

#[test]
fn property_window_preserves_non_decimal_acquisition_and_closing_totals() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    book.begin_accounting_date(day(1, 1)).unwrap();
    book.begin_accounting_date(day(2, 1)).unwrap();
    book.dispose(account, lot, Decimal::ONE, Currency::from_f64(1.))
        .unwrap();
    let Point::After(source) = book.accounting_point().unwrap() else {
        panic!("sale")
    };
    book.begin_accounting_date(day(2, 2)).unwrap();
    for units in [Decimal::from(100), Decimal::new(1, 28)] {
        book.acquire(
            PropertyBinding {
                lot: LotId::new(),
                ..f.bindings[0].clone()
            },
            Symbol::new("A"),
            units,
            Currency::from_f64(1.),
        )
        .unwrap();
    }
    book.begin_accounting_date(day(3, 4)).unwrap();
    let observed = book
        .observe_property_window(source, &BTreeSet::from([account]), day(1, 2), day(3, 3))
        .unwrap();
    let acquired = observed.observed_acquired_shares().unwrap().amount();
    let closing = observed.observed_closing_shares().unwrap().amount();
    assert_eq!(acquired.to_string(), "100.0000000000000000000000000001");
    assert_eq!(closing.to_string(), "199.0000000000000000000000000001");
    assert!(acquired.to_decimal().is_none());
    assert!(closing.to_decimal().is_none());
    let restored = book.archive().restore().unwrap();
    assert_eq!(
        restored
            .observe_property_window(source, &BTreeSet::from([account]), day(1, 2), day(3, 3))
            .unwrap(),
        observed
    );
}

#[test]
fn acquisition_window_is_inclusive_and_does_not_borrow_post_close_trades() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let mut source = None;
    for (at, units) in [
        (day(1, 1), 1),
        (day(1, 2), 2),
        (day(2, 28), 4),
        (day(3, 1), 8),
    ] {
        if at > day(2, 1) && source.is_none() {
            book.begin_accounting_date(day(2, 1)).unwrap();
            book.dispose(account, lot, Decimal::ONE, Currency::from_f64(1.))
                .unwrap();
            let Point::After(id) = book.accounting_point().unwrap() else {
                panic!("sale")
            };
            source = Some(id);
        }
        book.begin_accounting_date(at).unwrap();
        book.acquire(
            PropertyBinding {
                lot: LotId::new(),
                ..f.bindings[0].clone()
            },
            Symbol::new("A"),
            Decimal::from(units),
            Currency::from_f64(10.),
        )
        .unwrap();
    }
    book.begin_accounting_date(day(3, 2)).unwrap();
    let observed = book
        .observe_property_window(
            source.unwrap(),
            &BTreeSet::from([account]),
            day(1, 2),
            day(2, 28),
        )
        .unwrap();
    assert_eq!(
        observed
            .acquisitions
            .iter()
            .map(|p| p.at)
            .collect::<Vec<_>>(),
        vec![day(1, 2), day(2, 28)]
    );
    assert_eq!(
        observed.observed_acquired_shares().unwrap().amount(),
        Decimal::from(6)
    );
    assert_eq!(
        observed.observed_closing_shares().unwrap().amount(),
        Decimal::from(106)
    );
}

#[test]
fn property_window_uses_declared_identity_across_accounts_not_symbols_or_current_holdings() {
    let mut f = fixture();
    // Same property through two differently labeled instruments and unit scales.
    f.holdings.per_account.get_mut(&f.ids[1].0).unwrap().lots[0].symbol = Symbol::new("A-ALIAS");
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let accounts: BTreeSet<_> = f.ids[..3].iter().map(|(a, _)| *a).collect();
    let (account, original) = f.ids[0];
    book.begin_accounting_date(day(1, 1)).unwrap();
    book.begin_accounting_date(day(2, 1)).unwrap();
    book.dispose(
        account,
        original,
        Decimal::from(10),
        Currency::from_f64(20.),
    )
    .unwrap();
    let Point::After(source) = book.accounting_point().unwrap() else {
        panic!("sale")
    };
    book.begin_accounting_date(day(2, 2)).unwrap();
    let replacement = LotId::new();
    book.acquire(
        PropertyBinding {
            lot: replacement,
            ..f.bindings[1].clone()
        },
        Symbol::new("A-ALIAS"),
        Decimal::from(20),
        Currency::from_f64(20.),
    )
    .unwrap();
    // Fully sell the new acquisition. It is still an acquisition in this window.
    book.dispose(
        f.ids[1].0,
        replacement,
        Decimal::from(20),
        Currency::from_f64(30.),
    )
    .unwrap();
    // A same-ticker purchase with a different declared property does NOT count.
    let different = LotId::new();
    book.acquire(
        PropertyBinding {
            lot: different,
            property: "different-A".into(),
            ..f.bindings[0].clone()
        },
        Symbol::new("A"),
        Decimal::from(30),
        Currency::from_f64(30.),
    )
    .unwrap();
    book.begin_accounting_date(day(3, 1)).unwrap();
    let at_close = book.clone();
    // The query must recover February's end, not use today's later liquidation.
    book.dispose(
        account,
        original,
        Decimal::from(90),
        Currency::from_f64(200.),
    )
    .unwrap();
    book.begin_accounting_date(day(4, 1)).unwrap();
    let before = book.clone();
    let observed = book
        .observe_property_window(source, &accounts, day(1, 2), day(2, 28))
        .unwrap();
    assert!(observed.covers_requested_history());
    assert_eq!(
        observed.disposed_property_shares.amount(),
        Decimal::from(10)
    );
    assert_eq!(
        observed.observed_acquired_shares().unwrap().amount(),
        Decimal::from(10)
    );
    assert_eq!(
        observed.observed_closing_shares().unwrap().amount(),
        Decimal::from(290)
    );
    assert_eq!(observed.acquisitions.len(), 1);
    assert_eq!(observed.acquisitions[0].lot, replacement);
    assert_eq!(
        observed.acquisitions[0].native_units.amount(),
        Decimal::from(20)
    );
    assert!(
        observed
            .closing_positions
            .iter()
            .all(|p| p.lot != replacement && p.lot != different)
    );
    assert_eq!(
        observed,
        at_close
            .observe_property_window(source, &accounts, day(1, 2), day(2, 28))
            .unwrap()
    );
    assert_eq!(book, before);
}

#[test]
fn unknown_opening_prefix_and_excluded_accounts_cannot_be_reported_as_zero_or_complete() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    book.begin_accounting_date(day(2, 1)).unwrap();
    book.dispose(account, lot, Decimal::ONE, Currency::from_f64(1.))
        .unwrap();
    let Point::After(id) = book.accounting_point().unwrap() else {
        panic!("sale")
    };
    book.begin_accounting_date(day(3, 2)).unwrap();
    let scope = BTreeSet::from([account]);
    let observed = book
        .observe_property_window(id, &scope, day(1, 2), day(3, 1))
        .unwrap();
    assert!(!observed.covers_requested_history());
    assert_eq!(observed.observed_from, day(2, 1));
    assert!(observed.acquisitions.is_empty()); // Known continuation only.
    assert_eq!(
        observed.observed_closing_shares().unwrap().amount(),
        Decimal::from(99)
    );
    let before = book.clone();
    for bad in [
        BTreeSet::new(),
        BTreeSet::from([account, AccountId::new()]),
        BTreeSet::from([account, f.ids[3].0]),
    ] {
        assert!(
            book.observe_property_window(id, &bad, day(1, 2), day(3, 1))
                .is_err()
        );
    }
    assert!(
        book.observe_property_window(id, &scope, day(1, 2), day(3, 2))
            .is_err()
    );
    assert!(
        book.observe_property_window(id, &scope, day(2, 2), day(3, 1))
            .is_err()
    );
    assert!(
        book.observe_property_window(id + 100, &scope, day(1, 2), day(3, 1))
            .is_err()
    );
    assert_eq!(book, before);
}

#[test]
fn historical_ownership_repartition_and_basis_revisions_are_not_new_purchases() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let alice = book.tax_owner(account).unwrap();
    let bob = book.tax_owner(f.ids[2].0).unwrap();
    book.begin_accounting_date(day(1, 1)).unwrap();
    book.begin_accounting_date(day(2, 1)).unwrap();
    book.dispose(account, lot, Decimal::from(10), Currency::from_f64(10.))
        .unwrap();
    let Point::After(source) = book.accounting_point().unwrap() else {
        panic!("sale")
    };
    let scope = BTreeSet::from([account]);
    book.begin_accounting_date(day(2, 2)).unwrap();
    let split = LotId::new();
    book.repartition(
        account,
        &[lot],
        &[(lot, Decimal::from(40)), (split, Decimal::from(50))],
    )
    .unwrap();
    book.increase_basis(account, lot, Currency::from_f64(10.))
        .unwrap();
    book.begin_accounting_date(day(3, 1)).unwrap();
    book.carry_owner_cost(alice, bob).unwrap();
    book.begin_accounting_date(day(4, 1)).unwrap();
    let prior = book
        .observe_property_window(source, &scope, day(1, 2), day(2, 28))
        .unwrap();
    assert!(prior.acquisitions.is_empty());
    assert_eq!(prior.closing_positions.len(), 2);
    assert!(prior.closing_positions.iter().all(|p| p.member == alice));
    let later = book
        .observe_property_window(source, &scope, day(1, 2), day(3, 31))
        .unwrap();
    assert!(later.acquisitions.is_empty());
    assert!(later.closing_positions.iter().all(|p| p.member == bob));
    assert_eq!(
        prior.observed_closing_shares(),
        later.observed_closing_shares()
    );
    book.revise_basis(BasisAddition {
        id: "declared-cost".into(),
        effective: Point::After(source),
        account,
        lot,
        amount: Currency::from_f64(2.),
    })
    .unwrap();
    assert_eq!(
        prior,
        book.observe_property_window(source, &scope, day(1, 2), day(2, 28))
            .unwrap()
    );
}
