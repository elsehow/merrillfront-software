use super::*;

fn wrapper(f: &Fixture) -> (AccountId, LotId, PropertyBinding) {
    let (account, lot) = f.ids[3];
    (
        account,
        lot,
        PropertyBinding {
            account,
            lot,
            property: "declared-property-A".into(),
            shares_per_native_unit: Decimal::ONE,
        },
    )
}
fn opening(f: &Fixture) -> Book {
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let (account, _, binding) = wrapper(f);
    book.bind_observed_holdings(
        &[(account, f.accounts[&account].clone())].into(),
        &f.holdings,
        &[binding],
    )
    .unwrap();
    book
}

#[test]
fn observed_and_taxable_units_use_identical_precision_admission() {
    for scale in [Decimal::ONE, Decimal::new(3, 1), Decimal::new(1, 20)] {
        let mut f = fixture();
        f.bindings[0].shares_per_native_unit = scale;
        let (taxable, source) = f.ids[0];
        let (account, lot, mut binding) = wrapper(&f);
        binding.shares_per_native_unit = scale;
        let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
        book.bind_observed_holdings(
            &[(account, f.accounts[&account].clone())].into(),
            &f.holdings,
            &[binding.clone()],
        )
        .unwrap();
        let before = book.clone();
        for units in [Decimal::ONE, Decimal::new(9999, 2), Decimal::new(1, 28)] {
            let tax_fill = book.disposition_shares(taxable, source, units).unwrap();
            assert_eq!(
                book.disposition_shares(account, lot, units).unwrap(),
                tax_fill
            );
            let new = PropertyBinding {
                lot: LotId::new(),
                ..binding.clone()
            };
            assert_eq!(
                book.acquisition_shares(&new, units).unwrap(),
                book.acquisition_shares(
                    &PropertyBinding {
                        account: taxable,
                        ..new.clone()
                    },
                    units
                )
                .unwrap()
            );
            let mut executed = book.clone();
            assert_eq!(
                executed.observe_disposal(account, lot, units).is_ok(),
                tax_fill.is_some()
            );
            if tax_fill.is_none() {
                assert_eq!(executed, before);
            } else {
                assert_eq!(executed.archive().restore().unwrap(), executed);
            }
        }
        assert_eq!(book.account_positions(account).unwrap().count(), 1);
        assert_eq!(book, before);
    }
}

#[test]
fn retirement_custody_uses_same_dated_history_without_changing_taxable_pools() {
    let f = fixture();
    let (account, lot, binding) = wrapper(&f);
    let (taxable, source) = f.ids[0];
    let mut book = opening(&f);
    assert!(book.tax_owner(account).is_err());
    assert!(book.basis_for_lot(account, lot).is_err());
    assert_eq!(book.tax_accounts().count(), 3);
    assert_eq!(
        book.rebase_holdings(&f.holdings).unwrap(),
        Book::from_holdings(&f.accounts, &f.holdings, &f.bindings)
            .unwrap()
            .rebase_holdings(&f.holdings)
            .unwrap()
    );
    let day = |y, m, d| Date::from_ymd(y, m, d).unwrap();
    book.begin_accounting_date(day(2026, 12, 15)).unwrap();
    let sale = book
        .dispose(taxable, source, Decimal::from(10), Currency::from_f64(100.))
        .unwrap();
    assert_eq!(sale.gain, Currency::from_f64(-50.));
    let Point::After(transaction) = book.accounting_point().unwrap() else {
        panic!("sale");
    };
    let cost = book.basis_for_lot(taxable, source).unwrap();
    let shares = book.owner_pool_shares(taxable, source).unwrap();
    book.begin_accounting_date(day(2026, 12, 16)).unwrap();
    let bought = LotId::new();
    book.observe_purchase(
        PropertyBinding {
            lot: bought,
            shares_per_native_unit: Decimal::from(2),
            ..binding
        },
        Symbol::new("DIFFERENT-SYMBOL"),
        Decimal::from(3),
    )
    .unwrap();
    book.begin_accounting_date(day(2026, 12, 17)).unwrap();
    book.observe_disposal(account, lot, Decimal::from(100))
        .unwrap();
    let part = LotId::new();
    book.repartition(
        account,
        &[bought],
        &[(bought, Decimal::ONE), (part, Decimal::from(2))],
    )
    .unwrap();
    let from = book.checkpoint_custody_owner(account).unwrap();
    let to = book.tax_owner(f.ids[2].0).unwrap();
    book.begin_accounting_date(day(2026, 12, 18)).unwrap();
    book.observe_retitle(account, from, to).unwrap();
    // A later disposal must not rewrite custody at the earlier window close.
    book.begin_accounting_date(day(2027, 1, 20)).unwrap();
    book.observe_disposal(account, part, Decimal::from(2))
        .unwrap();
    assert_eq!(
        book.native_position(account, bought).unwrap().1,
        Decimal::ONE
    );
    assert_eq!(book.basis_for_lot(taxable, source).unwrap(), cost);
    assert_eq!(book.owner_pool_shares(taxable, source).unwrap(), shares);
    assert_eq!(
        book.sale_transactions().collect::<Vec<_>>(),
        vec![transaction]
    );
    let scope = [taxable, account].into();
    let window = book
        .observe_property_window(transaction, &scope, day(2026, 11, 15), day(2027, 1, 14))
        .unwrap();
    assert_eq!(window.non_taxable_accounts, [account].into());
    assert_eq!(
        window.observed_acquired_shares().unwrap().amount(),
        Decimal::from(6)
    );
    assert_eq!(
        window.observed_closing_shares().unwrap().amount(),
        Decimal::from(96)
    );
    assert_eq!(window.acquisitions.len(), 1);
    assert_eq!(window.acquisitions[0].account, account);
    assert_eq!(window.acquisitions[0].member, from);
    assert!(
        window
            .closing_positions
            .iter()
            .filter(|p| p.account == account)
            .all(|p| p.member == to)
    );
    assert_eq!(window.ownership_transfers.len(), 1);
    assert_eq!(window.ownership_transfers[0].from, from);
    assert_eq!(window.ownership_transfers[0].to, to);
    assert!(!window.covers_requested_history());
    let encoded = serde_json::to_vec(&book.archive()).unwrap();
    let saved: tax::ca::acb_book::audit::archive::Archive =
        serde_json::from_slice(&encoded).unwrap();
    let cold = saved.restore().unwrap();
    assert_eq!(cold, book);
    assert_eq!(
        cold.observe_property_window(transaction, &scope, day(2026, 11, 15), day(2027, 1, 14))
            .unwrap(),
        window
    );
    assert_eq!(serde_json::to_vec(&cold.archive()).unwrap(), encoded);
    // Names cover observational accounts and lots as well as taxable ones.
    let mut names = tax::custody_identity::Names::default();
    for (index, (id, held)) in f.accounts.iter().enumerate() {
        names.accounts.insert(*id, format!("account-{index}"));
        let TaxAttribution::SoleOwner(owner) = held.tax_attribution else {
            unreachable!()
        };
        names
            .members
            .entry(owner)
            .or_insert_with(|| format!("member-{index}"));
    }
    for (id, lot) in &f.ids {
        names.lots.insert((*id, *lot), "opening".into());
    }
    assert!(book.named_binding(&names).is_err());
    names.lots.insert((account, bought), "purchase".into());
    names.lots.insert((account, part), "split".into());
    assert_eq!(
        serde_yaml::to_string(&book.named_binding(&names).unwrap()).unwrap(),
        serde_yaml::to_string(&cold.named_binding(&names).unwrap()).unwrap()
    );
}

#[test]
fn observational_admission_and_execution_are_atomic_and_never_accept_tax_operations() {
    let f = fixture();
    let (account, lot, binding) = wrapper(&f);
    let mut book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let before = book.clone();
    assert!(
        book.bind_observed_holdings(
            &[(account, f.accounts[&account].clone())].into(),
            &f.holdings,
            &[]
        )
        .is_err()
    );
    assert_eq!(book, before);
    book = opening(&f);
    let before = book.clone();
    assert!(
        book.bind_observed_holdings(
            &[(account, f.accounts[&account].clone())].into(),
            &f.holdings,
            std::slice::from_ref(&binding)
        )
        .is_err()
    );
    assert!(
        book.observe_purchase(binding.clone(), Symbol::new("A"), Decimal::ONE)
            .is_err()
    );
    assert!(
        book.observe_disposal(account, lot, Decimal::from(101))
            .is_err()
    );
    assert!(book.observe_disposal(account, lot, -Decimal::ONE).is_err());
    assert!(
        book.repartition(account, &[lot], &[(lot, Decimal::from(99))])
            .is_err()
    );
    assert!(
        book.observe_retitle(account, MemberId::new(), MemberId::new())
            .is_err()
    );
    assert!(
        book.dispose(account, lot, Decimal::ONE, Currency::from_f64(25.))
            .is_err()
    );
    assert!(
        book.increase_basis(account, lot, Currency::from_f64(1.))
            .is_err()
    );
    assert!(
        book.acquire(
            PropertyBinding {
                lot: LotId::new(),
                ..binding
            },
            Symbol::new("A"),
            Decimal::ONE,
            Currency::from_f64(25.)
        )
        .is_err()
    );
    assert_eq!(book, before);
    let mut damaged = serde_json::to_value(book.archive()).unwrap();
    damaged["baseline"]["observed"]["positions"][0][1]["native_units"] = serde_json::json!("-1");
    let damaged: tax::ca::acb_book::audit::archive::Archive =
        serde_json::from_value(damaged).unwrap();
    assert!(damaged.restore().is_err());
    book.begin_accounting_date(Date::from_ymd(2026, 12, 15).unwrap())
        .unwrap();
    let before = book.clone();
    assert!(
        book.bind_observed_holdings(&BTreeMap::new(), &f.holdings, &[])
            .is_err()
    );
    assert_eq!(book, before);
}
