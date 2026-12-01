//! Shared-book fixtures, compiled as a module of ca_acb_book.rs.
use super::*;
use tax::custody_identity::Names;

fn names(f: &Fixture) -> Names {
    let mut names = Names::default();
    for (index, (account, lot)) in f.ids.iter().enumerate() {
        names.accounts.insert(*account, format!("account-{index}"));
        names.lots.insert((*account, *lot), "source-row-0".into());
        let TaxAttribution::SoleOwner(owner) = f.accounts[account].tax_attribution else {
            panic!()
        };
        let count = names.members.len();
        names
            .members
            .entry(owner)
            .or_insert_with(|| format!("owner-{count}"));
    }
    names
}

fn encoded(book: &Book, names: &Names) -> Vec<u8> {
    serde_yaml::to_string(&book.named_binding(names).unwrap())
        .unwrap()
        .into_bytes()
}

#[test]
fn full_named_history_is_stable_across_compilations_and_covers_all_operation_kinds() {
    let run = || {
        let f = fixture();
        let mut names = names(&f);
        let mut book = dated_book(&f);
        let (account, lot) = f.ids[0];
        let (new, part) = (LotId::new(), LotId::new());
        names.lots.insert((account, new), "opening-buy-0".into());
        names.lots.insert((account, part), "partition-0".into());
        book.acquire(
            PropertyBinding {
                lot: new,
                ..f.bindings[0].clone()
            },
            Symbol::new("A"),
            Decimal::from(10),
            Currency::from_f64(150.),
        )
        .unwrap();
        book.dispose(account, new, Decimal::from(2), Currency::from_f64(20.))
            .unwrap();
        book.remove_units(account, new, Decimal::ONE).unwrap();
        book.repartition(
            account,
            &[new],
            &[(new, Decimal::from(3)), (part, Decimal::from(4))],
        )
        .unwrap();
        book.increase_basis(account, lot, Currency::from_f64(20.))
            .unwrap();
        book.revise_basis(addition(&f, "established-correction", Point::Opening, 210.))
            .unwrap();
        let old = book.tax_owner(account).unwrap();
        let new_owner = book.tax_owner(f.ids[2].0).unwrap();
        book.carry_owner_cost(old, new_owner).unwrap();
        let archived = serde_json::to_vec(&book.archive()).unwrap();
        let restored: tax::ca::acb_book::audit::archive::Archive =
            serde_json::from_slice(&archived).unwrap();
        assert_eq!(restored.restore().unwrap(), book);
        let value = encoded(&book, &names);
        let mut incomplete = names.clone();
        incomplete.lots.remove(&(account, new));
        assert!(book.named_binding(&incomplete).is_err());
        value
    };
    assert_eq!(run(), run());
}

#[test]
fn equal_final_custody_and_cost_do_not_hide_different_opening_proceeds_or_clock() {
    let f = fixture();
    let names = names(&f);
    let mut a = dated_book(&f);
    let mut b = a.clone();
    let (account, lot) = f.ids[0];
    a.dispose(account, lot, Decimal::ONE, Currency::from_f64(10.))
        .unwrap();
    b.dispose(account, lot, Decimal::ONE, Currency::from_f64(11.))
        .unwrap();
    assert_same_cost_and_custody(&a, &b);
    assert_ne!(encoded(&a, &names), encoded(&b, &names));
    let before = encoded(&a, &names);
    a.begin_accounting_date(Date::from_ymd(2026, 12, 16).unwrap())
        .unwrap();
    assert_same_cost_and_custody(&a, &b);
    assert_ne!(encoded(&a, &names), before);
}

#[test]
fn opening_prefix_requires_complete_ordered_source_date_sales_without_later_adjustments() {
    let f = fixture();
    let mut book = dated_book(&f);
    let at = Date::from_ymd(2026, 12, 15).unwrap();
    let (account, lot) = f.ids[0];
    for _ in 0..2 {
        book.dispose(account, lot, Decimal::ONE, Currency::from_f64(10.))
            .unwrap();
    }
    book.validate_opening_execution(at, &[0, 1], &[]).unwrap();
    for ids in [vec![], vec![0], vec![1, 0], vec![0, 0], vec![0, 1, 2]] {
        assert!(book.validate_opening_execution(at, &ids, &[]).is_err());
    }
    let mut revised = book.clone();
    revised
        .revise_basis(addition(&f, "revision", Point::After(1), 20.))
        .unwrap();
    assert!(
        revised
            .validate_opening_execution(at, &[0, 1], &[])
            .is_err()
    );
    let mut adjusted = book.clone();
    adjusted
        .increase_basis(account, lot, Currency::from_f64(20.))
        .unwrap();
    assert!(
        adjusted
            .validate_opening_execution(at, &[0, 1], &[])
            .is_err()
    );
    book.begin_accounting_date(Date::from_ymd(2026, 12, 16).unwrap())
        .unwrap();
    assert!(book.validate_opening_execution(at, &[0, 1], &[]).is_err());
}
