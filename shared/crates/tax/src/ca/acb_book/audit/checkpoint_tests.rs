use super::*;
use domain::{currency::CurrencyFacet, symbol::Symbol};
use std::collections::BTreeSet;

fn d(month: u32, day: u32) -> Date {
    Date::from_ymd(2026, month, day).unwrap()
}

fn fixture() -> (Book, PropertyBinding) {
    let account = AccountId::new();
    let owner = MemberId::new();
    let accounts = BTreeMap::from([(
        account,
        Account {
            id: account,
            legal_owners: BTreeSet::from([owner]),
            tax_attribution: TaxAttribution::SoleOwner(owner),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: d(1, 1),
            closed_at: None,
            currency: CurrencyFacet::Usd,
        },
    )]);
    let holdings = Holdings {
        per_account: BTreeMap::from([(
            account,
            portfolio::AccountHoldings {
                balance: Currency::from_f64(0.),
                lots: vec![],
            },
        )]),
    };
    let mut book = Book::from_holdings(&accounts, &holdings, &[]).unwrap();
    let binding = PropertyBinding {
        account,
        lot: LotId::new(),
        property: "A".into(),
        shares_per_native_unit: Decimal::ONE,
    };
    book.acquire(
        binding.clone(),
        Symbol::new("A"),
        Decimal::from(100),
        Currency::from_f64(1000.),
    )
    .unwrap();
    book.begin_accounting_date(d(1, 1)).unwrap();
    (book, binding)
}

#[test]
fn monthly_checkpoints_accelerate_window_reads_without_changing_evidence() {
    let (mut book, binding) = fixture();
    let mut last_sale = 0;
    for month in 1..=8 {
        book.begin_accounting_date(d(month, 1)).unwrap();
        book.dispose(
            binding.account,
            binding.lot,
            Decimal::ONE,
            Currency::from_f64(1.),
        )
        .unwrap();
        let Point::After(id) = book.accounting_point().unwrap() else {
            panic!("sale")
        };
        last_sale = id;
    }
    book.begin_accounting_date(d(9, 2)).unwrap();
    let history = book.audit.as_ref().unwrap();
    assert_eq!(history.replay_checkpoints.len(), 4);
    assert!(
        history
            .replay_checkpoints
            .iter()
            .all(|c| c.book.audit.is_none())
    );
    let nodes = history.nodes();
    let before = nodes.partition_point(|n| n.entry.at < d(7, 2));
    let (_, start) = history.replay_start(nodes, before);
    assert_eq!(start, 7); // No replay of the seven earlier monthly disposals.
    let restored = book.archive().restore().unwrap();
    assert!(
        restored
            .audit
            .as_ref()
            .unwrap()
            .replay_checkpoints
            .is_empty()
    );
    assert_eq!(book, restored);
    for from in [d(1, 1), d(7, 2)] {
        assert_eq!(
            book.observe_property_window(
                last_sale,
                &BTreeSet::from([binding.account]),
                from,
                d(9, 1)
            )
            .unwrap(),
            restored
                .observe_property_window(
                    last_sale,
                    &BTreeSet::from([binding.account]),
                    from,
                    d(9, 1)
                )
                .unwrap()
        );
    }
    let before = book.clone();
    book.begin_accounting_date(d(9, 3)).unwrap();
    assert_eq!(book.audit.as_ref().unwrap().replay_checkpoints.len(), 4);
    assert!(book.begin_accounting_date(d(8, 1)).is_err());
    assert_eq!(book.audit.as_ref().unwrap().replay_checkpoints.len(), 4);
    assert_eq!(
        before.archive().restore().unwrap().accounting_date(),
        Some(d(9, 2))
    );
}

#[test]
fn earlier_basis_revision_invalidates_monthly_prefixes_without_changing_other_branches() {
    let (mut book, binding) = fixture();
    for month in 1..=4 {
        book.begin_accounting_date(d(month, 1)).unwrap();
        book.dispose(
            binding.account,
            binding.lot,
            Decimal::ONE,
            Currency::from_f64(1.),
        )
        .unwrap();
    }
    book.begin_accounting_date(d(5, 2)).unwrap();
    let untouched = book.clone();
    let mut uncached = book.archive().restore().unwrap();
    let addition = BasisAddition {
        id: "retroactive".into(),
        effective: Point::After(0),
        account: binding.account,
        lot: binding.lot,
        amount: Currency::from_f64(20.),
    };
    assert_eq!(
        book.revise_basis(addition.clone()).unwrap(),
        uncached.revise_basis(addition).unwrap()
    );
    assert_eq!(book, uncached);
    let history = book.audit.as_ref().unwrap();
    // The four-entry bound can discard an old reusable prefix, but cannot use
    // a newer cached state whose immutable history was replaced by correction.
    let (_, start) = history.replay_start(history.nodes(), history.nodes().len());
    assert!(start <= 1);
    let original_history = untouched.audit.as_ref().unwrap();
    assert_eq!(
        original_history.replay_start(original_history.nodes(), 4).1,
        4
    );
    assert_ne!(book, untouched);
    assert_eq!(untouched, untouched.archive().restore().unwrap());
}
