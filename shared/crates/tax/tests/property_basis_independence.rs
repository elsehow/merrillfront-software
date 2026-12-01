//! Structural prerequisite for finalizing independent properties separately.
//! These are accounting identities, not assumptions about household history.
use domain::{
    AccountType,
    currency::{Currency, CurrencyFacet},
    id::{AccountId, LotId, MemberId},
    symbol::Symbol,
    tax_attribution::TaxAttribution,
    time::Date,
};
use portfolio::{Account, AccountHoldings, Holdings};
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::acb_book::{
    Book, PropertyBinding,
    audit::{BasisAddition, Point},
};

fn at(day: u32) -> Date {
    Date::from_ymd(2026, 11, day).unwrap()
}

fn opening() -> (Book, AccountId, MemberId, [LotId; 2]) {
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
            opened_at: at(1),
            closed_at: None,
            currency: CurrencyFacet::Usd,
        },
    )]);
    let mut holdings = Holdings::default();
    holdings.per_account.insert(
        account,
        AccountHoldings {
            balance: Currency::zero(),
            lots: vec![],
        },
    );
    let mut book = Book::from_holdings(&accounts, &holdings, &[]).unwrap();
    book.begin_accounting_date(at(1)).unwrap();
    let lots = [LotId::new(), LotId::new()];
    for (lot, property, cost) in [(lots[0], "property-A", 200), (lots[1], "property-B", 400)] {
        // Same displayed symbol deliberately does not make these identical property.
        book.acquire(
            PropertyBinding {
                account,
                lot,
                property: property.into(),
                shares_per_native_unit: Decimal::ONE,
            },
            Symbol::new("SAME"),
            Decimal::from(20),
            Currency::new(Decimal::from(cost)),
        )
        .unwrap();
    }
    (book, account, owner, lots)
}

fn sell(book: &mut Book, account: AccountId, lot: LotId, day: u32) -> u64 {
    sell_for(book, account, lot, day, 30.)
}

fn sell_for(book: &mut Book, account: AccountId, lot: LotId, day: u32, proceeds: f64) -> u64 {
    book.begin_accounting_date(at(day)).unwrap();
    book.dispose(account, lot, Decimal::from(2), Currency::from_f64(proceeds))
        .unwrap();
    let Point::After(id) = book.accounting_point().unwrap() else {
        panic!("sale")
    };
    id
}

#[test]
fn independent_finalization_commutes_but_same_property_cannot_skip_a_sale() {
    use domain::quantity::Quantity;
    use tax::ca::superficial_loss::{
        ClosingOwnership, Purchases,
        finalize::{BasisTreatment, Destination, Evidence, Ledger, Outcome, archive::Archive},
    };
    for carry_owner in [false, true] {
        let (mut book, account, owner, [a, b]) = opening();
        let first_a = sell_for(&mut book, account, a, 2, 10.);
        if carry_owner {
            book.carry_owner_cost(owner, MemberId::new()).unwrap();
        }
        let first_b = sell(&mut book, account, b, 3);
        let later_a = sell(&mut book, account, a, 4);
        book.begin_accounting_date(Date::from_ymd(2026, 12, 10).unwrap())
            .unwrap();
        let evidence = |book: &Book, transaction, purchases: i32| {
            let source = book.recorded_sale(transaction).unwrap();
            let date = chrono::NaiveDate::from_ymd_opt(
                source.at.year(),
                source.at.month(),
                source.at.day(),
            )
            .unwrap();
            let (from, through) = tax::replacement_window::Window::STATUTORY
                .bounds(date)
                .unwrap();
            Evidence {
                transaction,
                observed_through: through,
                purchases: Some(Purchases {
                    from,
                    through,
                    units: Quantity::new(Decimal::from(purchases)).into(),
                }),
                closing_ownership: Some(ClosingOwnership {
                    at: through,
                    units: book.owner_pool_shares(source.account, source.lot).unwrap(),
                }),
            }
        };
        let first_treatment = || BasisTreatment {
            destinations: vec![Destination {
                account,
                lot: a,
                effective: Point::After(first_a),
                amount: Currency::from_f64(10.),
            }],
            ..BasisTreatment::none()
        };
        let a_evidence = evidence(&book, first_a, 2);
        let b_evidence = evidence(&book, first_b, 0);
        let later_evidence = evidence(&book, later_a, 0);
        let mut ledger = Ledger::default();
        let mut ordered = book.clone();
        let mut ordered_ledger = Ledger::default();

        assert!(matches!(
            ledger
                .finalize(
                    &mut book,
                    b_evidence.clone(),
                    |_| Ok(BasisTreatment::none())
                )
                .unwrap(),
            Outcome::Finalized { .. }
        ));
        let saved = ledger.archive(&book).unwrap();
        assert_eq!(saved.restore(&book).unwrap(), ledger);
        let retained_branch = ledger.clone();
        let retained_records =
            serde_json::to_value(retained_branch.finalized_records().collect::<Vec<_>>()).unwrap();
        let bytes = serde_json::to_value(saved).unwrap();
        assert_eq!(bytes["schema_version"], 2);
        let mut forged = bytes.clone();
        forged["last_by_property"]["property-A"] = serde_json::json!(first_b);
        assert!(
            serde_json::from_value::<Archive>(forged)
                .unwrap()
                .restore(&book)
                .is_err()
        );
        let mut old_schema = bytes;
        old_schema["schema_version"] = serde_json::json!(1);
        assert!(
            serde_json::from_value::<Archive>(old_schema)
                .unwrap()
                .restore(&book)
                .is_err()
        );

        let before = (book.clone(), ledger.clone());
        assert!(
            ledger
                .finalize(&mut book, later_evidence.clone(), |_| Ok(
                    BasisTreatment::none()
                ))
                .is_err()
        );
        assert_eq!((book.clone(), ledger.clone()), before);
        let b_gain = book.recorded_sale(first_b).unwrap();
        ledger
            .finalize(&mut book, a_evidence.clone(), |_| Ok(first_treatment()))
            .unwrap();
        assert_eq!(book.recorded_sale(first_b).unwrap(), b_gain);
        ledger
            .finalize(&mut book, later_evidence.clone(), |_| {
                Ok(BasisTreatment::none())
            })
            .unwrap();
        assert_eq!(
            ledger.archive(&book).unwrap().restore(&book).unwrap(),
            ledger
        );

        ordered_ledger
            .finalize(&mut ordered, a_evidence, |_| Ok(first_treatment()))
            .unwrap();
        ordered_ledger
            .finalize(&mut ordered, b_evidence, |_| Ok(BasisTreatment::none()))
            .unwrap();
        ordered_ledger
            .finalize(&mut ordered, later_evidence, |_| Ok(BasisTreatment::none()))
            .unwrap();
        assert_eq!(book, ordered);
        assert_eq!(ledger, ordered_ledger);
        assert_eq!(retained_branch.finalized_records().count(), 1);
        assert_eq!(
            serde_json::to_value(retained_branch.finalized_records().collect::<Vec<_>>()).unwrap(),
            retained_records
        );
        assert!(retained_branch.is_finalized(first_b));
        assert!(!retained_branch.is_finalized(first_a));
        assert!(!retained_branch.is_finalized(later_a));
    }
}

#[test]
fn historical_basis_revision_preserves_other_property_sales_and_current_basis() {
    for carry_owner in [false, true] {
        let (mut book, account, owner, [a, b]) = opening();
        let first_a = sell(&mut book, account, a, 2);
        let first_b = sell(&mut book, account, b, 3);
        book.begin_accounting_date(at(4)).unwrap();
        let split = [LotId::new(), LotId::new()];
        book.repartition(
            account,
            &[a],
            &[(split[0], Decimal::from(8)), (split[1], Decimal::from(10))],
        )
        .unwrap();
        if carry_owner {
            book.carry_owner_cost(owner, MemberId::new()).unwrap();
        }
        let later_a = sell(&mut book, account, split[0], 5);
        let later_b = sell(&mut book, account, b, 6);
        let original_b = [
            book.recorded_sale(first_b).unwrap(),
            book.recorded_sale(later_b).unwrap(),
        ];
        let original_basis_b = book.basis_for_lot(account, b).unwrap();
        let original_units_b = book.owner_pool_shares(account, b).unwrap();
        let original_first_a = book.recorded_sale(first_a).unwrap();
        let corrections = book
            .revise_basis(BasisAddition {
                id: "independence-proof".into(),
                effective: Point::After(first_a),
                account,
                lot: a,
                amount: Currency::from_f64(36.),
            })
            .unwrap();
        assert_eq!(
            corrections
                .iter()
                .map(|c| c.transaction)
                .collect::<Vec<_>>(),
            [later_a]
        );
        assert_eq!(book.recorded_sale(first_a).unwrap(), original_first_a);
        assert_eq!(
            [
                book.recorded_sale(first_b).unwrap(),
                book.recorded_sale(later_b).unwrap()
            ],
            original_b
        );
        assert_eq!(book.basis_for_lot(account, b).unwrap(), original_basis_b);
        assert_eq!(
            book.owner_pool_shares(account, b).unwrap(),
            original_units_b
        );
        assert_eq!(book.archive().restore().unwrap(), book);
    }
}

#[test]
fn prepared_sale_reads_preserve_replay_archive_and_branch_isolation() {
    let (mut plain, account, _, [a, b]) = opening();
    let first = sell(&mut plain, account, a, 2);
    let later = sell(&mut plain, account, a, 3);
    let mut prepared = plain.clone();
    let original_archive = serde_json::to_value(plain.archive()).unwrap();
    prepared.prepare_sale_lookup();
    assert_eq!(prepared, plain);
    assert_eq!(
        serde_json::to_value(prepared.archive()).unwrap(),
        original_archive
    );
    // Acquisition IDs and missing IDs must retain the same errors as a scan.
    for id in [0, 1, first, later, u64::MAX] {
        assert_eq!(prepared.recorded_sale(id), plain.recorded_sale(id));
    }
    let untouched_branch = prepared.clone();
    let old_gain = untouched_branch.recorded_sale(later).unwrap();
    let addition = BasisAddition {
        id: "lookup-replay".into(),
        effective: Point::After(first),
        account,
        lot: a,
        amount: Currency::from_f64(36.),
    };
    assert_eq!(
        prepared.revise_basis(addition.clone()).unwrap(),
        plain.revise_basis(addition).unwrap()
    );
    assert_ne!(prepared.recorded_sale(later).unwrap().gain, old_gain.gain);
    assert_eq!(untouched_branch.recorded_sale(later).unwrap(), old_gain);
    assert_eq!(prepared.recorded_sale(later), plain.recorded_sale(later));
    prepared.prepare_sale_lookup();
    assert_eq!(prepared.recorded_sale(later), plain.recorded_sale(later));
    let newest = sell(&mut prepared, account, b, 4);
    assert_eq!(newest, sell(&mut plain, account, b, 4));
    assert_eq!(prepared.recorded_sale(newest), plain.recorded_sale(newest));
    assert!(untouched_branch.recorded_sale(newest).is_err());
    prepared.prepare_sale_lookup();
    prepared.begin_accounting_date(at(5)).unwrap();
    plain.begin_accounting_date(at(5)).unwrap();
    assert_eq!(prepared, plain);
    let restored = prepared.archive().restore().unwrap();
    assert_eq!(restored, plain);
    for id in [first, later, newest] {
        assert_eq!(prepared.recorded_sale(id), restored.recorded_sale(id));
        assert_eq!(prepared.recorded_sale(id), plain.recorded_sale(id));
    }
}

#[test]
fn cached_basis_replay_matches_cold_replay_across_time_order_and_branches() {
    let (mut warm, account, owner, [a, b]) = opening();
    let first = sell(&mut warm, account, a, 2);
    let second = sell(&mut warm, account, b, 3);
    let third = sell(&mut warm, account, a, 4);
    let points = [
        Point::After(first),
        Point::After(first),  // Same prefix, another adjustment.
        Point::After(second), // Advance beyond the cached prefix.
        Point::After(third),
        Point::After(first), // Move backwards; the later cache cannot be used.
        Point::After(second),
    ];
    for (index, point) in points.into_iter().enumerate() {
        let mut cold = warm.archive().restore().unwrap(); // Drops all derived caches.
        let branch = warm.clone();
        let branch_archive = serde_json::to_value(branch.archive()).unwrap();
        let addition = BasisAddition {
            id: format!("ordered-{index}"),
            effective: point,
            account,
            lot: if index % 2 == 0 { a } else { b },
            amount: Currency::from_f64(31.),
        };
        assert_eq!(
            warm.revise_basis(addition.clone()).unwrap(),
            cold.revise_basis(addition.clone()).unwrap()
        );
        assert_eq!(warm, cold);
        assert_eq!(
            serde_json::to_value(warm.archive()).unwrap(),
            serde_json::to_value(cold.archive()).unwrap()
        );
        assert_eq!(
            serde_json::to_value(branch.archive()).unwrap(),
            branch_archive
        );
        assert!(warm.revise_basis(addition).unwrap().is_empty());
    }
    // New mutations after a warmed prefix, including an ownership epoch change.
    let recipient = MemberId::new();
    warm.begin_accounting_date(at(5)).unwrap();
    warm.carry_owner_cost(owner, recipient).unwrap();
    let new_sale = sell(&mut warm, account, a, 6);
    let mut cold = warm.archive().restore().unwrap();
    let revision = BasisAddition {
        id: "before-owner-carry".into(),
        effective: Point::After(second),
        account,
        lot: a,
        amount: Currency::from_f64(47.),
    };
    assert_eq!(
        warm.revise_basis(revision.clone()).unwrap(),
        cold.revise_basis(revision).unwrap()
    );
    assert_eq!(warm.recorded_sale(new_sale), cold.recorded_sale(new_sale));
    assert_eq!(warm, cold);
    let before = warm.clone();
    assert!(
        warm.revise_basis(BasisAddition {
            id: "invalid-cached-destination".into(),
            effective: Point::After(second),
            account,
            lot: LotId::new(),
            amount: Currency::from_f64(10.),
        })
        .is_err()
    );
    assert_eq!(warm, before);
    assert_eq!(warm.archive().restore().unwrap(), warm);
}

#[test]
fn window_queries_match_full_replay_after_cached_and_retroactive_cost_changes() {
    let (mut warm, account, owner, [a, b]) = opening();
    let first = sell(&mut warm, account, a, 2);
    warm.begin_accounting_date(at(3)).unwrap();
    warm.acquire(
        PropertyBinding {
            account,
            lot: LotId::new(),
            property: "property-A".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("SAME"),
        Decimal::from(4),
        Currency::from_f64(40.),
    )
    .unwrap();
    let second = sell(&mut warm, account, b, 3);
    let source = sell(&mut warm, account, a, 4);
    let later = sell(&mut warm, account, a, 5);
    warm.begin_accounting_date(at(6)).unwrap();
    warm.carry_owner_cost(owner, MemberId::new()).unwrap();
    let Point::After(carry) = warm.accounting_point().unwrap() else {
        panic!("carry")
    };
    warm.begin_accounting_date(at(7)).unwrap();
    // Keep different dated checkpoints, then invalidate their prefixes with an
    // earlier correction. Both quantity observations and accounting must agree
    // with a complete archive replay after every step.
    for (index, point) in [first, second, source, later, carry, first, second]
        .into_iter()
        .enumerate()
    {
        let correction = BasisAddition {
            id: format!("window-{index}"),
            effective: Point::After(point),
            account,
            lot: a,
            amount: Currency::from_f64(19.),
        };
        warm.revise_basis(correction).unwrap();
        let cold = warm.archive().restore().unwrap();
        let unchanged = serde_json::to_value(warm.archive()).unwrap();
        for from in [at(2), at(3), at(4)] {
            let scope = BTreeSet::from([account]);
            let actual = warm
                .observe_property_window(source, &scope, from, at(6))
                .unwrap();
            let expected = cold
                .observe_property_window(source, &scope, from, at(6))
                .unwrap();
            assert_eq!(actual, expected);
            assert_eq!(actual.pool_reductions_after_sale, [later]);
            assert_eq!(actual.ownership_changes.len(), 1);
            assert_eq!(actual.ownership_transfers.len(), 1);
            assert_eq!(actual.ownership_transfers[0].transaction, carry);
            assert_eq!(actual.ownership_transfers[0].from, owner);
            assert_eq!(actual.ownership_transfers[0].at, at(6));
            assert_eq!(actual.acquisitions.len(), usize::from(from <= at(3)));
        }
        assert_eq!(serde_json::to_value(warm.archive()).unwrap(), unchanged);
    }
    // A normal append must invalidate only this branch's ordered-node index.
    let other_branch = warm.clone();
    warm.begin_accounting_date(at(8)).unwrap();
    warm.acquire(
        PropertyBinding {
            account,
            lot: LotId::new(),
            property: "property-A".into(),
            shares_per_native_unit: Decimal::ONE,
        },
        Symbol::new("SAME"),
        Decimal::from(3),
        Currency::from_f64(29.),
    )
    .unwrap();
    warm.begin_accounting_date(at(9)).unwrap();
    let scope = BTreeSet::from([account]);
    let actual = warm
        .observe_property_window(source, &scope, at(3), at(8))
        .unwrap();
    let cold = warm.archive().restore().unwrap();
    assert_eq!(
        actual,
        cold.observe_property_window(source, &scope, at(3), at(8))
            .unwrap()
    );
    assert_eq!(actual.acquisitions.len(), 2);
    let before = other_branch
        .observe_property_window(source, &scope, at(3), at(6))
        .unwrap();
    assert_eq!(before.acquisitions.len(), 1);
    assert_eq!(other_branch.archive().restore().unwrap(), other_branch);
}
