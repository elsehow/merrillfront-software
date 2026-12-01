//! Exercise the bridge with the same original-report + executed-basket fixture,
//! including every missing-prefix and conflicting-instrument variant.
use super::*;
use sim::opening_sales::history::{
    AcquisitionHistory,
    canadian_evidence::{DeclaredScope, WindowEvidence},
};
use tax::ca::acb_book::Book;

pub(super) fn check(
    history: &AcquisitionHistory,
    book: &Book,
    transaction: u64,
    observed: &AcquisitionWindow,
) {
    let sale = book.recorded_sale(transaction).unwrap();
    let scope = DeclaredScope {
        source_member: sale.member,
        property: observed.modeled.property.clone(),
        accounts: observed.modeled.accounts.clone(),
        from: at(9, 5),
        through: at(11, 4),
        source_sha256: "a".repeat(64),
    };
    assert!(matches!(
        history.canadian_window_evidence(book, transaction, None, at(11, 5)),
        Ok(WindowEvidence::MissingScope)
    ));
    let result = history
        .canadian_window_evidence(book, transaction, Some(&scope), at(11, 5))
        .unwrap();
    match (observed.acquired_property_shares().unwrap(), result) {
        (
            Some(units),
            WindowEvidence::Ready {
                evidence,
                observation,
                scope_sha256,
            },
        ) => {
            assert_eq!(*observation, *observed);
            assert_eq!(scope_sha256, scope.source_sha256);
            assert_eq!(evidence.transaction, transaction);
            assert_eq!(evidence.observed_through.to_string(), "2026-11-04");
            let purchases = evidence.purchases.unwrap();
            assert_eq!(purchases.units, units);
            assert_eq!(purchases.from.to_string(), "2026-09-05");
            assert_eq!(purchases.through, evidence.observed_through);
            let closing = evidence.closing_ownership.unwrap();
            assert_eq!(closing.at, evidence.observed_through);
            assert_eq!(
                closing.units,
                observed.modeled.observed_closing_shares().unwrap()
            );
        }
        (
            None,
            WindowEvidence::MissingHistory {
                evidence,
                observation,
            },
        ) => {
            assert_eq!(*observation, *observed);
            assert!(evidence.purchases.is_none());
            let closing = evidence.closing_ownership.unwrap();
            assert_eq!(closing.at, evidence.observed_through);
            assert_eq!(
                closing.units,
                observed.modeled.observed_closing_shares().unwrap()
            );
        }
        other => panic!("coverage changed at finalizer bridge: {other:?}"),
    }
    let all = DeclaredScope {
        accounts: book.tax_accounts().map(|(id, _)| id).collect(),
        ..scope.clone()
    };
    assert!(matches!(
        history.canadian_window_evidence(book, transaction, Some(&all), at(11, 5)),
        Ok(WindowEvidence::MissingHistory { .. })
    ));
    // A supplied clock cannot turn a completed book into an earlier pending
    // observation, nor claim that a later boundary has actually occurred.
    for today in [at(11, 4), at(11, 6)] {
        assert!(
            history
                .canadian_window_evidence(book, transaction, Some(&scope), today)
                .is_err()
        );
    }
    for mutation in 0..6 {
        let mut invalid = scope.clone();
        match mutation {
            0 => invalid.source_member = domain::id::MemberId::new(),
            1 => invalid.property = "other-property".into(),
            2 => invalid.accounts.clear(),
            3 => invalid.from = at(9, 6),
            4 => invalid.through = at(11, 3),
            _ => invalid.source_sha256 = "g".repeat(64),
        }
        assert!(
            history
                .canadian_window_evidence(book, transaction, Some(&invalid), at(11, 5))
                .is_err()
        );
    }
}
