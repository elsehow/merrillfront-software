use super::finalization::{destination, evidence, scenario};
use super::*;
use tax::ca::superficial_loss::finalize::{BasisTreatment, Ledger, Outcome, archive::Archive};

pub(super) fn roundtrip(book: &mut Book, ledger: &mut Ledger) {
    let original = (book.clone(), ledger.clone());
    let saved = ledger.archive(book).unwrap();
    let bytes = serde_json::to_vec(&saved).unwrap();
    let saved: Archive = serde_json::from_slice(&bytes).unwrap();
    // Restore actual custody/history as well as completed finalizations.
    *book = book.archive().restore().unwrap();
    *ledger = saved.restore(book).unwrap();
    assert_eq!((&*book, &*ledger), (&original.0, &original.1));
    assert_eq!(
        serde_json::to_vec(&ledger.archive(book).unwrap()).unwrap(),
        bytes
    );
}

fn completed() -> (Book, Ledger) {
    let (f, mut book, _, fresh, [first, second]) = scenario();
    let mut ledger = Ledger::default();
    let ev = evidence(&book, first);
    ledger
        .finalize(&mut book, ev, |_| {
            Ok(destination(f.ids[0].0, fresh, first, 100.))
        })
        .unwrap();
    let ev = evidence(&book, second);
    ledger
        .finalize(&mut book, ev, |_| {
            Ok(destination(f.ids[0].0, fresh, second, 3.))
        })
        .unwrap();
    (book, ledger)
}

#[test]
fn completed_restoration_cannot_repost_income_or_cost_and_rejects_wrong_book() {
    let (mut book, mut ledger) = completed();
    let original = book.clone();
    roundtrip(&mut book, &mut ledger);
    let records = ledger
        .finalized_records()
        .map(|r| (r.evidence.clone(), r.treatment.clone()))
        .collect::<Vec<_>>();
    for (evidence, treatment) in records {
        assert_eq!(
            ledger
                .finalize(&mut book, evidence, |_| Ok(treatment))
                .unwrap(),
            Outcome::AlreadyFinalized
        );
    }
    assert_eq!(book, original);
    let (_, wrong, _, _, _) = scenario();
    assert!(ledger.archive(&book).unwrap().restore(&wrong).is_err());
    // Losing a ledger with recorded deferrals cannot become an empty checkpoint.
    assert!(Ledger::default().archive(&book).is_err());
}

#[test]
fn empty_ledger_can_precede_the_first_turn_but_completed_records_require_history() {
    let f = fixture();
    let mut opening = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let mut empty = Ledger::default();
    roundtrip(&mut opening, &mut empty);
    assert!(opening.accounting_date().is_none());
    let (book, ledger) = completed();
    assert!(ledger.archive(&book).unwrap().restore(&opening).is_err());
}

#[test]
fn altered_source_assessment_treatment_or_prefix_rejects_without_mutation() {
    let (book, ledger) = completed();
    let value = serde_json::to_value(ledger.archive(&book).unwrap()).unwrap();
    let original = book.clone();
    let mut changed = vec![];
    for (pointer, replacement) in [
        ("/schema_version", serde_json::json!(3)),
        ("/last_by_property", serde_json::json!({})),
        (
            "/completed/0/source/gain",
            serde_json::to_value(Currency::<domain::currency::CAD>::from_f64(-99.)).unwrap(),
        ),
        ("/completed/0/assessment/tax_year", serde_json::json!(2027)),
        ("/completed/0/evidence/purchases", serde_json::Value::Null),
        (
            "/completed/0/evidence/observed_through",
            serde_json::json!("2027-01-21"),
        ),
        (
            "/completed/0/treatment/destinations/0/amount",
            serde_json::to_value(Currency::<domain::currency::CAD>::from_f64(99.)).unwrap(),
        ),
    ] {
        let mut bad = value.clone();
        *bad.pointer_mut(pointer).unwrap() = replacement;
        changed.push(bad);
    }
    for action in 0..3 {
        let mut bad = value.clone();
        let records = bad["completed"].as_array_mut().unwrap();
        match action {
            0 => {
                records.remove(0);
            }
            1 => records.reverse(),
            _ => records.push(records[0].clone()),
        }
        changed.push(bad);
    }
    for bad in changed {
        let saved: Archive = serde_json::from_value(bad).unwrap();
        assert!(saved.restore(&book).is_err());
        assert_eq!(book, original);
    }
}

#[test]
fn changing_recipient_or_effective_point_cannot_reuse_an_existing_revision() {
    let (book, ledger) = completed();
    let value = serde_json::to_value(ledger.archive(&book).unwrap()).unwrap();
    let records = ledger.finalized_records().collect::<Vec<_>>();
    // Both points follow the first sale and both destinations identify the same
    // property pool. Conservation/property checks alone would admit the edit;
    // exact recorded revision matching must reject it.
    for (field, replacement) in [
        (
            "effective",
            serde_json::to_value(Point::After(records[1].source.transaction)).unwrap(),
        ),
        ("lot", serde_json::to_value(records[0].source.lot).unwrap()),
    ] {
        let mut changed = value.clone();
        changed["completed"][0]["treatment"]["destinations"][0][field] = replacement;
        let saved: Archive = serde_json::from_value(changed).unwrap();
        assert!(saved.restore(&book).is_err());
    }
}

#[test]
fn zero_gain_completion_preserves_absent_replacement_facts() {
    let (f, _, _, _, _) = scenario();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    let cost = book.basis_for_lot(account, lot).unwrap();
    book.dispose(account, lot, Decimal::ONE, cost).unwrap();
    let Point::After(id) = book.accounting_point().unwrap() else {
        panic!("sale");
    };
    book.begin_accounting_date(Date::from_ymd(2027, 1, 20).unwrap())
        .unwrap();
    let mut ev = evidence(&book, id);
    ev.purchases = None;
    ev.closing_ownership = None;
    let mut ledger = Ledger::default();
    ledger
        .finalize(&mut book, ev.clone(), |_| Ok(BasisTreatment::none()))
        .unwrap();
    roundtrip(&mut book, &mut ledger);
    assert_eq!(ledger.finalized_records().next().unwrap().evidence, &ev);
    assert_eq!(
        ledger
            .finalize(&mut book, ev, |_| Ok(BasisTreatment::none()))
            .unwrap(),
        Outcome::AlreadyFinalized
    );
}
