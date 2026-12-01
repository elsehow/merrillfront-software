use super::*;
use serde_json::{Value, json};
use tax::ca::acb_book::audit::archive::Archive;

fn roundtrip(book: &Book) -> Book {
    let raw = serde_json::to_vec(&book.archive()).unwrap();
    let saved: Archive = serde_json::from_slice(&raw).unwrap();
    let restored = saved.restore().unwrap();
    assert_eq!(restored, *book);
    assert_eq!(serde_json::to_vec(&restored.archive()).unwrap(), raw);
    restored
}

#[test]
fn version_one_decimal_quantity_archives_still_restore() {
    let f = fixture();
    let book = dated_book(&f);
    let mut value = serde_json::to_value(book.archive()).unwrap();
    assert_eq!(value["schema_version"], 2);
    value["schema_version"] = serde_json::json!(1);
    assert_eq!(
        serde_json::from_value::<Archive>(value)
            .unwrap()
            .restore()
            .unwrap(),
        book
    );
}

#[test]
fn archive_rejects_custody_whose_property_conversion_would_round() {
    let f = fixture();
    let book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let mut value = serde_json::to_value(book.archive()).unwrap();
    let positions = value["baseline"]["positions"].as_array_mut().unwrap();
    let mut dust = positions[0].clone();
    dust[0][1] = serde_json::to_value(LotId::new()).unwrap();
    dust[1]["native_units"] = json!("0.0000000000000000000000000001");
    dust[1]["shares_per_native_unit"] = json!("0.1");
    positions.push(dust);
    // A rounded product becomes zero and leaves the pool apparently equal.
    // The exact 1e-29 property shares are not a supported native lot instead.
    let archive: Archive = serde_json::from_value(value).unwrap();
    assert_eq!(
        archive.restore().unwrap_err(),
        "archived ACB unit conversion loses precision"
    );
}

#[test]
fn archived_baseline_keeps_exact_costs_scales_and_excluded_custody() {
    let f = fixture();
    let book = Book::from_holdings(&f.accounts, &f.holdings, &f.bindings).unwrap();
    let mut restored = roundtrip(&book);
    assert_eq!(restored.accounting_date(), None);
    assert!(restored.tax_owner(f.ids[3].0).is_err());
    restored
        .begin_accounting_date(Date::from_ymd(2026, 12, 15).unwrap())
        .unwrap();
    roundtrip(&restored);
    assert_eq!(book.accounting_date(), None);
}

#[test]
fn archived_revisions_preserve_ids_retired_lots_and_future_reassessment() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    book.dispose(account, lot, Decimal::from(10), Currency::from_f64(100.))
        .unwrap();
    let effective = book.accounting_point().unwrap();
    book.begin_accounting_date(Date::from_ymd(2027, 1, 15).unwrap())
        .unwrap();
    book.dispose(account, lot, Decimal::from(90), Currency::from_f64(1000.))
        .unwrap();
    let a = addition(&f, "z-first", effective.clone(), 100.);
    let b = addition(&f, "a-second", effective.clone(), 100.);
    book.revise_basis(a.clone()).unwrap();
    book.revise_basis(b.clone()).unwrap();
    let mut restored = roundtrip(&book);
    assert_eq!(
        restored.native_position(account, lot).unwrap().1,
        Decimal::ZERO
    );
    assert!(restored.revise_basis(a).unwrap().is_empty());
    assert!(restored.revise_basis(b).unwrap().is_empty());
    let third = addition(&f, "third", effective, 70.);
    assert_eq!(
        restored.revise_basis(third.clone()).unwrap(),
        book.revise_basis(third).unwrap()
    );
    assert_eq!(restored, book);
    let fresh = LotId::new();
    for target in [&mut book, &mut restored] {
        target
            .begin_accounting_date(Date::from_ymd(2027, 2, 1).unwrap())
            .unwrap();
        target
            .acquire(
                PropertyBinding {
                    lot: fresh,
                    ..f.bindings[0].clone()
                },
                Symbol::new("A"),
                Decimal::from(7),
                Currency::from_f64(200.),
            )
            .unwrap();
    }
    assert_eq!(restored, book);
    roundtrip(&restored);
}

fn reject(value: Value) {
    let saved: Archive = serde_json::from_value(value).unwrap();
    assert!(saved.restore().is_err());
}

#[test]
fn malformed_archives_cannot_install_custody_or_cached_gains() {
    let f = fixture();
    let (account, lot) = f.ids[0];
    let mut book = dated_book(&f);
    book.dispose(account, lot, Decimal::from(10), Currency::from_f64(200.))
        .unwrap();
    book.revise_basis(addition(&f, "known", Point::Opening, 100.))
        .unwrap();
    let value = serde_json::to_value(book.archive()).unwrap();
    for (path, replacement) in [
        ("/schema_version", json!(3)),
        ("/baseline/pools/0/2", json!("999")),
        ("/baseline/pools/0/3", json!("-1")),
        ("/baseline/positions/0/1/native_units", json!("-1")),
        ("/baseline/positions/0/1/shares_per_native_unit", json!("0")),
        ("/journal/next", json!(100)),
        ("/journal/at", json!("2020-01-01")),
        ("/journal/entries/0/id", json!(999)),
        ("/journal/entries/0/at", json!("2027-01-01")),
        ("/journal/entries/1/gain", json!("999")),
        ("/journal/additions/known/id", json!("changed")),
        ("/journal/additions/known/amount", json!("101")),
        ("/journal/additions/known/effective", json!({"After":999})),
    ] {
        let mut changed = value.clone();
        *changed.pointer_mut(path).unwrap() = replacement;
        reject(changed);
    }
    for path in ["/baseline/pools", "/baseline/positions", "/journal/entries"] {
        let mut changed = value.clone();
        let rows = changed.pointer_mut(path).unwrap().as_array_mut().unwrap();
        rows.push(rows[0].clone());
        reject(changed);
    }
    let mut changed = value;
    changed["baseline"]["excluded_accounts"] = json!([account]);
    reject(changed);
    roundtrip(&book);
}

#[test]
fn archive_is_flat_even_after_a_long_persistent_history() {
    let f = fixture();
    let mut book = dated_book(&f);
    let (account, lot) = f.ids[0];
    for _ in 0..2048 {
        book.increase_basis(account, lot, Currency::from_f64(0.01))
            .unwrap();
    }
    roundtrip(&book);
}
