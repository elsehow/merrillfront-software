use super::*;

fn populated() -> Windows {
    let mut state = Windows::default();
    let account = AccountId::new();
    state.before_turn(at(6, 1), None).unwrap();
    state.record_purchase(
        account,
        LotId::new(),
        Symbol::new("A"),
        at(6, 2),
        Decimal::ONE,
    );
    state.record_sale(
        account,
        MemberId::new(),
        &sale(LotId::new()),
        at(6, 15),
        valuation(),
    );
    state.record_purchase(
        account,
        LotId::new(),
        Symbol::new("A"),
        at(6, 20),
        Decimal::from(2),
    );
    state.before_turn(at(6, 20), None).unwrap();
    state
}

fn roundtrip(state: &Windows) -> Windows {
    let bytes = serde_json::to_vec(state).unwrap();
    let restored: Windows = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(&restored, state);
    assert_eq!(serde_json::to_vec(&restored).unwrap(), bytes);
    restored
}

#[test]
fn pending_archive_keeps_original_valuation_purchases_and_closing_boundary() {
    roundtrip(&Windows::default());
    let mut original = populated();
    let mut restored = roundtrip(&original);
    assert_eq!(restored.pending[0].model_purchases.len(), 2);
    for today in [at(7, 15), at(7, 16), at(8, 1)] {
        let expected = original.before_turn(today, None).unwrap();
        let actual = restored.before_turn(today, None).unwrap();
        assert_eq!(actual, expected);
        assert_eq!(restored, original);
        if today == at(7, 16) {
            assert_eq!(actual.len(), 1);
            assert_eq!(actual[0].source_valuation, valuation());
            assert_eq!(actual[0].closing_custody, ClosingCustody::MissingBook);
        } else {
            assert!(actual.is_empty());
        }
        restored = roundtrip(&restored);
    }
}

#[test]
fn pending_archive_rejects_inconsistent_clock_dates_quantities_and_purchase_cache() {
    let original = populated();
    let value = serde_json::to_value(&original).unwrap();
    for (pointer, replacement) in [
        ("/schema_version", serde_json::json!(2)),
        ("/first_boundary", serde_json::Value::Null),
        ("/last_boundary", serde_json::to_value(at(7, 16)).unwrap()),
        (
            "/pending/0/closes_at",
            serde_json::to_value(at(7, 14)).unwrap(),
        ),
        ("/pending/0/model_observed_from", serde_json::Value::Null),
        ("/pending/0/source_sale/quantity", serde_json::json!(-1.)),
        (
            "/pending/0/source_sale/exact_quantity",
            serde_json::Value::Null,
        ),
        (
            "/pending/0/source_valuation/usd_price_level",
            serde_json::json!("0"),
        ),
        (
            "/pending/0/model_purchases/0/at",
            serde_json::to_value(at(3, 1)).unwrap(),
        ),
        ("/pending/0/model_purchases", serde_json::json!([])),
        (
            "/purchases/0/0/1",
            serde_json::to_value(LotId::new()).unwrap(),
        ),
    ] {
        let mut changed = value.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        assert!(
            serde_json::from_value::<Windows>(changed).is_err(),
            "accepted {pointer}"
        );
    }
    for pointer in ["/purchases", "/pending/0/model_purchases"] {
        let mut changed = value.clone();
        let values = changed
            .pointer_mut(pointer)
            .unwrap()
            .as_array_mut()
            .unwrap();
        values.push(values[0].clone());
        assert!(serde_json::from_value::<Windows>(changed).is_err());
    }
    assert_eq!(serde_json::to_value(&original).unwrap(), value);
}
