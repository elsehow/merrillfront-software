use super::*;
use domain::time::Date;

fn roundtrip(p: &PortfolioState) -> PortfolioState {
    let bytes = serde_json::to_vec(&p.archive().unwrap()).unwrap();
    let saved: Archive = serde_json::from_slice(&bytes).unwrap();
    let restored = saved.restore(p.original_acquisition_history()).unwrap();
    assert_eq!(&restored, p);
    assert_eq!(
        serde_json::to_vec(&restored.archive().unwrap()).unwrap(),
        bytes
    );
    restored
}

#[test]
fn original_history_must_be_explicitly_rebound_and_accounts_cannot_duplicate() {
    let mut p = PortfolioState::new(100., 0.5);
    p.install_original_acquisition_history(AcquisitionHistory::default())
        .unwrap();
    let saved = p.archive().unwrap();
    assert!(saved.restore(None).is_err());
    roundtrip(&p);
    let mut value = serde_json::to_value(saved).unwrap();
    let accounts = value["accounts"].as_array_mut().unwrap();
    accounts.push(accounts[0].clone());
    let saved: Archive = serde_json::from_value(value).unwrap();
    assert!(saved.restore(p.original_acquisition_history()).is_err());
}

#[test]
fn malformed_portfolio_values_cannot_restore() {
    let p = PortfolioState::new(100., 0.5);
    let value = serde_json::to_value(p.archive().unwrap()).unwrap();
    for (pointer, replacement) in [
        ("/schema_version", serde_json::json!(2)),
        ("/basis_price_level", serde_json::json!(0.)),
        ("/stock_fraction", serde_json::json!(1.1)),
        ("/accounts/0/1/equity/value", serde_json::json!(-1.)),
    ] {
        let mut changed = value.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        let saved: Archive = serde_json::from_value(changed).unwrap();
        assert!(saved.restore(None).is_err(), "accepted {pointer}");
    }
    assert_eq!(serde_json::to_value(p.archive().unwrap()).unwrap(), value);
}

#[test]
fn missing_legacy_fund_history_stays_unknown_and_invalid_history_cannot_restore() {
    let p = PortfolioState::new(100., 0.5);
    let mut value = serde_json::to_value(p.archive().unwrap()).unwrap();
    for sleeve in ["equity", "bond"] {
        for lot in value["accounts"][0][1][sleeve]["lots"]
            .as_array_mut()
            .unwrap()
        {
            lot.as_object_mut().unwrap().remove("fund_history");
        }
    }
    let saved: Archive = serde_json::from_value(value.clone()).unwrap();
    assert_eq!(saved.restore(None).unwrap(), p);
    let mut history =
        tax::us::fund_loss::CashCapitalHistory::new(Date::from_ymd(2026, 1, 1).unwrap());
    history.capital_per_unit = -1.;
    value["accounts"][0][1]["bond"]["lots"][0]["fund_history"] =
        serde_json::to_value(history).unwrap();
    let saved: Archive = serde_json::from_value(value).unwrap();
    assert_eq!(
        saved.restore(None).unwrap_err(),
        "invalid archived runtime lot"
    );
}
