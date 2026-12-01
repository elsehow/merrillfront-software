//! Invented analysis assumptions are never evidence admission.
use serde_json::{Value, json};
use tax_optimize::composition_optimizer::{ReviewRequest, review};
use tax_optimize::composition_scenario::{
    ScenarioRequest, SensitivityRequest, compile, sensitivity,
};

fn input() -> Value {
    json!({"template":{"projection":{"schema_version":2,"composition_id":"a".repeat(64),
        "target_fund":"VT","book":{"funds":{},"direct":{"A":"A"}},
        "allocation":{"equity":"1","bond":"0","reit":"0","cash":"0"},
        "holdings":[{"symbol":"A","asset_class":"Equity","value_usd":"1000"}]},
        "instruments":{"A":"Equity","VT":"Equity"},"max_company_drift_weight":"0.1"},
        "stock_rows":{"VT":[{"group":"A","amount":"1"},{"group":"unmatched:VT:1","amount":"1"}]},
        "assumptions":["Invented physical-stock-only scenario"]})
}

#[test]
fn all_rows_including_unknowns_are_in_denominator() {
    let scenario = compile(serde_json::from_value(input()).unwrap()).unwrap();
    assert!(!scenario.recommendation_eligible);
    let vt = &scenario.model_request.projection.book.funds[&domain::symbol::Symbol::new("VT")];
    assert_eq!(vt["A"].value().to_string(), "0.50");
    assert_eq!(vt["unmatched:VT:1"].value().to_string(), "0.50");
    assert_eq!(scenario.assumptions.len(), 1);
}

#[test]
fn negative_empty_and_unexplained_scenarios_are_rejected() {
    for case in 0..3 {
        let mut value = input();
        match case {
            0 => value["stock_rows"]["VT"][0]["amount"] = json!("-1"),
            1 => value["stock_rows"]["VT"] = json!([]),
            _ => value["assumptions"] = json!([]),
        }
        let request: ScenarioRequest = serde_json::from_value(value).unwrap();
        assert!(compile(request).is_err());
    }
}

#[test]
fn error_stress_can_erase_a_point_improvement() {
    let scenario = compile(serde_json::from_value(input()).unwrap()).unwrap();
    let model = serde_json::to_value(scenario.model_request).unwrap();
    let request:ReviewRequest=serde_json::from_value(json!({"model":model,"trades":[
        {"symbol":"A","delta_usd":"-800"},{"symbol":"VT","delta_usd":"800"}],"transaction_cost_usd":"0"})).unwrap();
    let result = review(&request).unwrap();
    assert!(result.within_band);
    let stress: SensitivityRequest =
        serde_json::from_value(json!({"review":result,"drift_error_weights":["0","0.2"]})).unwrap();
    let rows = sensitivity(stress).unwrap();
    assert!(rows[0].improvement_survives_assumed_bound);
    assert!(!rows[1].improvement_survives_assumed_bound);
    assert_eq!(
        rows[1].before_max_absolute_drift_usd[0].to_string(),
        "300.00"
    );
    assert_eq!(
        rows[1].after_max_absolute_drift_usd[1].to_string(),
        "300.00"
    );
}

#[test]
fn zero_value_futures_and_signed_cash_have_nonzero_correction() {
    use tax_optimize::composition_scenario::{BasketRequest, basket_diagnostic};
    let make = |cash: &str, notional: &str| -> BasketRequest {
        serde_json::from_value(
            json!({"position_before_usd":"1000", "position_after_usd":"200",
            "rows":[{"category":"Equity","market_value_usd":"900","notional_value_usd":"900"},
            {"category":"Cash","market_value_usd":cash,"notional_value_usd":cash},
            {"category":"Futures","market_value_usd":"0","notional_value_usd":notional}]}),
        )
        .unwrap()
    };
    let report = basket_diagnostic(make("100", "-200")).unwrap();
    assert_eq!(report.gross_futures_notional_usd.to_string(), "200");
    assert_eq!(
        report.conditional_correction_before_usd.to_string(),
        "300.00"
    );
    assert_eq!(report.conditional_correction_after_usd.to_string(), "60.00");
    assert!(!report.recommendation_eligible);
    // A financed basket is not silently forced back to unit stock exposure.
    let report = basket_diagnostic(make("-100", "0")).unwrap();
    assert_eq!(
        report.conditional_correction_before_usd.to_string(),
        "125.000"
    );
    assert!(basket_diagnostic(make("-900", "0")).is_err());
    let mut unsupported = make("100", "0");
    unsupported.rows[2].category = "Options".into();
    assert!(basket_diagnostic(unsupported).is_err());
    let mut wrong_notional = make("100", "0");
    wrong_notional.rows[0].notional_value_usd = rust_decimal::Decimal::ONE;
    assert!(basket_diagnostic(wrong_notional).is_err());
    let mut fx = make("100", "20");
    fx.rows[2].category = "FX".into();
    assert!(basket_diagnostic(fx).is_err());
    let mut fx = make("100", "20");
    fx.rows[2].category = "FX".into();
    fx.assume_fx_has_no_company_equity_exposure = true;
    let result = basket_diagnostic(fx).unwrap();
    assert_eq!(
        result.gross_futures_notional_usd,
        rust_decimal::Decimal::ZERO
    );
}
