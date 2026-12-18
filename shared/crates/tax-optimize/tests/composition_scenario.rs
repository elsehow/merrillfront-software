//! Invented analysis assumptions are never evidence admission.
use serde_json::{Value, json};
use tax_optimize::composition_scenario::{ScenarioRequest, compile};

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
