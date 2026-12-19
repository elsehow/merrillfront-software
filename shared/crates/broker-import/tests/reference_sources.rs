use mf_broker_import::composition_source;
use serde_json::{Value, json};

#[test]
fn composition_preserves_display_precision_and_refuses_conflicting_values() {
    let mut raw = json!({"holdingDetails":{"asOfDate":"09/30/2026","equityHoldings":[
        {"securityLongDescription":"Invented stock","marketValuePercentage":"90%","marketValueBaseCurrency":"$1,234"},
        {"securityLongDescription":"Invented small stock","marketValuePercentage":"0.00%","marketValueBaseCurrency":"$0"},
        {"securityLongDescription":"Invented missing stock","marketValuePercentage":""}],
        "derivativeHoldings":[{"marketValuePercentage":"0.00%"}],
        "shortTermReservesHoldings":[{"marketValuePercentage":"10%"}]}});
    let parse = |raw: &Value| composition_source::parse("vanguard", raw.to_string().as_bytes());
    let result = parse(&raw).unwrap();
    let rows = &result["reported_stock_values"]["rows"];
    assert_eq!(rows[0]["market_value_decimal"], "1234");
    assert_eq!(rows[1]["market_value_decimal"], "0");
    assert!(rows[2]["market_value_decimal"].is_null());
    assert_eq!(
        rows[0]["reported_value_display"],
        json!({"source_field":"marketValueBaseCurrency","source_text":"$1,234","quantum":"1"})
    );
    assert_eq!(result["coverage"]["unweighted_equity_rows"], 1);
    assert_eq!(
        result["coverage"]["reported_categories"]["derivatives"],
        json!({"rows":1,"reported_weight":"0","unweighted_rows":0})
    );
    assert_eq!(
        result["coverage"]["reported_categories"]["short_term_reserves"]["reported_weight"],
        "0.1"
    );
    let field = "/holdingDetails/equityHoldings/0/marketValueBaseCurrency";
    *raw.pointer_mut(field).unwrap() = json!("$1,234.50");
    assert_eq!(
        parse(&raw).unwrap()["reported_stock_values"]["rows"][0]["reported_value_display"]["quantum"],
        "0.01"
    );
    for bad in [
        json!("$1,23"),
        json!("$NaN"),
        json!("-$1"),
        json!(1234),
        json!("$1000000000000001"),
        json!("1234"),
    ] {
        *raw.pointer_mut(field).unwrap() = bad;
        assert!(parse(&raw).is_err());
    }
    *raw.pointer_mut(field).unwrap() = json!("$1,234");
    raw["holdingDetails"]["equityHoldings"][0]["marketValue"] = json!(999);
    assert!(format!("{:#}", parse(&raw).unwrap_err()).contains("Conflicting"));
}
