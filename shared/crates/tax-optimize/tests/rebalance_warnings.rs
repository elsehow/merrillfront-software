//! Invented evidence tests: dates, zero-net derivatives, unknowns and scope.
use serde_json::{Value, json};
use tax_optimize::rebalance_warnings::{WarningCode as C, WarningRequest, assess, catalog};

fn request() -> Value {
    json!({"evaluated_on":"2026-11-10","identity_basis":"identifiers_only_v1",
        "sources":[{"symbol":"INVENTED","as_of":"2026-09-30","checked_on":"2026-11-10",
        "max_holdings_age_days":40,"max_checked_age_days":7,"source_id":"invented-source",
        "zero_weight_rows":2}]})
}
#[test]
fn recent_download_does_not_reset_holdings_age() {
    let report = assess(serde_json::from_value(request()).unwrap()).unwrap();
    let stale = report
        .warnings
        .iter()
        .find(|w| w.code == C::HoldingsStale)
        .unwrap();
    assert_eq!(stale.evidence["age_days"], "41");
    assert_eq!(stale.evidence["limit_days"], "40");
    assert!(!report.warnings.iter().any(|w| w.code == C::RefreshStale));
    assert!(report.warnings.iter().any(|w| w.code == C::ZeroWeightRows));
    assert!(!report.execution_authority);
    let mut value = request();
    value["evaluated_on"] = json!("2026-11-09");
    let report = assess(serde_json::from_value(value).unwrap()).unwrap();
    assert!(!report.warnings.iter().any(|w| w.code == C::HoldingsStale));
    assert!(
        report
            .warnings
            .iter()
            .any(|w| w.code == C::FutureSourceDate)
    );
}
#[test]
fn zero_net_nonstock_and_unknown_dollars_remain_distinct() {
    let projection=tax_optimize::composition::project(&serde_json::from_value(json!({
        "schema_version":2,"composition_id":"a".repeat(64),"target_fund":"VT",
        "target_basis":"published_stock_only_v1",
        "allocation":{"equity":"1","bond":"0","reit":"0","cash":"0"},
        "holdings":[{"symbol":"VT","asset_class":"Equity","value_usd":"1000"}],
        "book":{"funds":{"VT":{"cedar":"0.8"}},"direct":{},"fund_coverage":{"VT":{
            "published_equity_weight":"0.9","unweighted_equity_rows":0,"zero_weight_equity_rows":0,
            "reported_categories":{"futures":{"reported_weight":"0","rows":1,"unweighted_rows":0}}}}}
    })).unwrap()).unwrap();
    let mut value = request();
    value["projection"] = serde_json::to_value(projection).unwrap();
    let report = assess(serde_json::from_value(value).unwrap()).unwrap();
    assert!(
        report
            .warnings
            .iter()
            .any(|w| w.code == C::NonstockExposureUnquantified)
    );
    let gap = report
        .warnings
        .iter()
        .find(|w| w.code == C::IdentityUnresolved && w.scope == "actual")
        .unwrap();
    assert_eq!(
        gap.evidence["amount_usd"]
            .parse::<rust_decimal::Decimal>()
            .unwrap(),
        rust_decimal::Decimal::from(100)
    );
    assert!(
        report
            .warnings
            .iter()
            .any(|w| w.code == C::OutsideStockBasis && w.scope == "actual")
    );
}
#[test]
fn assumptions_and_unassessed_domains_are_not_an_all_clear() {
    let value = json!({"evaluated_on":"2026-11-10","analysis_only":true,
        "assumptions":["invented cross-date mapping"],"findings":[
        {"code":"taxes_omitted","scope":"proposal"},
        {"code":"taxes_omitted","scope":"proposal"},
        {"code":"taxes_omitted","scope":"other_account"}]});
    let report = assess(serde_json::from_value(value.clone()).unwrap()).unwrap();
    assert!(report.unassessed_domains.contains(&"source_freshness"));
    assert!(report.warnings.iter().any(|w| w.code == C::AnalysisOnly));
    assert_eq!(
        report
            .warnings
            .iter()
            .filter(|w| w.code == C::TaxesOmitted)
            .count(),
        2
    );
    assert_eq!(
        serde_json::to_value(&report).unwrap(),
        serde_json::to_value(assess(serde_json::from_value(value).unwrap()).unwrap()).unwrap()
    );
    assert!(
        serde_json::from_value::<WarningRequest>(json!({"evaluated_on":"2026-11-31"})).is_err()
    );
    let entries = catalog();
    let unique: std::collections::BTreeSet<_> = entries.iter().map(|w| w.code).collect();
    assert_eq!(unique.len(), entries.len());
    assert!(
        entries
            .iter()
            .all(|w| !w.message.is_empty() && !w.next_action.is_empty())
    );
}

#[test]
fn an_explicit_rescale_is_reported_per_fund_with_the_share_ignored() {
    let projection = tax_optimize::composition::project(&serde_json::from_value(json!({
        "schema_version":2,"composition_id":"a".repeat(64),"target_fund":"VT",
        "target_basis":"published_stock_only_v1","max_ignored_fund_weight":"0.12",
        "allocation":{"equity":"1","bond":"0","reit":"0","cash":"0"},
        "holdings":[{"symbol":"VT","asset_class":"Equity","value_usd":"1000"}],
        "book":{"funds":{"VT":{"cedar":"0.9"}},"direct":{},"fund_coverage":{"VT":{
            "published_equity_weight":"0.9","unweighted_equity_rows":0,"zero_weight_equity_rows":0,
            "reported_categories":{"futures":{"reported_weight":"0","rows":1,"unweighted_rows":0}}}}}
    })).unwrap()).unwrap();
    let mut value = request();
    value["projection"] = serde_json::to_value(projection).unwrap();
    let report = assess(serde_json::from_value(value).unwrap()).unwrap();
    let logged = report
        .warnings
        .iter()
        .find(|w| w.code == C::FundNormalized)
        .unwrap();
    assert_eq!(logged.scope, "actual");
    assert_eq!(logged.evidence["fund"], "VT");
    assert_eq!(logged.evidence["ignored_weight"], "0.1");
    assert_eq!(
        logged.evidence["ignored_usd"]
            .parse::<rust_decimal::Decimal>()
            .unwrap(),
        rust_decimal::Decimal::from(100)
    );
    assert_eq!(logged.evidence["nonstock_rows"], "1");
    // The rescale replaces the unmodeled-exposure findings; it does not add to them.
    assert!(!report.warnings.iter().any(|w| matches!(
        w.code,
        C::NonstockExposureUnquantified | C::OutsideStockBasis
    )));
    assert!(
        serde_json::to_string(&report.warnings)
            .unwrap()
            .contains("fund_normalized")
    );
}
