//! Invented holdings, no market data or forecasts.
use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use serde_json::json;
use tax_optimize::composition::{ProjectionRequest, project};

fn request() -> ProjectionRequest {
    serde_json::from_value(json!({
        "schema_version":2, "composition_id":"a".repeat(64), "target_fund":"VT",
        "book":{"funds":{"VT":{"A":"0.6","B":"0.4"},"OTHER":{"A":"0.2","B":"0.8"}},
                "direct":{"A":"A","A.B":"A"},
                "fund_coverage":{
                    "VT":{"published_equity_weight":"1","unweighted_equity_rows":0,"zero_weight_equity_rows":0,"reported_categories":{}},
                    "OTHER":{"published_equity_weight":"1","unweighted_equity_rows":0,"zero_weight_equity_rows":0,"reported_categories":{}}
                }},
        "allocation":{"equity":"0.7","bond":"0.2","reit":"0","cash":"0.1"},
        "holdings":[
            {"symbol":"A","asset_class":"Equity","value_usd":"200"},
            {"symbol":"A.B","asset_class":"Equity","value_usd":"100"},
            {"symbol":"OTHER","asset_class":"Equity","value_usd":"400"},
            {"symbol":"BOND","asset_class":"Bond","value_usd":"200"},
            {"symbol":"USD","asset_class":"Cash","value_usd":"100"}
        ]
    }))
    .unwrap()
}

fn usd(n: i64) -> Currency<USD> {
    Currency::new(Decimal::from(n))
}

#[test]
fn direct_and_indirect_ownership_share_a_target_without_changing_bond_cash_policy() {
    let p = project(&request()).unwrap();
    assert_eq!(p.portfolio_usd, usd(1000));
    assert_eq!(p.companies["A"].actual_usd, usd(380));
    assert_eq!(p.companies["A"].target_usd, usd(420));
    assert_eq!(p.companies["A"].drift_usd, usd(-40));
    assert_eq!(p.companies["A"].drift_weight, Some(Decimal::new(-4, 2)));
    assert_eq!(p.companies["B"].drift_usd, usd(40));
    assert_eq!(p.equity.drift_usd, usd(0));
    assert_eq!(p.bonds.drift_usd, usd(0));
    assert_eq!(p.cash.drift_usd, usd(0));
    assert!(p.complete_coverage);
}

#[test]
fn holding_target_fund_has_zero_company_drift() {
    let mut r = request();
    r.holdings.drain(..2);
    r.holdings[0].symbol = domain::symbol::Symbol::new("VT");
    r.holdings[0].value_usd = usd(700);
    let p = project(&r).unwrap();
    assert!(p.companies.values().all(|r| r.drift_usd == usd(0)));
}

#[test]
fn changing_equity_fraction_scales_all_targets_and_leaves_composition_intact() {
    let mut r = request();
    r.allocation.equity = Decimal::new(5, 1).try_into().unwrap();
    r.allocation.bond = Decimal::new(4, 1).try_into().unwrap();
    let p = project(&r).unwrap();
    assert_eq!(p.companies["A"].target_usd, usd(300));
    assert_eq!(p.companies["B"].target_usd, usd(200));
    assert_eq!(p.bonds.target_usd, usd(400));
    assert_eq!(p.cash.target_usd, usd(100));
}

#[test]
fn missing_actual_and_target_never_cancel_into_complete_coverage() {
    let mut r = request();
    r.book.funds.get_mut(&r.target_fund).unwrap().remove("B");
    r.book.direct.clear();
    let p = project(&r).unwrap();
    assert_eq!(p.unresolved_actual_usd, usd(300));
    assert_eq!(p.unresolved_target_usd, usd(280));
    assert!(!p.complete_coverage);
    let actual = p.companies.values().fold(usd(0), |v, c| v + c.actual_usd);
    let target = p.companies.values().fold(usd(0), |v, c| v + c.target_usd);
    assert_eq!(actual + p.unresolved_actual_usd, p.equity.actual_usd);
    assert_eq!(target + p.unresolved_target_usd, p.equity.target_usd);
}

#[test]
fn malformed_allocations_and_weights_are_rejected_at_deserialization() {
    for weight in ["-0.1", "1.1", "NaN"] {
        let mut v = serde_json::to_value(request()).unwrap();
        v["book"]["funds"]["VT"]["A"] = json!(weight);
        assert!(serde_json::from_value::<ProjectionRequest>(v).is_err());
    }
    let mut v = serde_json::to_value(request()).unwrap();
    v["allocation"]["equity"] = json!("0.8");
    assert!(serde_json::from_value::<ProjectionRequest>(v).is_err());
}

#[test]
fn overfull_funds_ambiguous_symbols_and_negative_holdings_are_rejected() {
    let mut r = request();
    r.book
        .funds
        .get_mut(&r.target_fund)
        .unwrap()
        .insert("C".into(), Decimal::new(1, 1).try_into().unwrap());
    assert!(project(&r).is_err());
    let mut r = request();
    r.book.direct.insert(r.target_fund.clone(), "A".into());
    assert!(project(&r).is_err());
    let mut r = request();
    r.holdings[0].value_usd = usd(-1);
    assert!(project(&r).is_err());
}

#[test]
fn empty_portfolio_has_no_nan_weights() {
    let mut r = request();
    r.holdings.clear();
    let p = project(&r).unwrap();
    assert_eq!(p.portfolio_usd, usd(0));
    assert_eq!(p.equity.drift_weight, None);
    serde_json::to_string(&p).unwrap();
}
