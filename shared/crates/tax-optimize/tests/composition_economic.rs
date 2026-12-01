//! Invented complete NAV ledgers; no provider interpretation or market data.
use serde_json::{Value, json};
use tax_optimize::composition::{ProjectionRequest, project};
use tax_optimize::composition_optimizer::{OptimizerRequest, ReviewRequest, prepare, review};

fn fixture() -> Value {
    json!({"schema_version":2,"composition_id":"a".repeat(64),"target_fund":"VT",
        "target_basis":"published_stock_only_v1",
        "book":{"funds":{"VT":{"A":"0.5","B":"0.5"}},"direct":{},
            "fund_coverage":{"VT":{"published_equity_weight":"1","unweighted_equity_rows":0,
                "zero_weight_equity_rows":0,"reported_categories":{}}}},
        "economic_funds":{"FUND":{"source_id":"b".repeat(64),"source_rows":3,"net_assets":"100",
            "rows":[
                {"row_id":"1".repeat(64),"evidence_id":"e".repeat(64),"nav_value":"110","exposure":{"kind":"stock","company":"A"}},
                {"row_id":"2".repeat(64),"evidence_id":"e".repeat(64),"nav_value":"-10","exposure":{"kind":"financing"}},
                {"row_id":"3".repeat(64),"evidence_id":"e".repeat(64),"nav_value":"0","exposure":{"kind":"derivative","company_exposure":{"B":"-20"}}}
            ]}},
        "allocation":{"equity":"1","bond":"0","reit":"0","cash":"0"},
        "holdings":[{"symbol":"FUND","asset_class":"Equity","value_usd":"1000"}]})
}

#[test]
fn financing_and_zero_fair_value_hedge_do_not_become_missing_cash() {
    let r: ProjectionRequest = serde_json::from_value(fixture()).unwrap();
    let p = project(&r).unwrap();
    assert_eq!(
        p.companies["A"].actual_usd.amount().normalize().to_string(),
        "1100"
    );
    assert_eq!(
        p.companies["B"].actual_usd.amount().normalize().to_string(),
        "-200"
    );
    assert_eq!(
        p.actual_coverage
            .reviewed_noncompany_nav_usd
            .amount()
            .normalize()
            .to_string(),
        "-100"
    );
    assert_eq!(
        p.actual_coverage.mapped_company_usd + p.actual_coverage.reviewed_noncompany_nav_usd,
        p.equity.actual_usd
    );
    assert_eq!(p.cash.actual_usd.amount().normalize().to_string(), "0");
    assert!(p.complete_coverage);
}

#[test]
fn negative_coefficients_survive_optimizer_and_emitted_trade_review() {
    let model = json!({"projection":fixture(),"instruments":{"FUND":"Equity","VT":"Equity"},"max_company_drift_weight":"0.01"});
    let input: OptimizerRequest = serde_json::from_value(model.clone()).unwrap();
    let prepared = prepare(&input).unwrap();
    assert_eq!(
        prepared.exposures[&domain::symbol::Symbol::new("FUND")]["B"]
            .normalize()
            .to_string(),
        "-0.2"
    );
    let r: ReviewRequest = serde_json::from_value(json!({"model":model,"transaction_cost_usd":"0",
        "trades":[{"symbol":"FUND","delta_usd":"-1000"},{"symbol":"VT","delta_usd":"1000"}]}))
    .unwrap();
    let reviewed = review(&r).unwrap();
    assert!(reviewed.within_band);
    assert!(
        reviewed
            .fixed_target_drift_usd
            .values()
            .all(|v| v.is_zero())
    );
}

#[test]
fn missing_delta_nonreconciliation_duplicates_and_hidden_gross_fail() {
    for case in ["delta", "nav", "duplicate", "gross", "overlap", "target"] {
        let mut value = fixture();
        match case {
            "delta" => {
                value["economic_funds"]["FUND"]["rows"][2]["exposure"]["company_exposure"] =
                    Value::Null
            }
            "nav" => value["economic_funds"]["FUND"]["rows"][1]["nav_value"] = json!("-9"),
            "duplicate" => {
                value["economic_funds"]["FUND"]["rows"][1]["row_id"] = json!("1".repeat(64))
            }
            "gross" => {
                value["economic_funds"]["FUND"]["rows"][0]["nav_value"] = json!("100000");
                value["economic_funds"]["FUND"]["rows"][1]["nav_value"] = json!("-99900");
                value["economic_funds"]["FUND"]["rows"][2]["exposure"]["company_exposure"] =
                    json!({"A":"-100000"});
            }
            "overlap" => value["book"]["direct"]["FUND"] = json!("A"),
            "target" => value["economic_funds"]["VT"] = value["economic_funds"]["FUND"].clone(),
            _ => unreachable!(),
        }
        let r: ProjectionRequest = serde_json::from_value(value).unwrap();
        assert!(project(&r).is_err(), "{case}");
    }
}

#[test]
fn repeating_ratios_conserve_nav_separately_from_company_sensitivity() {
    let mut value = fixture();
    value["economic_funds"]["FUND"]["net_assets"] = json!("3");
    value["economic_funds"]["FUND"]["rows"][0]["nav_value"] = json!("1");
    value["economic_funds"]["FUND"]["rows"][1]["nav_value"] = json!("2");
    value["economic_funds"]["FUND"]["rows"][2]["exposure"]["company_exposure"] = json!({"B":"-1"});
    value["holdings"][0]["value_usd"] = json!("101");
    let p = project(&serde_json::from_value(value).unwrap()).unwrap();
    assert_eq!(
        p.actual_coverage.mapped_company_usd + p.actual_coverage.reviewed_noncompany_nav_usd,
        p.equity.actual_usd
    );
    let companies = p
        .companies
        .values()
        .map(|r| r.actual_usd.amount())
        .sum::<rust_decimal::Decimal>();
    assert_eq!(
        companies,
        (p.actual_coverage.mapped_company_usd + p.actual_coverage.derivative_company_exposure_usd)
            .amount()
    );
    assert!(companies.is_zero());
    assert!(p.complete_coverage);
}

#[test]
fn verified_fund_cannot_be_misclassified_as_bond_to_skip_exposure() {
    let mut projection = fixture();
    projection["holdings"][0]["asset_class"] = json!("Bond");
    let r: OptimizerRequest = serde_json::from_value(json!({"projection":projection,
        "instruments":{"FUND":"Bond"},"max_company_drift_weight":"0.1"}))
    .unwrap();
    assert!(prepare(&r).is_err());
}
