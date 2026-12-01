//! Invented integration policy, not investment validation.
use serde_json::{Value, json};
use tax_optimize::composition_optimizer::{OptimizerRequest, ReviewRequest, prepare, review};

fn fixture() -> Value {
    json!({"projection": {
        "schema_version":2, "composition_id":"a".repeat(64), "target_fund":"VT",
        "target_basis":"published_stock_only_v1",
        "book":{"funds":{"VT":{"A":"0.5","B":"0.5"}}, "direct":{"A":"A","B":"B"},
            "fund_coverage":{"VT":{"published_equity_weight":"1", "unweighted_equity_rows":0,
                "zero_weight_equity_rows":0,"reported_categories":{}}}},
        "allocation":{"equity":"0.9","bond":"0","reit":"0","cash":"0.1"},
        "holdings":[{"symbol":"A","asset_class":"Equity","value_usd":"800"},
                    {"symbol":"B","asset_class":"Equity","value_usd":"200"},
                    {"symbol":"USD","asset_class":"Cash","value_usd":"100"}]},
        "instruments":{"A":"Equity","B":"Equity","VT":"Equity"},
        "max_company_drift_weight":"0.05"})
}

fn emitted(model: Value, trades: Value, fees: &str) -> ReviewRequest {
    serde_json::from_value(json!({"model":model,"trades":trades,"transaction_cost_usd":fees}))
        .unwrap()
}

#[test]
fn native_constraints_and_review_conserve_cash_and_freeze_target() {
    let request: OptimizerRequest = serde_json::from_value(fixture()).unwrap();
    let model = prepare(&request).unwrap();
    assert_eq!(model.band_usd.to_string(), "55.00");
    assert_eq!(
        model.exposures[&domain::symbol::Symbol::new("VT")]["A"].to_string(),
        "0.5"
    );
    let result = review(&emitted(
        fixture(),
        json!([
        {"symbol":"A","delta_usd":"-250"},{"symbol":"B","delta_usd":"240"}]),
        "0.70",
    ))
    .unwrap();
    assert!(result.within_band);
    assert!(!result.recommendation_eligible);
    assert_eq!(result.after.portfolio_usd.amount().to_string(), "1099.30");
    assert_eq!(result.after.cash.actual_usd.amount().to_string(), "109.30");
    assert_eq!(result.fixed_target_drift_usd["A"].to_string(), "55.00");
    assert_eq!(result.fixed_target_drift_usd["B"].to_string(), "-55.00");
}

#[test]
fn rounding_out_of_band_is_detected() {
    let result = review(&emitted(
        fixture(),
        json!([
        {"symbol":"A","delta_usd":"-250"},{"symbol":"B","delta_usd":"230"}]),
        "1",
    ))
    .unwrap();
    assert!(!result.within_band);
    assert_eq!(result.violations, vec!["B"]);
}

#[test]
fn missing_candidate_estimated_identity_and_source_gaps_block() {
    for kind in [
        "candidate",
        "estimated",
        "unweighted",
        "unmapped",
        "misclassified",
    ] {
        let mut value = fixture();
        match kind {
            "candidate" => value["instruments"]["UNKNOWN"] = json!("Equity"),
            "estimated" => value["projection"]["book"]["estimated_identity_symbols"] = json!(["A"]),
            "unweighted" => {
                value["projection"]["book"]["fund_coverage"]["VT"]["unweighted_equity_rows"] =
                    json!(1)
            }
            "unmapped" => value["projection"]["book"]["funds"]["VT"]["B"] = json!("0.4"),
            "misclassified" => value["instruments"]["A"] = json!("Bond"),
            _ => unreachable!(),
        }
        assert!(
            prepare(&serde_json::from_value(value).unwrap()).is_err(),
            "{kind}"
        );
    }
}

#[test]
fn oversale_repurchase_unknown_trade_and_negative_cash_are_rejected() {
    for trades in [
        json!([{"symbol":"A","delta_usd":"-801"},{"symbol":"A","delta_usd":"801"}]),
        json!([{"symbol":"B","delta_usd":"101"}]),
        json!([{"symbol":"UNKNOWN","delta_usd":"1"}]),
    ] {
        assert!(review(&emitted(fixture(), trades, "0")).is_err());
    }
}

fn uncertain_fixture() -> Value {
    let mut value = fixture();
    value["projection"]["book"]["direct"]
        .as_object_mut()
        .unwrap()
        .remove("A");
    value["projection"]["book"]["funds"]["A"] = json!({"A":"0.95"});
    value["projection"]["book"]["fund_coverage"]["A"] = json!({"published_equity_weight":"1",
        "unweighted_equity_rows":0,"zero_weight_equity_rows":0,"reported_categories":{}});
    value["max_unidentified_weight"] = json!("0.04");
    value
}

#[test]
fn quantified_unknown_stock_is_bounded_without_normalizing_it_away() {
    let value = uncertain_fixture();
    let model = prepare(&serde_json::from_value(value.clone()).unwrap()).unwrap();
    assert_eq!(
        model.uncertainty.as_ref().unwrap().actual_usd,
        rust_decimal::Decimal::from(40)
    );
    // Same trades as the strict case: A known 522.5 + unknown 27.5 <= 550.
    let result = review(&emitted(
        value,
        json!([
        {"symbol":"A","delta_usd":"-250"},{"symbol":"B","delta_usd":"240"}]),
        "0.70",
    ))
    .unwrap();
    assert!(result.within_band);
    assert!(!result.after.complete_coverage);
    let bounds = result.uncertainty.unwrap();
    assert_eq!(bounds.actual_after_usd.to_string(), "27.50");
    assert!(bounds.strict_improvement_certified);
    assert_eq!(
        bounds.after_max_drift_bounds_usd[1],
        rust_decimal::Decimal::from(55)
    );
}

#[test]
fn known_drift_inside_band_can_still_fail_worst_case_and_budget() {
    let value = uncertain_fixture();
    // Known A = 532, inside 495 +/- 55; unknown A = 28 can put it at 560.
    let result = review(&emitted(
        value.clone(),
        json!([
        {"symbol":"A","delta_usd":"-240"},{"symbol":"B","delta_usd":"240"}]),
        "0.70",
    ))
    .unwrap();
    assert!(!result.within_band);
    assert!(result.violations.contains(&"A".into()));
    let mut too_small = value;
    too_small["max_unidentified_weight"] = json!("0.01");
    assert!(prepare(&serde_json::from_value(too_small).unwrap()).is_err());
}

#[test]
fn uncertainty_policy_cannot_hide_unweighted_derivatives_estimates_or_missing_sources() {
    for kind in ["unweighted", "derivatives", "estimated", "missing"] {
        let mut value = uncertain_fixture();
        match kind {
            "unweighted" => {
                value["projection"]["book"]["fund_coverage"]["A"]["unweighted_equity_rows"] =
                    json!(1)
            }
            "derivatives" => {
                value["projection"]["book"]["fund_coverage"]["A"]["reported_categories"]["future"] =
                    json!({"reported_weight":"0", "rows":1, "unweighted_rows":0})
            }
            "estimated" => value["projection"]["book"]["estimated_identity_symbols"] = json!(["A"]),
            "missing" => value["instruments"]["UNKNOWN"] = json!("Equity"),
            _ => unreachable!(),
        }
        assert!(
            prepare(&serde_json::from_value(value).unwrap()).is_err(),
            "{kind}"
        );
    }
}

#[test]
fn unknown_target_does_not_cancel_unknown_actual_or_certify_false_improvement() {
    let mut value = uncertain_fixture();
    value["projection"]["book"]["funds"]["VT"]["A"] = json!("0.46");
    let result = review(&emitted(value, json!([]), "0")).unwrap();
    let bounds = result.uncertainty.unwrap();
    assert_eq!(bounds.target_usd, rust_decimal::Decimal::new(396, 1));
    assert_eq!(bounds.actual_before_usd, rust_decimal::Decimal::from(40));
    assert!(!bounds.strict_improvement_certified);
    assert_eq!(
        bounds.before_max_drift_bounds_usd,
        bounds.after_max_drift_bounds_usd
    );
}

#[test]
fn complete_stock_values_fix_target_weights_without_repairing_actual_funds() {
    let mut value = fixture();
    value["projection"]["target_basis"] = json!("reported_stock_market_values_v1");
    value["projection"]["book"]["fund_coverage"]["VT"]["unweighted_equity_rows"] = json!(1);
    value["projection"]["target_stock_values"] = json!({"source_rows":3,"rows":[
        {"row_id":"1".repeat(64),"company":"A","market_value":"40"},
        {"row_id":"2".repeat(64),"company":"A","market_value":"10"},
        {"row_id":"3".repeat(64),"company":"B","market_value":"50"}]});
    value["instruments"].as_object_mut().unwrap().remove("VT");
    let request: OptimizerRequest = serde_json::from_value(value.clone()).unwrap();
    let model = prepare(&request).unwrap();
    assert_eq!(
        model.before.companies["A"].target_usd.amount(),
        rust_decimal::Decimal::from(495)
    );
    assert!(
        model
            .before
            .target_coverage
            .unweighted_stock_symbols
            .is_empty()
    );
    let result = review(&emitted(
        value.clone(),
        json!([
        {"symbol":"A","delta_usd":"-250"},{"symbol":"B","delta_usd":"240"}]),
        "0.70",
    ))
    .unwrap();
    assert!(result.within_band);
    // An unheld buy candidate still needs actual, unnormalized fund coverage.
    value["instruments"]["VT"] = json!("Equity");
    assert!(
        prepare(&serde_json::from_value(value).unwrap())
            .unwrap_err()
            .to_string()
            .contains("candidate VT")
    );
}

#[test]
fn stock_value_target_preserves_unknowns_and_rejects_incomplete_or_invalid_tables() {
    let mut value = fixture();
    value["projection"]["target_basis"] = json!("reported_stock_market_values_v1");
    value["projection"]["target_stock_values"] = json!({"source_rows":3,"rows":[
        {"row_id":"1".repeat(64),"company":"A","market_value":"49"},
        {"row_id":"2".repeat(64),"company":"B","market_value":"50"},
        {"row_id":"3".repeat(64),"company":null,"market_value":"1"}]});
    assert!(prepare(&serde_json::from_value(value.clone()).unwrap()).is_err());
    value["max_unidentified_weight"] = json!("0.01");
    let model = prepare(&serde_json::from_value(value.clone()).unwrap()).unwrap();
    assert_eq!(
        model.uncertainty.unwrap().target_usd,
        rust_decimal::Decimal::new(99, 1)
    );
    for invalid in [json!(null), json!("-1"), json!("1000000000000001")] {
        let mut bad = value.clone();
        bad["projection"]["target_stock_values"]["rows"][2]["market_value"] = invalid;
        assert!(prepare(&serde_json::from_value(bad).unwrap()).is_err());
    }
    let mut bad = value.clone();
    bad["projection"]["target_stock_values"]["source_rows"] = json!(4);
    assert!(prepare(&serde_json::from_value(bad).unwrap()).is_err());
    let mut bad = value.clone();
    bad["projection"]["target_stock_values"]["rows"][2]["row_id"] = json!("1".repeat(64));
    assert!(prepare(&serde_json::from_value(bad).unwrap()).is_err());
    let mut tiny_unknown = value.clone();
    tiny_unknown["projection"]["target_stock_values"]["rows"][2]["market_value"] =
        json!("0.0000000000000000000000000001");
    assert!(
        prepare(&serde_json::from_value(tiny_unknown).unwrap())
            .unwrap_err()
            .to_string()
            .contains("cannot be represented")
    );
    let mut zero = value.clone();
    for row in zero["projection"]["target_stock_values"]["rows"]
        .as_array_mut()
        .unwrap()
    {
        row["market_value"] = json!("0");
    }
    assert!(prepare(&serde_json::from_value(zero).unwrap()).is_err());
    value["projection"]["target_basis"] = json!("published_stock_only_v1");
    assert!(prepare(&serde_json::from_value(value).unwrap()).is_err());
}

#[test]
fn explicit_nonstock_limit_admits_a_held_fund_and_normalizes_every_unit_exposure() {
    // The benchmark and a held fund both report 2% outside their stocks.
    let mut value = fixture();
    let coverage = json!({"published_equity_weight":"0.98", "unweighted_equity_rows":0,
        "zero_weight_equity_rows":0, "reported_categories":{
            "short_term_reserves":{"reported_weight":"0.02","rows":1,"unweighted_rows":0}}});
    value["projection"]["book"]["funds"] =
        json!({"VT":{"A":"0.49","B":"0.49"}, "HELD":{"B":"0.98"}});
    value["projection"]["book"]["fund_coverage"] = json!({"VT":coverage, "HELD":coverage});
    value["projection"]["holdings"] = json!([
        {"symbol":"A","asset_class":"Equity","value_usd":"500"},
        {"symbol":"HELD","asset_class":"Equity","value_usd":"400"},
        {"symbol":"USD","asset_class":"Cash","value_usd":"100"}]);
    value["instruments"] = json!({"A":"Equity","B":"Equity","VT":"Equity","HELD":"Equity"});
    let strict: OptimizerRequest = serde_json::from_value(value.clone()).unwrap();
    let refused = prepare(&strict).unwrap_err().to_string();
    assert!(refused.contains("incomplete company coverage"), "{refused}");
    value["projection"]["max_ignored_fund_weight"] = json!("0.03");
    let request: OptimizerRequest = serde_json::from_value(value.clone()).unwrap();
    let model = prepare(&request).unwrap();
    let symbol = domain::symbol::Symbol::new;
    assert_eq!(
        model.exposures[&symbol("HELD")]["B"],
        rust_decimal::Decimal::ONE
    );
    assert_eq!(model.exposures[&symbol("VT")]["A"], "0.5".parse().unwrap());
    assert_eq!(
        model.before.companies["B"].actual_usd.amount(),
        rust_decimal::Decimal::from(400)
    );
    let logged = &model.before.actual_coverage.normalized_funds[&symbol("HELD")];
    assert_eq!(logged.ignored_usd.amount(), rust_decimal::Decimal::from(8));
    // The emitted-trade review carries the same rescale before and after.
    let result = review(&emitted(
        value,
        json!([
        {"symbol":"A","delta_usd":"-50"},{"symbol":"HELD","delta_usd":"50"}]),
        "0",
    ))
    .unwrap();
    assert!(result.within_band);
    assert_eq!(
        result.after.actual_coverage.normalized_funds[&symbol("HELD")]
            .ignored_usd
            .amount(),
        rust_decimal::Decimal::from(9)
    );
}

#[test]
fn an_accepted_unsourced_holding_is_unknown_stock_and_needs_the_explicit_budget() {
    let mut value = fixture();
    value["projection"]["holdings"] = json!([
        {"symbol":"A","asset_class":"Equity","value_usd":"450"},
        {"symbol":"B","asset_class":"Equity","value_usd":"400"},
        {"symbol":"NOSRC","asset_class":"Equity","value_usd":"50"},
        {"symbol":"USD","asset_class":"Cash","value_usd":"100"}]);
    value["instruments"] = json!({"A":"Equity","B":"Equity","VT":"Equity","NOSRC":"Equity"});
    // Unaccepted, it is a missing source and nothing can bound it.
    value["max_unidentified_weight"] = json!("0.1");
    let missing: OptimizerRequest = serde_json::from_value(value.clone()).unwrap();
    assert!(prepare(&missing).is_err());
    value["projection"]["unsourced_as_unidentified"] = json!(["NOSRC"]);
    let request: OptimizerRequest = serde_json::from_value(value.clone()).unwrap();
    let model = prepare(&request).unwrap();
    let coverage = &model.before.actual_coverage;
    assert_eq!(
        coverage.unidentified_published_stock_usd.amount(),
        rust_decimal::Decimal::from(50)
    );
    assert_eq!(
        coverage.missing_source_usd.amount(),
        rust_decimal::Decimal::ZERO
    );
    assert!(
        coverage
            .unsourced_symbols
            .contains(&domain::symbol::Symbol::new("NOSRC"))
    );
    let bounds = model.uncertainty.unwrap();
    assert_eq!(bounds.actual_usd, rust_decimal::Decimal::from(50));
    assert_eq!(
        bounds.instrument_weights[&domain::symbol::Symbol::new("NOSRC")],
        rust_decimal::Decimal::ONE
    );
    // Acceptance alone is not coverage: without a budget, or above it, it is refused.
    let mut strict = value.clone();
    strict
        .as_object_mut()
        .unwrap()
        .remove("max_unidentified_weight");
    assert!(prepare(&serde_json::from_value(strict).unwrap()).is_err());
    value["max_unidentified_weight"] = json!("0.04");
    assert!(prepare(&serde_json::from_value(value.clone()).unwrap()).is_err());
    // A symbol that does have a source cannot be waved through this way.
    value["projection"]["unsourced_as_unidentified"] = json!(["A"]);
    assert!(prepare(&serde_json::from_value(value).unwrap()).is_err());
}
