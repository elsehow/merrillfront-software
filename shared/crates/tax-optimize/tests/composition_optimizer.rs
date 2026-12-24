//! The company review on an invented mandate, not investment validation.
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use serde_json::{Value, json};
use tax_optimize::composition_optimizer::{CompanyReview, review};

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

/// `mandate` with the value at each path, from the projection's book on, replaced.
fn with(mut mandate: Value, facts: &[(&str, Value)]) -> Value {
    for (path, value) in facts {
        let (parent, key) = path.rsplit_once('/').unwrap();
        mandate.pointer_mut(parent).unwrap()[key] = value.clone();
    }
    mandate
}

fn reviewed(mandate: &Value, trades: &[(&str, i64)], cost: &str) -> Result<CompanyReview, String> {
    let mandate = serde_json::from_value(mandate.clone()).unwrap();
    let trade = |(symbol, delta): &(&str, i64)| (Symbol::new(*symbol), Decimal::from(*delta));
    let trades: Vec<_> = trades.iter().map(trade).collect();
    review(&mandate, &trades, cost.parse().unwrap()).map_err(|e| e.to_string())
}

/// Whether `mandate` is refused before any trade for what is not known of a company.
fn uncovered(mandate: &Value) -> bool {
    reviewed(mandate, &[], "0").is_err_and(|e| e.contains("incomplete company coverage"))
}

#[test]
fn the_review_conserves_cash_and_freezes_the_target() {
    let result = reviewed(&fixture(), &[("A", -250), ("B", 240)], "0.70").unwrap();
    assert!(result.within_band);
    assert!(!result.recommendation_eligible);
    assert_eq!(result.after.portfolio_usd.amount().to_string(), "1099.30");
    assert_eq!(result.after.cash.actual_usd.amount().to_string(), "109.30");
    assert_eq!(result.fixed_target_drift_usd["A"].to_string(), "55.00");
    assert_eq!(result.fixed_target_drift_usd["B"].to_string(), "-55.00");
}

#[test]
fn rounding_out_of_band_is_detected() {
    let result = reviewed(&fixture(), &[("A", -250), ("B", 230)], "1").unwrap();
    assert!(!result.within_band);
    assert_eq!(result.violations, vec!["B"]);
}

const FUNDS: &str = "/projection/book/funds";
const FACTS: &str = "/projection/book/fund_coverage";
const ESTIMATED: &str = "/projection/book/estimated_identity_symbols";
const UNKNOWN: &str = "/instruments/UNKNOWN";
const BUDGET: &str = "/max_unidentified_weight";

#[test]
fn missing_candidate_estimated_identity_and_source_gaps_block() {
    for (path, value) in [
        (UNKNOWN, json!("Equity")),
        (ESTIMATED, json!(["A"])),
        (&format!("{FACTS}/VT/unweighted_equity_rows"), json!(1)),
        (&format!("{FUNDS}/VT/B"), json!("0.4")),
    ] {
        assert!(uncovered(&with(fixture(), &[(path, value)])), "{path}");
    }
    let mislabelled = with(fixture(), &[("/instruments/A", json!("Bond"))]);
    assert!(reviewed(&mislabelled, &[], "0").is_err());
}

#[test]
fn oversale_repurchase_unknown_trade_and_negative_cash_are_rejected() {
    for (trades, why) in [
        (vec![("A", -801), ("A", 801)], "exceed marked holdings"),
        (vec![("B", 101)], "exhaust cash"),
        (vec![("UNKNOWN", 1)], "unknown buy instrument"),
        (vec![("UNKNOWN", -1)], "unknown sale instrument"),
    ] {
        let error = reviewed(&fixture(), &trades, "0").err().unwrap();
        assert!(error.contains(why), "{error}");
    }
}

/// The household holds a fund, A, of which a twentieth is unidentified stock.
fn uncertain() -> Value {
    let known = json!({"published_equity_weight":"1", "unweighted_equity_rows":0,
        "zero_weight_equity_rows":0, "reported_categories":{}});
    with(
        fixture(),
        &[
            ("/projection/book/direct", json!({"B":"B"})),
            (&format!("{FUNDS}/A"), json!({"A":"0.95"})),
            (&format!("{FACTS}/A"), known),
            (BUDGET, json!("0.04")),
        ],
    )
}

#[test]
fn quantified_unknown_stock_is_bounded_without_normalizing_it_away() {
    // Same trades as the strict case: A known 522.5 + unknown 27.5 <= 550.
    let result = reviewed(&uncertain(), &[("A", -250), ("B", 240)], "0.70").unwrap();
    assert!(result.within_band);
    assert!(!result.after.complete_coverage);
    let bounds = result.uncertainty.unwrap();
    assert_eq!(bounds.actual_before_usd, Decimal::from(40));
    assert_eq!(bounds.actual_after_usd.to_string(), "27.50");
    assert!(bounds.strict_improvement_certified);
    assert_eq!(bounds.after_max_drift_bounds_usd[1], Decimal::from(55));
}

#[test]
fn known_drift_inside_band_can_still_fail_worst_case_and_budget() {
    // Known A = 532, inside 495 +/- 55; unknown A = 28 can put it at 560.
    let result = reviewed(&uncertain(), &[("A", -240), ("B", 240)], "0.70").unwrap();
    assert!(!result.within_band);
    assert!(result.violations.contains(&"A".into()));
    let too_small = with(uncertain(), &[(BUDGET, json!("0.01"))]);
    let error = reviewed(&too_small, &[], "0").err().unwrap();
    assert!(error.contains("exceeds explicit budget"), "{error}");
}

#[test]
fn uncertainty_policy_cannot_hide_unweighted_derivatives_estimates_or_missing_sources() {
    let future = json!({"reported_weight":"0", "rows":1, "unweighted_rows":0});
    for (path, value) in [
        (UNKNOWN, json!("Equity")),
        (ESTIMATED, json!(["A"])),
        (&format!("{FACTS}/A/unweighted_equity_rows"), json!(1)),
        (&format!("{FACTS}/A/reported_categories/future"), future),
    ] {
        assert!(uncovered(&with(uncertain(), &[(path, value)])), "{path}");
    }
}

#[test]
fn unknown_target_does_not_cancel_unknown_actual_or_certify_false_improvement() {
    let value = with(uncertain(), &[(&format!("{FUNDS}/VT/A"), json!("0.46"))]);
    let bounds = reviewed(&value, &[], "0").unwrap().uncertainty.unwrap();
    assert_eq!(bounds.target_usd, Decimal::new(396, 1));
    assert_eq!(bounds.actual_before_usd, Decimal::from(40));
    assert!(!bounds.strict_improvement_certified);
    assert_eq!(
        bounds.before_max_drift_bounds_usd,
        bounds.after_max_drift_bounds_usd
    );
}

#[test]
fn explicit_nonstock_limit_admits_a_held_fund_and_normalizes_it() {
    // The benchmark and a held fund both report 2% outside their stocks.
    let coverage = json!({"published_equity_weight":"0.98", "unweighted_equity_rows":0,
        "zero_weight_equity_rows":0, "reported_categories":{
            "short_term_reserves":{"reported_weight":"0.02","rows":1,"unweighted_rows":0}}});
    let strict = with(
        fixture(),
        &[
            (
                FUNDS,
                json!({"VT":{"A":"0.49","B":"0.49"}, "HELD":{"B":"0.98"}}),
            ),
            (FACTS, json!({"VT":coverage, "HELD":coverage})),
            (
                "/projection/holdings",
                json!([
                {"symbol":"A","asset_class":"Equity","value_usd":"500"},
                {"symbol":"HELD","asset_class":"Equity","value_usd":"400"},
                {"symbol":"USD","asset_class":"Cash","value_usd":"100"}]),
            ),
            ("/instruments/HELD", json!("Equity")),
        ],
    );
    assert!(uncovered(&strict));
    let limit = [("/projection/max_ignored_fund_weight", json!("0.03"))];
    let limited = with(strict, &limit);
    // The review carries the same rescale before the trades and after them.
    let result = reviewed(&limited, &[("A", -50), ("HELD", 50)], "0").unwrap();
    assert!(result.within_band);
    let ignored = |of: &tax_optimize::composition::Projection| {
        of.actual_coverage.normalized_funds[&Symbol::new("HELD")]
            .ignored_usd
            .amount()
    };
    assert_eq!(ignored(&result.after), Decimal::from(9));
    let still = reviewed(&limited, &[], "0").unwrap().after;
    assert_eq!(ignored(&still), Decimal::from(8));
    assert_eq!(still.companies["B"].actual_usd.amount(), Decimal::from(400));
}

#[test]
fn an_accepted_unsourced_holding_is_unknown_stock_and_needs_the_explicit_budget() {
    const ACCEPTED: &str = "/projection/unsourced_as_unidentified";
    let missing = with(
        fixture(),
        &[
            (
                "/projection/holdings",
                json!([
                {"symbol":"A","asset_class":"Equity","value_usd":"450"},
                {"symbol":"B","asset_class":"Equity","value_usd":"400"},
                {"symbol":"NOSRC","asset_class":"Equity","value_usd":"50"},
                {"symbol":"USD","asset_class":"Cash","value_usd":"100"}]),
            ),
            ("/instruments/NOSRC", json!("Equity")),
            (BUDGET, json!("0.1")),
        ],
    );
    // Unaccepted, it is a missing source and nothing can bound it.
    assert!(uncovered(&missing));
    let accepted = with(missing, &[(ACCEPTED, json!(["NOSRC"]))]);
    let result = reviewed(&accepted, &[], "0").unwrap();
    let coverage = &result.after.actual_coverage;
    assert_eq!(coverage.missing_source_usd.amount(), Decimal::ZERO);
    assert!(coverage.unsourced_symbols.contains(&Symbol::new("NOSRC")));
    let bounds = result.uncertainty.unwrap();
    assert_eq!(bounds.actual_before_usd, Decimal::from(50));
    // Acceptance alone is not coverage: without a budget, or above it, it is refused.
    assert!(uncovered(&with(accepted.clone(), &[(BUDGET, json!(null))])));
    let above = with(accepted.clone(), &[(BUDGET, json!("0.04"))]);
    assert!(reviewed(&above, &[], "0").is_err());
    // A symbol that does have a source cannot be waved through this way.
    let sourced = with(accepted, &[(ACCEPTED, json!(["A"]))]);
    assert!(reviewed(&sourced, &[], "0").is_err());
}
