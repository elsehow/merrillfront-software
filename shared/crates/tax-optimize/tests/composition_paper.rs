//! Independently invented balances, explicit toy zero-friction policy.
use domain::currency::{Currency, USD};
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use serde_json::json;
use tax_optimize::composition_paper::{PaperRequest, PaperStatus, search};

fn request() -> PaperRequest {
    serde_json::from_value(json!({
        "schema_version":1,
        "projection":{
            "schema_version":2,"composition_id":"c".repeat(64),"target_fund":"VT",
            "target_basis":"published_stock_only_v1",
            "book":{"funds":{"VT":{"A":"0.5","B":"0.5"}},"direct":{"A":"A","B":"B"},
                "fund_coverage":{"VT":{"published_equity_weight":"1", "unweighted_equity_rows":0,
                    "zero_weight_equity_rows":0,"reported_categories":{}}}},
            "allocation":{"equity":"1","bond":"0","reit":"0","cash":"0"},
            "holdings":[{"symbol":"A","asset_class":"Equity","value_usd":"800"},
                        {"symbol":"B","asset_class":"Equity","value_usd":"200"}]
        },
        "policy":{"candidate_symbols":["A","B"],"step_usd":"100","max_transfer_usd":"500",
            "max_one_way_turnover":"0.5","min_squared_drift_improvement":"0",
            "evaluation_limit":100,"invented_zero_tax_zero_costs":true}
    }))
    .unwrap()
}
fn usd(n: i64) -> Currency<USD> {
    Currency::new(Decimal::from(n))
}

#[test]
fn bounded_search_selects_known_answer_and_reprojects() {
    let result = search(&request()).unwrap();
    assert_eq!(result.status, PaperStatus::Proposed);
    let transfer = result.transfer.unwrap();
    assert_eq!(transfer.from_symbol, Symbol::new("A"));
    assert_eq!(transfer.to_symbol, Symbol::new("B"));
    assert_eq!(transfer.value_usd, usd(300));
    assert_eq!(result.objective_before, Decimal::new(18, 2));
    assert_eq!(result.objective_after, Some(Decimal::ZERO));
    assert_eq!(result.candidates_evaluated, 7);
    let after = result.after.unwrap();
    assert!(after.companies.values().all(|c| c.drift_usd == usd(0)));
    assert_eq!(after.portfolio_usd, result.before.portfolio_usd);
    assert_eq!(after.equity.actual_usd, result.before.equity.actual_usd);
    assert!(!result.recommendation_eligible);
}

#[test]
fn balanced_portfolio_and_improvement_threshold_choose_no_change() {
    let mut r = request();
    r.projection.holdings[0].value_usd = usd(500);
    r.projection.holdings[1].value_usd = usd(500);
    assert_eq!(search(&r).unwrap().status, PaperStatus::NoChange);
    let mut r = request();
    r.policy.min_squared_drift_improvement = Decimal::new(18, 2);
    let result = search(&r).unwrap();
    assert_eq!(result.status, PaperStatus::NoChange);
    assert!(result.transfer.is_none() && result.after.is_none());
}

#[test]
fn unsupported_tax_assumptions_and_incomplete_coverage_block_search() {
    let mut r = request();
    r.policy.invented_zero_tax_zero_costs = false;
    assert_eq!(search(&r).unwrap().status, PaperStatus::Blocked);
    let mut r = request();
    r.projection
        .book
        .funds
        .get_mut(&Symbol::new("VT"))
        .unwrap()
        .remove("B");
    let result = search(&r).unwrap();
    assert_eq!(result.status, PaperStatus::Blocked);
    assert_eq!(result.candidates_evaluated, 0);
    let mut r = request();
    r.projection
        .book
        .fund_coverage
        .get_mut(&Symbol::new("VT"))
        .unwrap()
        .unweighted_equity_rows = 1;
    assert_eq!(search(&r).unwrap().status, PaperStatus::Blocked);
}

#[test]
fn estimated_identities_and_unknown_candidates_are_not_optimized_away() {
    let mut r = request();
    r.projection
        .book
        .estimated_identity_symbols
        .insert(Symbol::new("A"));
    assert_eq!(search(&r).unwrap().status, PaperStatus::Blocked);
    let mut r = request();
    r.policy.candidate_symbols.insert(Symbol::new("UNKNOWN"));
    assert_eq!(search(&r).unwrap().status, PaperStatus::Blocked);
    let mut r = request();
    r.policy.candidate_symbols.insert(Symbol::new("VT"));
    r.projection
        .book
        .fund_coverage
        .get_mut(&Symbol::new("VT"))
        .unwrap()
        .reported_categories
        .insert(
            "derivatives".into(),
            serde_json::from_value(json!({"reported_weight":"0", "rows":1,"unweighted_rows":1}))
                .unwrap(),
        );
    assert_eq!(search(&r).unwrap().status, PaperStatus::Blocked);
}

#[test]
fn turnover_limit_and_grid_are_enforced() {
    let mut r = request();
    r.policy.max_one_way_turnover = Decimal::new(1, 1).try_into().unwrap();
    let result = search(&r).unwrap();
    assert_eq!(result.transfer.unwrap().value_usd, usd(100));
    assert_eq!(result.objective_after, Some(Decimal::new(8, 2)));
    let mut r = request();
    r.policy.step_usd = usd(600);
    assert_eq!(search(&r).unwrap().status, PaperStatus::NoChange);
}

#[test]
fn oversized_or_invalid_searches_are_blocked_not_truncated() {
    let mut r = request();
    r.policy.evaluation_limit = 1;
    let result = search(&r).unwrap();
    assert_eq!(result.status, PaperStatus::Blocked);
    assert_eq!(result.candidates_evaluated, 0);
    let mut r = request();
    r.policy.step_usd = Currency::new(Decimal::new(1, 28));
    assert_eq!(search(&r).unwrap().status, PaperStatus::Blocked);
    let mut r = request();
    r.policy.step_usd = usd(0);
    assert_eq!(search(&r).unwrap().status, PaperStatus::Blocked);
    let mut r = request();
    r.policy.step_usd = Currency::new(Decimal::new(25, 1));
    r.policy.evaluation_limit = 10_000;
    let mut empty = r.projection.holdings[0].clone();
    empty.value_usd = usd(0);
    r.projection.holdings.extend(vec![empty; 3000]);
    let result = search(&r).unwrap();
    assert_eq!(result.status, PaperStatus::Blocked);
    assert!(result.reasons.iter().any(|r| r.contains("work budget")));
    assert_eq!(result.candidates_evaluated, 0);
}

#[test]
fn repeated_fund_balances_count_each_constituent_expansion_toward_work_limit() {
    let mut r = request();
    let fund = Symbol::new("VT");
    r.projection.book.funds.insert(
        fund.clone(),
        (0..100)
            .map(|i| {
                (
                    format!("INVENTED_{i}"),
                    Decimal::new(1, 2).try_into().unwrap(),
                )
            })
            .collect(),
    );
    // Forty independently invented account balances in the same fund. Each
    // candidate expands all forty balances, not just one copy of the fund.
    let mut holding = r.projection.holdings[0].clone();
    holding.symbol = fund;
    holding.value_usd = usd(25);
    r.projection.holdings = vec![holding; 40];
    r.policy.step_usd = usd(1);
    r.policy.evaluation_limit = 1000;
    let result = search(&r).unwrap();
    assert_eq!(result.status, PaperStatus::Blocked);
    assert!(result.reasons.iter().any(|r| r.contains("work budget")));
    assert_eq!(result.candidates_evaluated, 0);
    assert!(result.transfer.is_none() && result.after.is_none());

    // The same input remains usable with an explicitly narrowed grid.
    r.policy.max_transfer_usd = usd(1);
    let result = search(&r).unwrap();
    assert_eq!(result.status, PaperStatus::NoChange);
    assert_eq!(result.candidates_evaluated, 2);
}

#[test]
fn duplicate_account_balances_are_aggregated_without_overselling() {
    let mut r = request();
    r.projection.holdings[0].value_usd = usd(100);
    r.projection.holdings.push(
        serde_json::from_value(json!({"symbol":"A","asset_class":"Equity","value_usd":"700"}))
            .unwrap(),
    );
    let result = search(&r).unwrap();
    assert_eq!(result.transfer.unwrap().value_usd, usd(300));
    assert!(
        result
            .after_holdings
            .unwrap()
            .iter()
            .all(|h| h.value_usd >= usd(0))
    );
}

#[test]
fn results_are_deterministic_and_preserve_non_equity_sleeves() {
    let mut r = request();
    r.projection.allocation.equity = Decimal::new(5, 1).try_into().unwrap();
    r.projection.allocation.bond = Decimal::new(25, 2).try_into().unwrap();
    r.projection.allocation.cash = Decimal::new(25, 2).try_into().unwrap();
    for class in ["Bond", "Cash"] {
        r.projection.holdings.push(
            serde_json::from_value(json!({"symbol":class,"asset_class":class,"value_usd":"500"}))
                .unwrap(),
        );
    }
    let a = search(&r).unwrap();
    let b = search(&r).unwrap();
    assert_eq!(
        serde_json::to_value(&a).unwrap(),
        serde_json::to_value(&b).unwrap()
    );
    let after = a.after.unwrap();
    assert_eq!(after.bonds.actual_usd, a.before.bonds.actual_usd);
    assert_eq!(after.cash.actual_usd, a.before.cash.actual_usd);
}
