use super::*;
use serde_json::{Value, json};

/// The request for an invented household of one directly held stock sold down
/// to the band, with fractional-cent marks and minimum commissions.
pub(crate) fn request(cash: &str, reserve: &str, stock_mark: &str, bond_mark: &str) -> Value {
    let us = json!({"US": "1"});
    json!({
        "schema_version": 1, "as_of": "2026-11-15",
        "cash_usd": cash, "valued_cash_usd": cash, "settled_cash_usd": null,
        "min_cash_reserve": reserve,
        "lots": [
            {"symbol": "AAA", "lot_id": "invented-0", "quantity": "45",
             "basis_usd": "3000", "price_usd": "100.0049", "acquired": "2020-01-02",
             "holding_started": "2020-01-02", "exposure": us},
            {"symbol": "AAA", "lot_id": "invented-1", "quantity": "45",
             "basis_usd": "4000", "price_usd": "99.9951", "acquired": "2020-01-02",
             "holding_started": "2020-01-02", "exposure": us}],
        "offered": [{"lot": 0, "bond": false}, {"lot": 1, "bond": false}],
        "band": {"lower_trigger": "0.78", "lower_destination": "0.79",
                 "upper_destination": "0.81", "upper_trigger": "0.82"},
        "max_gain_per_excess": "0.25", "min_excess_share": "0.10",
        "trading_cost": "0.001", "min_order_usd": "0",
        "stock_buy": {"symbol": "WORLD", "mark": stock_mark,
                      "asset_class": "US", "exposure": us},
        "bond_buy": {"symbol": "BONDS", "mark": bond_mark,
                     "asset_class": "US", "exposure": us},
        "fees": {"commission_per_share": "0.0035", "min_commission": "0",
                 "spread_rate": "0.0003", "limit_buffer": "0.0025"},
        "recent_losses": {}, "replacement_groups": {},
        "blocked_buys": [], "non_tradable": [],
        "composition": {
            "projection": {
                "schema_version": 2, "composition_id": "a".repeat(64),
                "book": {"funds": {"WORLD": {"co:a": "0.5", "co:b": "0.5"}},
                         "direct": {"AAA": "co:a"},
                         "fund_coverage": {"WORLD": {
                             "published_equity_weight": "1", "unweighted_equity_rows": 0,
                             "zero_weight_equity_rows": 0, "reported_categories": {}}}},
                "target_fund": "WORLD",
                "allocation": {"equity": "0.8", "bond": "0.2", "reit": "0", "cash": "0"},
                "holdings": [
                    {"symbol": "AAA", "asset_class": "Equity", "value_usd": "9000"},
                    {"symbol": "BONDS", "asset_class": "Bond", "value_usd": "1000"},
                    {"symbol": "USD", "asset_class": "Cash", "value_usd": cash}]
            },
            "instruments": {"AAA": "Equity", "WORLD": "Equity", "BONDS": "Bond"},
            "max_company_drift_weight": "1"
        },
        "tax": null
    })
}

fn run(value: &Value) -> Result<Value, String> {
    crate::run(&serde_json::to_vec(&json!({"operation": "propose", "request": value})).unwrap())
}

fn proposed(value: Value) -> Result<Proposed, String> {
    propose(serde_json::from_value(value).unwrap())
}

#[test]
fn a_combined_request_returns_a_basket_and_the_receipt_that_books_it() {
    let result = proposed(request("100.45", "100", "41.1237", "31.5695")).unwrap();
    let (basket, receipt) = (&result.basket, &result.receipt);
    assert_ne!(receipt.status, "rejected", "{:?}", receipt.violations);
    assert!(!basket.sells.is_empty() && !basket.buys.is_empty());
    assert_eq!(receipt.sells.len(), basket.sells.len());
    for (sale, row) in basket.sells.iter().zip(&receipt.sells) {
        assert_eq!(sale.lot, row.source_index);
        assert_eq!(sale.shares, row.quantity);
        assert_eq!(sale.symbol, row.symbol);
    }
    assert_eq!(receipt.purchases.len(), basket.buys.len());
    for (bought, row) in basket.buys.iter().zip(&receipt.purchases) {
        assert_eq!(bought.symbol, row.symbol);
        assert_eq!(bought.shares, Decimal::from(row.quantity));
        assert_eq!(bought.commission_usd, row.commission_usd);
    }
    let booking = receipt.booking.as_ref().unwrap();
    assert_eq!(
        booking.commissions_usd + booking.spread_allowance_usd,
        basket.measures.estimated_fees_usd
    );
    assert!(receipt.composition.is_some());
}

#[test]
fn an_offered_lot_outside_the_lots_or_offered_twice_is_refused() {
    let mut outside = request("100", "100", "41.1237", "31.5695");
    outside["offered"][1]["lot"] = json!(2);
    let error = proposed(outside).err().unwrap();
    assert!(error.contains("not one of the lots"), "{error}");
    let mut repeated = request("100", "100", "41.1237", "31.5695");
    repeated["offered"][1]["lot"] = json!(0);
    let error = proposed(repeated).err().unwrap();
    assert!(error.contains("offered twice"), "{error}");
}

#[test]
fn a_recent_loss_on_a_purchase_fund_still_rejects_the_receipt() {
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    value["recent_losses"] = json!({"WORLD": ["2026-11-01"]});
    let result = proposed(value).unwrap();
    assert!(!result.basket.buys.is_empty());
    assert_eq!(result.receipt.status, "rejected");
    assert!(
        result
            .receipt
            .violations
            .iter()
            .any(|v| v.kind == "wash_sale")
    );
}

#[test]
fn the_wire_operation_replies_with_the_basket_and_the_receipt_alone() {
    let reply = run(&request("100.45", "100", "41.1237", "31.5695")).unwrap();
    let mut keys: Vec<_> = reply.as_object().unwrap().keys().cloned().collect();
    keys.sort();
    assert_eq!(keys, ["basket", "receipt"]);
    assert!(
        reply["basket"]["buys"]
            .as_array()
            .is_some_and(|b| !b.is_empty())
    );
    assert!(reply["receipt"]["status"].is_string());
    let refused =
        crate::run(&serde_json::to_vec(&json!({"operation": "finalize", "request": {}})).unwrap());
    assert!(refused.is_err());
}
