use super::*;
use serde_json::{Value, json};

/// The request for an invented household of one directly held stock sold down
/// to the band, with fractional-cent marks and minimum commissions.
pub(crate) fn request(cash: &str, reserve: &str, stock_mark: &str, bond_mark: &str) -> Value {
    let us = json!({"US": "1"});
    json!({
        "schema_version": 1, "as_of": "2026-11-15",
        "cash_usd": cash, "valued_cash_usd": cash, "settled_cash_usd": null,
        "lots": [
            {"symbol": "AAA", "lot_id": "invented-0", "quantity": "45",
             "basis_usd": "3000", "price_usd": "100.0049", "acquired": "2020-01-02",
             "holding_started": "2020-01-02", "exposure": us},
            {"symbol": "AAA", "lot_id": "invented-1", "quantity": "45",
             "basis_usd": "4000", "price_usd": "99.9951", "acquired": "2020-01-02",
             "holding_started": "2020-01-02", "exposure": us}],
        "offered": [{"lot": 0, "bond": false}, {"lot": 1, "bond": false}],
        "rebalancing_rule": {
            "schema_version": 1, "target": "0.8",
            "band": {"lower_trigger": "0.78", "lower_destination": "0.79",
                     "upper_destination": "0.81", "upper_trigger": "0.82"},
            "review_months": [6, 12],
            "min_cash_reserve": reserve,
            "stock_fund": "WORLD", "bond_fund": "BONDS",
            "fees": {"commission_per_share": "0.0035", "min_commission": "0",
                     "spread_rate": "0.0003", "limit_buffer": "0.0025"},
            "max_gain_per_excess": "0.25", "min_excess_share": "0.10",
            "trading_cost": "0.001", "min_order_usd": "0",
            "invest_cash": false,
            "sheltered": {"buy_stock_order": [], "sell_stock_order": []},
            "replacements": {}
        },
        "stock_buy": {"mark": stock_mark, "asset_class": "US", "exposure": us},
        "bond_buy": {"mark": bond_mark, "asset_class": "US", "exposure": us},
        "recent_losses": {},
        "non_tradable": [],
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
fn a_loss_realized_on_a_purchase_fund_in_the_last_thirty_days_stops_the_proposal() {
    let message = |fund: &str| {
        format!("{fund} cannot be bought now: a loss on it was realized in the last 30 days")
    };
    for (symbol, day, refused) in [
        ("WORLD", "2026-11-01", true),
        ("WORLD", "2026-10-16", true),
        ("WORLD", "2026-10-15", false),
        ("BONDS", "2026-11-15", true),
        ("BONDS", "2026-11-16", false),
        ("OTHER", "2026-11-01", false),
    ] {
        let mut value = request("100.45", "100", "41.1237", "31.5695");
        value["recent_losses"] = json!({symbol: [day]});
        let result = proposed(value);
        if refused {
            assert_eq!(result.err(), Some(message(symbol)), "{symbol} {day}");
        } else {
            assert!(result.is_ok(), "{symbol} {day}");
        }
    }
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    value["non_tradable"] = json!(["BONDS"]);
    assert_eq!(proposed(value).err(), Some(message("BONDS")));
}

/// The lots the rule is offered by a request.
fn rule_lots(value: Value) -> Vec<usize> {
    let request: Request = serde_json::from_value(value).unwrap();
    rule_request(&request)
        .unwrap()
        .lots
        .iter()
        .map(|lot| lot.lot)
        .collect()
}

/// The request with lot 0 at a loss in US dollars, lot 1 at a gain, and a third
/// lot, of `BBB`, acquired on `acquired`, that is not offered.
fn replacement_request(acquired: &str) -> Value {
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    value["lots"][0]["basis_usd"] = json!("5000");
    value["lots"][1]["basis_usd"] = json!("4000");
    value["lots"].as_array_mut().unwrap().push(json!({
        "symbol": "BBB", "lot_id": "invented-2", "quantity": "1", "basis_usd": "1",
        "price_usd": "1", "acquired": acquired, "holding_started": acquired,
        "exposure": {"US": "1"}}));
    value["rebalancing_rule"]["replacements"] = json!({"AAA": ["BBB"]});
    value
}

#[test]
fn a_loss_lot_whose_equivalent_was_acquired_near_the_order_is_held_back() {
    // The order is on 2026-11-15; a lot is near it from 31 days before to 31 days after.
    for (acquired, held) in [
        ("2026-11-10", true),
        ("2026-11-15", true),
        ("2026-10-15", true),
        ("2026-10-14", false),
        ("2026-12-16", true),
        ("2026-12-17", false),
    ] {
        let offered = rule_lots(replacement_request(acquired));
        assert_eq!(
            offered,
            if held { vec![1] } else { vec![0, 1] },
            "{acquired}"
        );
    }
    // Only a listed equivalent, or the symbol itself, counts.
    let mut unlisted = replacement_request("2026-11-10");
    unlisted["rebalancing_rule"]["replacements"] = json!({});
    assert_eq!(rule_lots(unlisted), vec![0, 1]);
    let mut own = replacement_request("2026-10-14");
    own["lots"][1]["acquired"] = json!("2026-11-10");
    assert_eq!(rule_lots(own), vec![1]);
    // A gain is never held back.
    let mut gains = replacement_request("2026-11-10");
    gains["lots"][0]["basis_usd"] = json!("3000");
    assert_eq!(rule_lots(gains), vec![0, 1]);
}

#[test]
fn a_loss_lot_of_a_fund_the_rule_buys_or_its_equivalent_is_held_back() {
    let mut value = replacement_request("2026-01-01");
    value["lots"][0]["symbol"] = json!("WORLD");
    assert_eq!(rule_lots(value), vec![1]);
    let mut listed = replacement_request("2026-01-01");
    listed["rebalancing_rule"]["replacements"] = json!({"AAA": ["BONDS"]});
    assert_eq!(rule_lots(listed), vec![1]);
    // The pair is read from the lot's listing, not from the fund's.
    let mut other_way = replacement_request("2026-01-01");
    other_way["rebalancing_rule"]["replacements"] = json!({"BONDS": ["AAA"]});
    assert_eq!(rule_lots(other_way), vec![0, 1]);
}

#[test]
fn a_loss_at_the_low_canadian_estimate_alone_holds_a_lot_back() {
    let mut value = replacement_request("2026-11-10");
    value["lots"][0]["basis_usd"] = json!("3000");
    let tax = |cost: &str| {
        json!({"owner_index": 0, "owner_evidenced": false, "low": null, "high": null,
               "reference": {"year": 2026, "usd_per_cad": "0.8", "joint": false,
                             "people": [{"born": "1980-01-01", "us": [], "canada": [],
                                         "canada_losses": "0"}],
                             "us_losses": ["0", "0"]},
               "native_basis": {"0": {"pool": "AAA", "costs_cad": ["1", cost, "1"]},
                                "1": {"pool": "AAA", "costs_cad": ["1", "1", "1"]},
                                "2": {"pool": "BBB", "costs_cad": ["1", "1", "1"]}},
               "buy_pools": {}, "provenance": "invented"})
    };
    // Lot 0 is worth 4,500.2205 USD, 5,625.275625 CAD.
    value["tax"] = tax("5625.28");
    assert_eq!(rule_lots(value.clone()), vec![1]);
    value["tax"] = tax("5625.27");
    assert_eq!(rule_lots(value), vec![0, 1]);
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
