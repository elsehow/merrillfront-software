use super::*;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

fn example() -> Value {
    json!({
        "schema_version": 1, "as_of": "2026-11-15",
        "cash_usd": "50", "valued_cash_usd": "500", "settled_cash_usd": "45",
        "min_cash_reserve": "20",
        "lots": [{"symbol": "OLD", "lot_id": "invented-lot-1", "quantity": "2",
                  "basis_usd": "300", "price_usd": "100", "acquired": "2022-05-01",
                  "holding_started": "2022-05-01", "exposure": {"US": "1"}}],
        "sells": [{"symbol": "OLD", "lot": 0, "lot_id": "invented-lot-1", "quantity": "1",
                   "value": "100", "pnl": "-50", "action": "rebal_sell", "exposure": {"US": "1"}}],
        "buys": [{"symbol": "ALT", "asset_class": "US", "quantity": 1, "value": "90", "exposure": {"US": "1"}}],
        "orders": [{"symbol": "ALT", "asset_class": "US", "shares": 1, "mark": "90", "limit": "90.90",
                    "limit_value": "90.90", "exposure": {"US": "1"}}],
        "fees": {"commission_per_share": "0.01", "min_commission": "1", "spread_rate": "0.01", "limit_buffer": "0.01"},
        "reported": {"gross_gains": "0", "gross_losses": "50"},
        "recent_losses": {},
        "replacement_groups": {},
        "blocked_buys": [],
        "non_tradable": [],
        "composition": null,
        "tax": {"owner_index": 0, "owner_evidenced": true, "low": null, "high": null,
                "reference": {"year": 2026, "usd_per_cad": "0.8", "joint": false,
                              "people": [{"born": "1980-01-01", "us": [], "canada": [], "canada_losses": "42"}],
                              "us_losses": ["1000", "2600"]},
                "native_basis": {"0": {"pool": "OLD", "costs_cad": ["300", "300", "300"]}},
                "buy_pools": {}, "provenance": "invented annual trial"}
    })
}

fn check(value: Value) -> Receipt {
    finalize(serde_json::from_value(value).unwrap()).unwrap()
}

fn violation(r: &Receipt, kind: &str) -> bool {
    r.violations.iter().any(|v| v.kind == kind)
}

#[test]
fn cash_proof_is_about_the_verifier_code() {
    // The translation manifest is checked by portfolio. Pin the caller too.
    let hashes = include_str!("../../../../spec/Merrillfront/Core/Extracted/Books.sha256.toml");
    let source = include_bytes!("../../../../spec/rust/src/broker_cash.rs");
    assert!(hashes.contains(&format!(
        "\"src/broker_cash.rs\" = \"{:x}\"",
        Sha256::digest(source)
    )));
    let ledger = include_str!("ledger.rs");
    let rows = include_str!("../cash_rows.rs");
    assert!(rows.contains("cash::assemble_sales(&by_position)"));
    assert!(ledger.contains("cash_rows::sale_rows("));
    assert!(ledger.contains("cash::price(&quote, &charges, o.shares)"));
    assert!(ledger.contains("cash::execute(&mut books, owner, &plan.calls)"));
    assert!(!ledger.contains("books.sell("));
}

#[test]
fn both_cash_views_count_booked_cents_when_a_sale_fee_exceeds_proceeds() {
    let mut v = example();
    v["cash_usd"] = json!("300");
    v["fees"]["min_commission"] = json!("101");
    v["buys"][0]["value"] = json!("90.005");
    v["orders"][0]["mark"] = json!("90.005");
    v["orders"][0]["limit"] = json!("90.91");
    v["orders"][0]["limit_value"] = json!("90.91");

    let result = check(v);
    assert!(result.violations.is_empty(), "{:?}", result.violations);
    assert_eq!(result.allocation["US"], Decimal::new(190_005, 3));
    assert_eq!(result.allocation["Cash"], Decimal::new(30_609_495, 5));
    assert!(result.tax.is_some());
    let booking = result.booking.unwrap();
    assert_eq!(booking.gross_proceeds_usd, Decimal::from(100));
    assert_eq!(booking.commissions_usd, Decimal::from(202));
    assert_eq!(booking.bought_at_marks_usd, Decimal::from(90));
    assert_eq!(booking.bought_at_limits_usd, Decimal::new(9091, 2));
    assert_eq!(booking.closing_usd_at_marks, Decimal::new(10610, 2));
    assert_eq!(booking.closing_usd_at_limits, Decimal::new(10519, 2));
    assert_eq!(booking.transaction_cost, Decimal::new(20_390_005, 5));
}

#[test]
fn rounded_sale_releases_basis_and_prices_annual_tax_and_carries() {
    let v = example();
    let result = check(v);
    assert_eq!(result.status, "limited");
    assert!(result.violations.is_empty(), "{:?}", result.violations);
    assert_eq!(result.allocation["US"], Decimal::from(190));
    assert_eq!(result.allocation["Cash"], Decimal::new(50_610, 2));
    assert_eq!(result.opening_allocation["US"], Decimal::from(200));
    assert_eq!(result.opening_allocation["Cash"], Decimal::from(500));
    let booking = result.booking.unwrap();
    assert_eq!(booking.transaction_cost, Decimal::new(390, 2));
    assert_eq!(booking.closing_usd_at_limits, Decimal::new(5520, 2));
    assert_eq!(booking.closing_usd_at_marks, Decimal::new(5610, 2));
    assert_eq!(booking.reported_settled_usd, Some(Decimal::from(45)));
    let sale = &result.sells[0];
    assert_eq!(sale.owner_index, Some(0));
    assert_eq!(sale.released_basis_usd, Decimal::from(150));
    assert_eq!(sale.remaining_basis_usd, Decimal::from(150));
    assert!(sale.long_term);
    assert_eq!(sale.tax_gain_usd, Decimal::from(-51));
    assert_eq!(sale.released_basis_cad, Some([Decimal::from(150); 3]));
    assert_eq!(result.purchases[0].basis_usd, Decimal::from(91));
    assert_eq!(result.purchases[0].basis_cad, Some(Decimal::new(11375, 2)));
    let pools = booking.closing_cad_pools.unwrap();
    assert_eq!(pools["OLD"].shares, Decimal::ONE);
    assert_eq!(pools["OLD"].basis_cad, [Decimal::from(150); 3]);
    assert_eq!(pools["ALT"].shares, Decimal::ONE);
    let tax = result.tax.unwrap();
    assert_eq!(tax.reference.sale_gain_cad, Decimal::new(-2625, 2));
    assert_eq!(tax.usd_per_cad, Decimal::new(8, 1));
    assert_eq!(tax.sale_gain_lt_usd, Decimal::from(-51));
    assert_eq!(tax.reference.sourcing.foreign_loss_usd, Decimal::from(3651));
    assert_eq!(tax.reference.sourcing.estimated_payments, 0);
    assert_ne!(
        tax.reference.before.us_losses,
        tax.reference.after.us_losses
    );
    assert!(tax.reference.after.canada[0].losses > tax.reference.before.canada[0].losses);
}

#[test]
fn rejects_stale_identity_exposure_and_duplicate_cash_claim() {
    let mut v = example();
    v["sells"][0]["lot_id"] = json!("another-lot");
    v["sells"][0]["exposure"] = json!({"Bonds": "1"});
    v["sells"]
        .as_array_mut()
        .unwrap()
        .push(example()["sells"][0].clone());
    assert!(violation(&check(v.clone()), "lot_identity"));
    assert!(violation(&check(v), "lot_quantity"));
}

#[test]
fn buys_need_a_matching_eligible_and_funded_order() {
    let mut v = example();
    v["non_tradable"] = json!(["ALT"]);
    assert!(violation(&check(v.clone()), "buy_eligibility"));
    v["non_tradable"] = json!([]);
    v["buys"][0]["quantity"] = json!(2);
    assert!(violation(&check(v), "order_match"));
    let mut v = example();
    v["min_cash_reserve"] = json!("56");
    v["cash_usd"] = json!("56");
    v["orders"][0]["mark"] = json!("96");
    v["orders"][0]["limit"] = json!("96.96");
    v["orders"][0]["limit_value"] = json!("96.96");
    v["buys"][0]["value"] = json!("96");
    assert!(violation(&check(v), "budget"));
}

#[test]
fn checks_recent_and_contemporaneous_replacement_risk() {
    let mut v = example();
    v["recent_losses"] = json!({"ALT": ["2026-10-16"]});
    assert!(violation(&check(v), "wash_sale"));
    let mut v = example();
    v["lots"][0]["acquired"] = json!("2026-10-15");
    assert!(violation(&check(v), "wash_sale"));
    let mut v = example();
    v["buys"][0]["symbol"] = json!("OLD");
    v["orders"][0]["symbol"] = json!("OLD");
    assert!(violation(&check(v), "wash_sale"));
}

#[test]
fn fractional_orders_and_consolidations_require_the_entire_position() {
    let mut v = example();
    v["sells"][0]["quantity"] = json!("0.5");
    assert!(violation(&check(v), "required_exit"));
    let mut v = example();
    v["sells"][0]["action"] = json!("consolidate");
    let r = check(v);
    assert!(violation(&r, "required_exit"));
    assert!(violation(&r, "lot_quantity"));
}

#[test]
fn incomplete_native_basis_does_not_create_fabricated_returns() {
    let mut v = example();
    v["tax"]["native_basis"] = json!({});
    let r = check(v);
    assert_eq!(r.status, "limited");
    assert!(r.tax.is_none());
    assert!(r.unsupported.iter().any(|s| s.contains("CAD basis")));
}

#[test]
fn tax_input_owner_assumption_never_asserts_legal_ownership() {
    let mut v = example();
    v["tax"]["owner_evidenced"] = json!(false);
    let r = check(v);
    assert!(r.sells[0].owner_index.is_none());
    assert!(r.purchases[0].owner_index.is_none());
    assert_eq!(r.tax.unwrap().tax_owner_index, 0);
    assert!(
        r.unsupported
            .iter()
            .any(|u| u.contains("legal tax attribution"))
    );
}

#[test]
fn verifies_independent_limit_price_and_exact_share_precision() {
    let mut v = example();
    v["orders"][0]["limit"] = json!("90");
    v["orders"][0]["limit_value"] = json!("90");
    assert!(violation(&check(v), "order_price"));
    let mut v = example();
    v["lots"][0]["quantity"] = json!("2.0000000001");
    assert!(finalize(serde_json::from_value(v).unwrap()).is_err());
}

#[test]
fn ambiguous_partial_specific_lot_sale_is_refused() {
    let mut v = example();
    v["lots"][0]["lot_id"] = Value::Null;
    let other = v["lots"][0].clone();
    v["lots"].as_array_mut().unwrap().push(other);
    v["sells"][0]["lot_id"] = Value::Null;
    assert!(violation(&check(v), "lot_identity"));
}

#[test]
fn an_exact_nine_decimal_fraction_can_close_a_position() {
    let mut v = example();
    v["lots"][0]["quantity"] = json!("1.000028571");
    v["sells"][0]["quantity"] = json!("1.000028571");
    v["sells"][0]["value"] = json!("100.0028571");
    v["sells"][0]["pnl"] = json!("-199.9971429");
    v["reported"]["gross_losses"] = json!("199.9971429");
    let r = check(v);
    assert!(r.violations.is_empty(), "{:?}", r.violations);
    assert_eq!(r.allocation["US"], Decimal::from(90));
    assert_eq!(r.allocation["Cash"], Decimal::new(506_102_828_529, 9));
    assert_eq!(r.sells[0].quantity, Decimal::new(1_000_028_571, 9));
    assert_eq!(r.sells[0].remaining_quantity, Decimal::ZERO);
    assert_eq!(r.sells[0].released_basis_usd, Decimal::from(300));
}

#[test]
fn an_originating_order_can_identify_several_distinct_lots() {
    let mut v = example();
    let mut other = v["lots"][0].clone();
    other["basis_usd"] = json!("250");
    v["lots"].as_array_mut().unwrap().push(other);
    assert!(violation(&check(v.clone()), "lot_identity"));
    for lot in v["lots"].as_array_mut().unwrap() {
        lot["originating_reference"] = json!(true);
    }
    assert!(!violation(&check(v.clone()), "lot_identity"));
    v["lots"][1]["basis_usd"] = json!("300");
    assert!(violation(&check(v), "lot_identity"));
}

#[test]
fn internally_consistent_order_is_checked_against_the_frozen_quote() {
    let mut v = example();
    v["frozen_marks"] = json!({"ALT":"88.00"});
    assert!(violation(&check(v.clone()), "order_price"));
    v["frozen_marks"] = json!({"ALT":"90.00"});
    assert!(!violation(&check(v), "order_price"));
}

#[test]
fn non_tradable_symbols_and_unknown_actions_make_a_sale_ineligible() {
    let mut v = example();
    v["non_tradable"] = json!(["OLD"]);
    assert!(violation(&check(v), "sale_eligibility"));
    let mut v = example();
    v["sells"][0]["action"] = json!("other");
    assert!(violation(&check(v), "sale_eligibility"));
}

#[test]
fn finalize_reports_the_cost_and_allocation_it_derives() {
    let run = |request: &Value| {
        crate::run(
            &serde_json::to_vec(&json!({"operation": "finalize", "request": request})).unwrap(),
        )
    };
    let mut v = example();
    let derived = run(&v).unwrap();
    assert_eq!(derived["status"], "limited");
    assert_eq!(derived["booking"]["transaction_cost"], "3.90");
    assert_eq!(derived["allocation"]["Cash"], "506.10");
    v["reported"]["transaction_cost"] = json!("3.90");
    assert!(run(&v).is_err());
    let mut v = example();
    v["orders"][0]["limit_value"] = json!("1");
    assert_eq!(run(&v).unwrap()["status"], "rejected");
}

#[test]
fn reserve_uses_limit_cash_and_never_rounds_a_shortfall_away() {
    let mut v = example();
    v["min_cash_reserve"] = json!("100");
    // The limit account closes at 55.20, above its 50 opening balance.
    assert!(check(v.clone()).violations.is_empty());
    v["orders"][0]["mark"] = json!("96");
    v["orders"][0]["limit"] = json!("96.96");
    v["orders"][0]["limit_value"] = json!("96.96");
    v["buys"][0]["value"] = json!("96");
    // 50 + 100 - 96.96 - 2 - 1.96 = 49.08 at limits, versus 50.04 at marks.
    v["min_cash_reserve"] = json!("49.08");
    let result = check(v.clone());
    assert!(result.violations.is_empty(), "{:?}", result.violations);
    assert_eq!(
        result.booking.unwrap().closing_usd_at_limits,
        Decimal::new(4908, 2)
    );
    v["min_cash_reserve"] = json!("49.081");
    assert!(violation(&check(v), "budget"));
}

#[test]
fn rounded_postings_defer_excess_fees_and_keep_both_cash_views() {
    use cash::{Posting::*, Purchase, SaleRow as Sale};
    let sales = [
        Sale {
            slot: 2,
            shares: 11,
            gross: 80,
            commission: 100,
        },
        Sale {
            slot: 3,
            shares: 12,
            gross: 150,
            commission: 100,
        },
    ];
    let buys = [Purchase {
        security: 9,
        shares: 20,
        marked: 20,
        limit: 22,
        commission: 2,
        cad_basis: Some(31),
    }];
    let plan = cash::plan(0, 1, 42, &sales, &buys, 1).unwrap();
    assert_eq!(
        (plan.gross, plan.marked, plan.limits, plan.commissions),
        (230, 20, 22, 202)
    );
    assert!(matches!(plan.calls.as_slice(), [
        Sell(0, 2, 11, 0), Deposit(1, 0),
        Sell(0, 3, 12, 50), Deposit(1, 50),
        Withdraw(0, 20), Withdraw(1, 20),
        Acquire(0, 9, 42, 20, 22, costs), Withdraw(1, 24),
        Withdraw(0, 1), Withdraw(1, 1),
    ] if costs == &[22, 31, 31, 31]));
}

#[test]
fn an_overflowing_basket_emits_no_plan() {
    let sale = cash::SaleRow {
        slot: 0,
        shares: 1,
        gross: u64::MAX,
        commission: 0,
    };
    let buy = cash::Purchase {
        security: 1,
        shares: 1,
        marked: 1,
        limit: u64::MAX,
        commission: 1,
        cad_basis: None,
    };
    assert!(cash::plan(0, 1, 42, &[sale, sale], &[], 0).is_none());
    assert!(cash::plan(0, 1, 42, &[], &[buy], 0).is_none());
}

#[test]
fn interleaved_symbols_keep_source_slots_and_one_fee_per_order() {
    let mut v = example();
    v["tax"] = Value::Null;
    v["orders"] = json!([]);
    v["buys"] = json!([]);
    let mut lots = Vec::new();
    let mut sells = Vec::new();
    for (i, (symbol, basis, quantity)) in [("ZZ", 40, 1), ("AA", 60, 1), ("ZZ", 80, 2)]
        .into_iter()
        .enumerate()
    {
        let mut lot = v["lots"][0].clone();
        let mut sale = v["sells"][0].clone();
        lot["symbol"] = json!(symbol);
        lot["lot_id"] = json!(format!("unit-{i}"));
        lot["basis_usd"] = json!(basis);
        sale["symbol"] = lot["symbol"].clone();
        sale["lot_id"] = lot["lot_id"].clone();
        sale["lot"] = json!(i);
        sale["quantity"] = json!(quantity);
        lots.push(lot);
        sells.push(sale);
    }
    v["lots"] = json!(lots);
    v["sells"] = json!(sells);
    let request = serde_json::from_value(v).unwrap();
    let result = ledger::execute(&request).unwrap();
    let actual: Vec<_> = result
        .sells
        .iter()
        .map(|s| (s.source_index, s.commission_usd, s.released_basis_usd))
        .collect();
    assert_eq!(
        actual,
        [
            (0, Decimal::new(33, 2), Decimal::from(20)),
            (1, Decimal::ONE, Decimal::from(30)),
            (2, Decimal::new(67, 2), Decimal::from(80))
        ]
    );
    assert_eq!(result.booking.commissions_usd, Decimal::TWO);
    assert_eq!(result.booking.closing_usd_at_marks, Decimal::from(444));
    let invalid = cash::Offered {
        slot: 0,
        held: 1,
        shares: 2,
        gross: 1,
    };
    assert!(cash::price_group(&[invalid], &[1], 1).is_none());
    assert!(cash::price_group(&[], &[1], 1).is_none());
}

#[test]
fn assembled_orders_must_match_each_original_offer() {
    use cash::{Offered, SaleRow, assemble_sales};
    let offer = Offered {
        slot: 2,
        shares: 7,
        held: 9,
        gross: 123,
    };
    let row = SaleRow {
        slot: 2,
        shares: 7,
        gross: 123,
        commission: 3,
    };
    assert_eq!(
        assemble_sales(&[(offer, Some(row))]).unwrap()[0].commission,
        3
    );
    for priced in [
        None,
        Some(SaleRow { slot: 1, ..row }),
        Some(SaleRow { shares: 8, ..row }),
        Some(SaleRow { gross: 124, ..row }),
    ] {
        assert!(assemble_sales(&[(offer, priced)]).is_none());
    }
}

/// The rule's request for an invented household of one directly held stock
/// sold down to the band, with fractional-cent marks and minimum commissions.
fn rule_request(cash: &str, reserve: &str, stock_mark: &str, bond_mark: &str) -> Value {
    json!({
        "schema_version": 1, "as_of": "2026-11-15",
        "projection": {
            "schema_version": 1, "composition_id": "a".repeat(64),
            "book": {"funds": {"WORLD": {"co:a": "0.5", "co:b": "0.5"}},
                     "direct": {"AAA": "co:a"}},
            "target_fund": "WORLD",
            "allocation": {"equity": "0.8", "bond": "0.2", "reit": "0", "cash": "0"},
            "holdings": [
                {"symbol": "AAA", "asset_class": "Equity", "value_usd": "9000"},
                {"symbol": "BONDS", "asset_class": "Bond", "value_usd": "1000"}]
        },
        "lots": [
            {"lot": 0, "symbol": "AAA", "quantity": "45", "price_usd": "100.0049",
             "basis_usd": "3000", "holding_started": "2020-01-02"},
            {"lot": 1, "symbol": "AAA", "quantity": "45", "price_usd": "99.9951",
             "basis_usd": "4000", "holding_started": "2020-01-02"}],
        "band": {"lower_trigger": "0.78", "lower_destination": "0.79",
                 "upper_destination": "0.81", "upper_trigger": "0.82"},
        "max_gain_per_excess": "0.25", "min_excess_share": "0.10",
        "trading_cost": "0.001", "min_order_usd": "0",
        "stock_buy": {"symbol": "WORLD", "mark": stock_mark},
        "bond_buy": {"symbol": "BONDS", "mark": bond_mark},
        "fees": {"commission_per_share": "0.0035", "min_commission": "0",
                 "spread_rate": "0.0003", "limit_buffer": "0.0025"},
        "cash_usd": cash, "min_cash_reserve": reserve
    })
}

/// The verifier's request for a rule basket: the same lots, sales and orders.
fn verifier_request(rule: &Value, basket: &crate::rule::Basket) -> Value {
    let us = json!({"US": "1"});
    let lots: Vec<_> = rule["lots"]
        .as_array()
        .unwrap()
        .iter()
        .map(|l| {
            json!({"symbol": l["symbol"], "lot_id": format!("invented-{}", l["lot"]),
                   "quantity": l["quantity"], "basis_usd": l["basis_usd"],
                   "price_usd": l["price_usd"], "acquired": l["holding_started"],
                   "holding_started": l["holding_started"], "exposure": us})
        })
        .collect();
    let price = |lot: usize| -> Decimal {
        rule["lots"][lot]["price_usd"]
            .as_str()
            .unwrap()
            .parse()
            .unwrap()
    };
    let basis = |lot: usize| -> Decimal {
        rule["lots"][lot]["basis_usd"]
            .as_str()
            .unwrap()
            .parse()
            .unwrap()
    };
    let held = |lot: usize| -> Decimal {
        rule["lots"][lot]["quantity"]
            .as_str()
            .unwrap()
            .parse()
            .unwrap()
    };
    let (mut gains, mut losses) = (Decimal::ZERO, Decimal::ZERO);
    let sells: Vec<_> = basket
        .sells
        .iter()
        .map(|s| {
            let pnl = s.shares * price(s.lot) - basis(s.lot) * s.shares / held(s.lot);
            gains += pnl.max(Decimal::ZERO);
            losses += (-pnl).max(Decimal::ZERO);
            json!({"lot": s.lot, "lot_id": format!("invented-{}", s.lot), "symbol": s.symbol,
                   "quantity": s.shares, "value": s.shares * price(s.lot), "pnl": pnl,
                   "action": "rebal_sell", "exposure": us})
        })
        .collect();
    let buys: Vec<_> = basket
        .buys
        .iter()
        .map(|b| json!({"symbol": b.symbol, "asset_class": "US", "quantity": b.shares.to_string().parse::<u64>().unwrap(),
                        "value": b.mark_value_usd, "exposure": us}))
        .collect();
    let orders: Vec<_> = basket
        .buys
        .iter()
        .map(|b| json!({"symbol": b.symbol, "asset_class": "US", "shares": b.shares.to_string().parse::<u64>().unwrap(),
                        "mark": b.mark, "limit": b.limit, "limit_value": b.limit_value_usd, "exposure": us}))
        .collect();
    let marks: serde_json::Map<String, Value> = basket
        .buys
        .iter()
        .map(|b| (b.symbol.clone(), json!(b.mark)))
        .collect();
    json!({
        "schema_version": 1, "as_of": rule["as_of"],
        "cash_usd": rule["cash_usd"], "valued_cash_usd": rule["cash_usd"],
        "settled_cash_usd": null, "min_cash_reserve": rule["min_cash_reserve"],
        "lots": lots, "sells": sells, "buys": buys, "orders": orders,
        "frozen_marks": marks,
        "fees": rule["fees"],
        "reported": {"gross_gains": gains, "gross_losses": losses},
        "recent_losses": {}, "replacement_groups": {}, "blocked_buys": [],
        "non_tradable": [], "composition": null, "tax": null
    })
}

/// What the rule sized before: purchases in exact decimals, which the books
/// then round line by line. Kept here to show the case it got wrong.
fn decimal_buys(rule: &Value, basket: &crate::rule::Basket) -> Vec<crate::rule::Purchase> {
    use crate::{
        costs::{commission, spread},
        order_terms::order_limit,
    };
    let dec = |v: &Value| -> Decimal { v.as_str().unwrap().parse().unwrap() };
    let fees = &rule["fees"];
    let (min, per, rate, buffer) = (
        dec(&fees["min_commission"]),
        dec(&fees["commission_per_share"]),
        dec(&fees["spread_rate"]),
        dec(&fees["limit_buffer"]),
    );
    let sold: Decimal = basket.sells.iter().map(|s| s.value_usd).sum();
    let shares: Decimal = basket.sells.iter().map(|s| s.shares).sum();
    let (cash, reserve) = (dec(&rule["cash_usd"]), dec(&rule["min_cash_reserve"]));
    let mut budget =
        sold + (cash - reserve.min(cash)) - commission(min, per, shares) - spread(rate, sold);
    let mut unspent = sold;
    let mut out = vec![];
    for (quote, wanted) in [
        (&rule["bond_buy"], sold.min(Decimal::from(900))),
        (&rule["stock_buy"], Decimal::MAX),
    ] {
        let mark = dec(&quote["mark"]);
        let limit = order_limit(mark, buffer);
        let unit = limit + per + rate * mark;
        let n = (wanted.min(unspent) / mark)
            .floor()
            .min(((budget - min) / unit).floor())
            .max(Decimal::ZERO);
        if n == Decimal::ZERO {
            continue;
        }
        budget -= n * limit + commission(min, per, n) + spread(rate, n * mark);
        unspent -= n * mark;
        out.push(crate::rule::Purchase {
            symbol: quote["symbol"].as_str().unwrap().into(),
            shares: n,
            mark,
            limit,
            mark_value_usd: n * mark,
            limit_value_usd: n * limit,
            commission_usd: Decimal::ZERO,
            spread_usd: Decimal::ZERO,
        });
    }
    out
}

#[test]
fn a_basket_the_decimal_sizing_left_a_few_cents_short_is_sized_to_keep_the_reserve() {
    // Cash of 100.45 over a reserve of 100, fractional-cent marks, and a
    // commission of 0.35 cents a share: each order's rounded rows move the
    // closing cash by a few cents from the exact decimals.
    let rule = rule_request("100.45", "100", "41.1237", "31.5695");
    let mut basket = crate::rule::propose(serde_json::from_value(rule.clone()).unwrap()).unwrap();
    let old = decimal_buys(&rule, &basket);
    let new = verifier_request(&rule, &basket);
    let result = check(new);
    assert!(result.violations.is_empty(), "{:?}", result.violations);
    let booking = result.booking.unwrap();
    assert!(booking.closing_usd_at_limits >= Decimal::from(100));
    assert!(booking.closing_usd_at_marks >= booking.closing_usd_at_limits);
    // The reported cost is the booked one: sales, spread and the two orders.
    assert_eq!(
        booking.commissions_usd + booking.spread_allowance_usd,
        basket.measures.estimated_fees_usd
    );
    for (bought, row) in basket.buys.iter().zip(&result.purchases) {
        assert_eq!(bought.commission_usd, row.commission_usd);
    }
    // The decimal sizing buys the same shares or more, and the books reject it.
    assert!(
        old.iter().map(|b| b.shares).sum::<Decimal>() > basket.buys.iter().map(|b| b.shares).sum()
    );
    basket.buys = old;
    let result = check(verifier_request(&rule, &basket));
    assert!(violation(&result, "budget"));
}

#[test]
fn rule_baskets_pass_the_budget_with_minimum_commissions_and_tight_cash() {
    for (cash, mark) in [
        ("100", "41.1237"),
        ("100.01", "47.4999"),
        ("350.55", "12.3449"),
        ("5000", "99.9951"),
    ] {
        let mut rule = rule_request(cash, "100", mark, "31.5695");
        rule["fees"]["min_commission"] = json!("1.25");
        let basket = crate::rule::propose(serde_json::from_value(rule.clone()).unwrap()).unwrap();
        let result = check(verifier_request(&rule, &basket));
        assert!(
            result.violations.is_empty(),
            "{cash}: {:?}",
            result.violations
        );
        assert!(!basket.buys.is_empty());
    }
}
