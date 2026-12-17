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
        "reported": {"gross_gains": "0", "gross_losses": "50", "transaction_cost": "3.90",
                     "allocation": {"US": "190", "Cash": "506.10"}, "bond_floor": "0",
                     "allocation_anchor": {}},
        "recent_losses": {},
        "replacement_groups": {},
        "blocked_buys": [],
        "non_tradable": [],
        "evidence": {"sale_actions": {"0": ["rebal_sell"]}, "blocked_loss_lots": [],
                     "buy_classes": {"ALT": "US"}, "required_exits": [], "target": {"US": "0.30"},
                     "target_forward": null, "drift_band": "0.05", "bond_floor": "0",
                     "harvest_classes": [], "allocation_anchor": null},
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
    verify(serde_json::from_value(value).unwrap()).unwrap()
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
    assert!(ledger.contains("cash::assemble_sales(&by_position)"));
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
    v["reported"]["transaction_cost"] = json!("203.90005");
    v["reported"]["allocation"] = json!({"US": "190.005", "Cash": "306.09495"});

    let result = check(v);
    assert!(result.violations.is_empty(), "{:?}", result.violations);
    assert!(result.tax.is_some());
    let booking = result.booking.unwrap();
    assert_eq!(booking.gross_proceeds_usd, Decimal::from(100));
    assert_eq!(booking.commissions_usd, Decimal::from(202));
    assert_eq!(booking.bought_at_marks_usd, Decimal::from(90));
    assert_eq!(booking.bought_at_limits_usd, Decimal::new(9091, 2));
    assert_eq!(booking.closing_usd_at_marks, Decimal::new(10610, 2));
    assert_eq!(booking.closing_usd_at_limits, Decimal::new(10519, 2));
}

#[test]
fn rounded_sale_releases_basis_and_prices_annual_tax_and_carries() {
    let v = example();
    let result = check(v);
    assert_eq!(result.status, "limited");
    assert!(result.violations.is_empty(), "{:?}", result.violations);
    let booking = result.booking.unwrap();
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
    v["evidence"]["buy_classes"] = json!({});
    assert!(violation(&check(v.clone()), "buy_eligibility"));
    v["evidence"]["buy_classes"] = example()["evidence"]["buy_classes"].clone();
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
    v["evidence"]["buy_classes"] = json!({"OLD": "US"});
    assert!(violation(&check(v), "wash_sale"));
}

#[test]
fn fractional_orders_and_consolidations_require_the_entire_position() {
    let mut v = example();
    v["sells"][0]["quantity"] = json!("0.5");
    assert!(violation(&check(v), "required_exit"));
    let mut v = example();
    v["evidence"]["required_exits"] = json!(["OLD"]);
    assert!(violation(&check(v), "required_exit"));
}

#[test]
fn checks_unreported_fees_bond_floor_and_drift_after_rounding() {
    let mut v = example();
    v["reported"]["transaction_cost"] = json!("0");
    v["evidence"]["bond_floor"] = json!("100");
    v["evidence"]["target"] = json!({"US": "0.5"});
    let r = check(v);
    assert!(violation(&r, "fees"));
    assert!(violation(&r, "bond_floor"));
    assert!(violation(&r, "allocation_band"));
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
    assert!(verify(serde_json::from_value(v).unwrap()).is_err());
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
    v["reported"]["transaction_cost"] = json!("3.900028571");
    v["reported"]["allocation"] = json!({"Cash": "506.102828529", "US": "90"});
    v["evidence"]["target"] = json!({"US": "0.15"});
    let r = check(v);
    assert!(r.violations.is_empty(), "{:?}", r.violations);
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
fn household_limits_are_checked_again_on_the_emitted_orders() {
    let mut v = example();
    v["evidence"]["equity_range"] = json!(["190", "190"]);
    assert!(check(v.clone()).violations.is_empty());
    v["evidence"]["equity_range"] = json!(["180", "189.99"]);
    assert!(violation(&check(v.clone()), "equity_range"));
    v["evidence"]["equity_range"] = json!(["190", "190"]);
    v["evidence"]["blocked_sales"] = json!([0]);
    assert!(violation(&check(v), "sale_eligibility"));
}

#[test]
fn finalize_derives_the_same_receipt_that_verify_checks() {
    let run = |operation: &str, request: &Value| {
        crate::run(
            &serde_json::to_vec(&json!({"operation": operation, "request": request})).unwrap(),
        )
    };
    let mut v = example();
    let checked = run("verify", &v).unwrap();
    assert!(run("finalize", &v).is_err());
    let reported = v["reported"].as_object_mut().unwrap();
    reported.remove("transaction_cost");
    assert!(run("verify", &v).is_err());
    assert!(run("finalize", &v).is_err());
    v["reported"].as_object_mut().unwrap().remove("allocation");
    assert!(run("verify", &v).is_err());
    let derived = run("finalize", &v).unwrap();
    assert_eq!(derived, checked);
    assert_eq!(derived["status"], "limited");
    v["orders"][0]["limit_value"] = json!("1");
    assert_eq!(run("finalize", &v).unwrap()["status"], "rejected");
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
    v["reported"]["transaction_cost"] = json!("3.96");
    v["reported"]["allocation"] = json!({"US":"196","Cash":"500.04"});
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
fn a_missing_reported_cash_balance_cannot_hide_a_difference() {
    let mut v = example();
    v["reported"]["allocation"]
        .as_object_mut()
        .unwrap()
        .remove("Cash");
    assert!(violation(&check(v), "allocation_accounting"));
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
