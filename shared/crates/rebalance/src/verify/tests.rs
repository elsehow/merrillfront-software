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
                   "value": "100", "pnl": "-50", "exposure": {"US": "1"}}],
        "buys": [{"symbol": "ALT", "asset_class": "US", "quantity": 1, "value": "90", "exposure": {"US": "1"}}],
        "orders": [{"symbol": "ALT", "asset_class": "US", "shares": 1, "mark": "90", "limit": "90.90",
                    "limit_value": "90.90", "exposure": {"US": "1"}}],
        "fees": {"commission_per_share": "0.01", "min_commission": "1", "spread_rate": "0.01", "limit_buffer": "0.01"},
        "reported": {"gross_gains": "0", "gross_losses": "50"},
        "recent_losses": {},
        "sheltered_trades": [],
        "sheltered_acquisitions": [],
        "withdrawals": [],
        "replacement_groups": {},
        "non_tradable": [],
        "composition": null, "outside_company_limit": [],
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
fn a_fraction_of_a_share_requires_the_entire_position() {
    let mut v = example();
    v["sells"][0]["quantity"] = json!("0.5");
    assert!(violation(&check(v), "required_exit"));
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
fn non_tradable_symbols_make_a_sale_ineligible() {
    let mut v = example();
    v["non_tradable"] = json!(["OLD"]);
    assert!(violation(&check(v), "sale_eligibility"));
}

/// Two lots of one symbol (2 and 3 shares) and a lot of another (1 share), so
/// that a sale can take part of a share while another lot of its symbol stays.
fn lots_and_sales() -> Value {
    let mut v = example();
    let mut more = v["lots"][0].clone();
    more["lot_id"] = json!("invented-lot-2");
    more["quantity"] = json!("3");
    more["basis_usd"] = json!("450");
    let mut other = v["lots"][0].clone();
    other["symbol"] = json!("NEW");
    other["lot_id"] = json!("invented-lot-3");
    other["quantity"] = json!("1");
    other["basis_usd"] = json!("150");
    v["lots"].as_array_mut().unwrap().push(more);
    v["lots"].as_array_mut().unwrap().push(other);
    v["tax"] = Value::Null;
    v
}

fn sell(v: &mut Value, lot: usize, quantity: &str) {
    let source = v["lots"]
        .get(lot)
        .cloned()
        .unwrap_or_else(|| v["lots"][0].clone());
    let sale = json!({
        "symbol": source["symbol"], "lot": lot, "lot_id": source["lot_id"],
        "quantity": quantity, "value": "0", "pnl": "0", "exposure": {"US": "1"}
    });
    v["sells"].as_array_mut().unwrap().push(sale);
}

fn kinds(r: &Receipt) -> Vec<&'static str> {
    r.violations.iter().map(|v| v.kind).collect()
}

#[test]
fn the_proved_sale_check_names_each_refusal_by_its_kind() {
    let rejected = |v: Value, kind: &str| {
        let r = check(v);
        assert!(violation(&r, kind), "{kind}: {:?}", r.violations);
    };
    let mut v = lots_and_sales();
    v["sells"] = json!([]);
    sell(&mut v, 1, "3");
    sell(&mut v, 1, "3");
    rejected(v, "lot_quantity");
    let mut v = lots_and_sales();
    v["sells"] = json!([]);
    sell(&mut v, 1, "3.000000001");
    rejected(v, "lot_quantity");
    let mut v = lots_and_sales();
    v["sells"] = json!([]);
    sell(&mut v, 7, "1");
    rejected(v, "lot_identity");
    // Part of a share of OLD while its second lot stays.
    let mut v = lots_and_sales();
    v["sells"] = json!([]);
    sell(&mut v, 0, "1.5");
    rejected(v.clone(), "required_exit");
    // Every lot of OLD is sold, the second in part: still a lot not sold in full.
    sell(&mut v, 1, "1");
    rejected(v.clone(), "required_exit");
    // A whole share of OLD, or the part-share sale of the whole position, is not refused.
    let mut v = lots_and_sales();
    v["sells"] = json!([]);
    sell(&mut v, 0, "1");
    sell(&mut v, 2, "1");
    let r = check(v);
    assert!(!kinds(&r).contains(&"required_exit"), "{:?}", r.violations);
    assert!(!kinds(&r).contains(&"lot_quantity"), "{:?}", r.violations);
}

/// The partial sales the planner's export review blocked as fractional or as
/// ambiguous by date, quantity and cost are refused here, and those it let
/// through are not: one lot of OLD (2 shares) and a twin as each case states.
#[test]
fn every_sale_the_export_review_blocked_is_refused_and_no_other() {
    let book = |twin: Option<(Value, bool)>, first: (Value, bool), sales: &[(usize, &str)]| {
        let mut v = example();
        v["tax"] = Value::Null;
        v["lots"][0]["lot_id"] = first.0;
        v["lots"][0]["originating_reference"] = json!(first.1);
        if let Some((lot_id, originating)) = twin {
            let mut other = v["lots"][0].clone();
            other["lot_id"] = lot_id;
            other["originating_reference"] = json!(originating);
            v["lots"].as_array_mut().unwrap().push(other);
        }
        v["sells"] = json!([]);
        for (lot, quantity) in sales {
            sell(&mut v, *lot, quantity);
        }
        kinds(&check(v))
    };
    let id = |text: &str| (json!(text), false);
    let origin = |text: &str| (json!(text), true);
    let none = (Value::Null, false);
    let ambiguous = |kinds: Vec<&str>| kinds.contains(&"lot_identity");
    // A lot with no reference and no twin may be sold in part.
    assert!(!ambiguous(book(None, none.clone(), &[(0, "1")])));
    // Twins with no reference, or split from one order: a partial sale is
    // refused, a sale of both in full is not.
    for twin in [none.clone(), origin("order-1")] {
        let first = if twin.1 { twin.clone() } else { none.clone() };
        assert!(ambiguous(book(
            Some(twin.clone()),
            first.clone(),
            &[(0, "1")]
        )));
        let both = [(0, "2"), (1, "2")];
        assert!(!ambiguous(book(Some(twin), first, &both)));
    }
    // A broker reference that a lot split from an order also carries does not
    // tell the lot apart.
    assert!(ambiguous(book(
        Some(origin("lot-1")),
        id("lot-1"),
        &[(0, "1")]
    )));
    assert!(!ambiguous(book(
        Some(origin("lot-2")),
        id("lot-1"),
        &[(0, "1")]
    )));
    // Part of a share of a position not sold in full, even of a lot that has
    // its own reference, is refused; of a position sold in full it is not.
    let refused = book(None, id("lot-1"), &[(0, "1.5")]);
    assert!(refused.contains(&"required_exit") && !ambiguous(refused));
}

#[test]
fn a_part_share_of_a_position_sold_in_every_lot_is_not_refused() {
    let mut v = lots_and_sales();
    v["lots"][0]["quantity"] = json!("1.5");
    v["sells"] = json!([]);
    sell(&mut v, 0, "1.5");
    sell(&mut v, 1, "3");
    let r = check(v);
    assert!(!violation(&r, "required_exit"), "{:?}", r.violations);
    assert!(!violation(&r, "lot_quantity"), "{:?}", r.violations);
}

#[test]
fn a_non_tradable_purchase_is_an_ineligible_one() {
    let mut v = example();
    v["non_tradable"] = json!(["ALT"]);
    let r = check(v);
    assert!(violation(&r, "buy_eligibility") && !violation(&r, "wash_sale"));
}

#[test]
fn a_second_purchase_of_a_symbol_is_a_mismatch_of_orders() {
    let mut v = example();
    let again = v["buys"][0].clone();
    v["buys"].as_array_mut().unwrap().push(again);
    assert!(violation(&check(v), "order_match"));
}

/// The proved purchase check takes the statutory window as a number of days. A loss
/// is recent when it is not after the day of the order and within 30 days of it.
#[test]
fn the_loss_window_the_proved_check_uses_is_the_statutory_one() {
    let as_of = NaiveDate::from_ymd_opt(2026, 11, 15).unwrap();
    for offset in -40_i64..=40 {
        let day = as_of + chrono::Duration::days(offset);
        let mut v = example();
        v["recent_losses"] = json!({"ALT": [day.to_string()]});
        let old = day <= as_of && offset.unsigned_abs() <= 30;
        assert_eq!(
            violation(&check(v), "wash_sale"),
            old,
            "a loss {offset} days from the order"
        );
    }
}

/// The proved loss check takes the screening window as a number of days. A lot is
/// recent when it is within 31 days of the day of the order, and not after it.
#[test]
fn the_loss_window_the_loss_check_uses_is_the_screening_one() {
    let as_of = NaiveDate::from_ymd_opt(2026, 11, 15).unwrap();
    for offset in -40_i64..=0 {
        let day = as_of + chrono::Duration::days(offset);
        let mut v = example();
        v["lots"][0]["acquired"] = json!(day.to_string());
        assert_eq!(
            violation(&check(v), "wash_sale"),
            offset.unsigned_abs() <= 31,
            "a lot acquired {offset} days from the order"
        );
    }
}

#[test]
fn a_canadian_loss_is_barred_by_a_purchase_of_its_pool_and_a_us_loss_only_is_not() {
    let pooled = |costs: [&str; 3]| {
        let mut v = example();
        v["tax"]["buy_pools"] = json!({"ALT": "OLD"});
        v["tax"]["native_basis"]["0"]["costs_cad"] = json!(costs);
        v
    };
    // Proceeds are 123.75 Canadian dollars, and half the pool's cost is released.
    assert!(violation(
        &check(pooled(["300", "300", "300"])),
        "wash_sale"
    ));
    for costs in [
        ["300", "100", "100"],
        ["100", "300", "100"],
        ["100", "100", "300"],
    ] {
        assert!(violation(&check(pooled(costs)), "wash_sale"), "{costs:?}");
    }
    // A gain in Canadian dollars in every scenario leaves a US loss alone.
    let r = check(pooled(["100", "100", "100"]));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    assert_eq!(r.sells[0].tax_gain_usd, Decimal::from(-51));
    // Without the shared pool, nothing bars the Canadian loss.
    let mut v = example();
    v["tax"]["buy_pools"] = json!({"ALT": "OTHER"});
    assert!(!violation(&check(v), "wash_sale"));
}

#[test]
fn negative_canadian_proceeds_are_a_canadian_loss() {
    let negative = |commission: &str| {
        let mut v = example();
        v["cash_usd"] = json!("300");
        v["fees"]["min_commission"] = json!(commission);
        v["tax"]["buy_pools"] = json!({"ALT": "OLD"});
        v["tax"]["native_basis"]["0"]["costs_cad"] = json!(["0", "0", "0"]);
        check(v)
    };
    // The commission exceeds the proceeds: the Canadian proceeds are below zero.
    assert!(violation(&negative("101"), "wash_sale"));
    // Proceeds of 123.75 against costs of nothing are a gain: only the US loss stands.
    let r = negative("1");
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
}

#[test]
fn a_recent_lot_of_a_related_symbol_or_of_the_pool_bars_a_loss() {
    let with_lot = |acquired: &str, group: Value, pool: &str| {
        let mut v = example();
        let mut lot = v["lots"][0].clone();
        lot["symbol"] = json!("NEW");
        lot["lot_id"] = json!("invented-lot-2");
        lot["acquired"] = json!(acquired);
        lot["holding_started"] = json!(acquired);
        v["lots"].as_array_mut().unwrap().push(lot);
        v["tax"]["native_basis"]["1"] = json!({"pool": pool, "costs_cad": ["300", "300", "300"]});
        v["replacement_groups"] = group;
        v
    };
    // A recent lot of an unrelated symbol and pool bars nothing.
    let r = check(with_lot("2026-11-10", json!({}), "NEW"));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    // Listed as related to the sold symbol, it does; the other way round it does not.
    let r = check(with_lot("2026-11-10", json!({"OLD": ["NEW"]}), "NEW"));
    assert!(violation(&r, "wash_sale"), "{:?}", r.violations);
    let r = check(with_lot("2026-11-10", json!({"NEW": ["OLD"]}), "NEW"));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    // An old related lot does not.
    let r = check(with_lot("2026-01-10", json!({"OLD": ["NEW"]}), "NEW"));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    // The same Canadian pool does, for a Canadian loss.
    let r = check(with_lot("2026-11-10", json!({}), "OLD"));
    assert!(violation(&r, "wash_sale"), "{:?}", r.violations);
}

#[test]
fn a_purchase_of_a_related_symbol_bars_a_loss_one_way_only() {
    // The loss is on OLD and the purchase is of ALT.
    let with_group = |group: Value| {
        let mut v = example();
        v["replacement_groups"] = group;
        check(v)
    };
    let r = with_group(json!({"OLD": ["ALT"]}));
    assert!(violation(&r, "wash_sale"), "{:?}", r.violations);
    let r = with_group(json!({"ALT": ["OLD"]}));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    let r = with_group(json!({}));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
}

#[test]
fn a_recent_loss_on_a_security_that_lists_the_purchase_bars_it_one_way_only() {
    // The purchase is of ALT, and the loss was realized on GONE two weeks ago.
    let with_group = |group: Value| {
        let mut v = example();
        v["recent_losses"] = json!({"GONE": ["2026-11-01"]});
        v["replacement_groups"] = group;
        check(v)
    };
    let r = with_group(json!({"GONE": ["ALT"]}));
    assert!(violation(&r, "wash_sale"), "{:?}", r.violations);
    assert!(
        r.violations
            .iter()
            .any(|v| v.message == "Recent loss sale restricts buying ALT")
    );
    let r = with_group(json!({"ALT": ["GONE"]}));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    let r = with_group(json!({}));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
}

#[test]
fn the_review_counts_the_sheltered_purchases_and_last_purchases() {
    // The basket sells OLD at a loss and buys ALT; a sheltered account trades too.
    let with = |trades: Value, acquisitions: Value| {
        let mut v = example();
        v["sheltered_trades"] = trades;
        v["sheltered_acquisitions"] = acquisitions;
        check(v)
    };
    let r = with(json!([]), json!([]));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    // A sheltered purchase of OLD stands beside the loss; a sale of it does not.
    let r = with(json!([{"symbol": "OLD", "delta_usd": "300"}]), json!([]));
    assert!(
        r.violations
            .iter()
            .any(|v| v.message == "OLD is both loss-sold and bought"),
        "{:?}",
        r.violations
    );
    let r = with(json!([{"symbol": "OLD", "delta_usd": "-300"}]), json!([]));
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    // A sheltered purchase of a symbol OLD lists is barred the same way.
    let mut v = example();
    v["sheltered_trades"] = json!([{"symbol": "KIN", "delta_usd": "45.5"}]);
    v["replacement_groups"] = json!({"OLD": ["KIN"]});
    assert!(violation(&check(v), "wash_sale"));
    // A sheltered account's last purchase of OLD ten days ago bars the loss;
    // one two months ago does not.
    let r = with(
        json!([]),
        json!([{"symbol": "OLD", "acquired": "2026-11-05"}]),
    );
    assert!(
        r.violations
            .iter()
            .any(|v| v.message
                == "Known recent purchases restrict a loss sale of OLD (source lot 0)"),
        "{:?}",
        r.violations
    );
    let r = with(
        json!([]),
        json!([{"symbol": "OLD", "acquired": "2026-09-15"}]),
    );
    assert!(!violation(&r, "wash_sale"), "{:?}", r.violations);
    // A recent loss on KIN refuses a sheltered purchase of it, named as such;
    // ALT bought by the basket and the account is one purchase.
    let mut v = example();
    v["recent_losses"] = json!({"KIN": ["2026-11-01"]});
    v["sheltered_trades"] =
        json!([{"symbol": "ALT", "delta_usd": "12"}, {"symbol": "KIN", "delta_usd": "45.5"}]);
    let r = check(v);
    assert!(
        r.violations
            .iter()
            .any(|v| v.message == "Recent loss sale restricts buying KIN"),
        "{:?}",
        r.violations
    );
    assert!(!violation(&r, "order_match"), "{:?}", r.violations);
    // A sheltered purchase dated after the order is refused as input.
    let mut v = example();
    v["sheltered_acquisitions"] = json!([{"symbol": "OLD", "acquired": "2026-11-16"}]);
    assert!(finalize(serde_json::from_value(v).unwrap()).is_err());
}

#[test]
fn finalize_reports_the_cost_and_allocation_it_derives() {
    let run = |request: &Value| {
        let request = serde_json::from_value(request.clone()).map_err(|e| e.to_string())?;
        let receipt = finalize(request)?;
        serde_json::to_value(receipt).map_err(|e| e.to_string())
    };
    let mut v = example();
    let derived = run(&v).unwrap();
    assert_eq!(derived["status"], "limited");
    assert_eq!(derived["booking"]["transaction_cost"], "3.90");
    assert_eq!(derived["allocation"]["Cash"], "506.10");
    v["reported"]["transaction_cost"] = json!("3.90");
    assert!(serde_json::from_value::<Request>(v).is_err());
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

/// The proposal request for an invented household of one directly held stock
/// sold down to the band, with fractional-cent marks and minimum commissions.
fn proposal_request(cash: &str, reserve: &str, stock_mark: &str, bond_mark: &str) -> Value {
    crate::proposal::tests::request(cash, reserve, stock_mark, bond_mark)
}

/// The rule's basket for a proposal request, and the verifier's request for a
/// basket, both built by the production code.
fn rule_basket(request: &Value) -> crate::rule::Basket {
    let request: crate::proposal::Request = serde_json::from_value(request.clone()).unwrap();
    crate::rule::propose(crate::proposal::rule_request(&request).unwrap()).unwrap()
}

fn verifier_request(request: &Value, basket: &crate::rule::Basket) -> Request {
    let request: crate::proposal::Request = serde_json::from_value(request.clone()).unwrap();
    crate::proposal::verifier_request(request, basket).unwrap()
}

/// What the rule sized before: purchases in exact decimals, which the books
/// then round line by line. Kept here to show the case it got wrong.
fn decimal_buys(rule: &Value, basket: &crate::rule::Basket) -> Vec<crate::rule::Purchase> {
    use crate::{
        costs::{commission, spread},
        order_terms::order_limit,
    };
    let dec = |v: &Value| -> Decimal { v.as_str().unwrap().parse().unwrap() };
    let fees = &rule["rebalancing_rule"]["fees"];
    let (min, per, rate, buffer) = (
        dec(&fees["min_commission"]),
        dec(&fees["commission_per_share"]),
        dec(&fees["spread_rate"]),
        dec(&fees["limit_buffer"]),
    );
    let sold: Decimal = basket.sells.iter().map(|s| s.value_usd).sum();
    let shares: Decimal = basket.sells.iter().map(|s| s.shares).sum();
    let (cash, reserve) = (
        dec(&rule["cash_usd"]),
        dec(&rule["rebalancing_rule"]["min_cash_reserve"]),
    );
    let mut budget =
        sold + (cash - reserve.min(cash)) - commission(min, per, shares) - spread(rate, sold);
    let mut unspent = sold;
    let mut out = vec![];
    for (quote, fund, wanted) in [
        (&rule["bond_buy"], "bond_fund", sold.min(Decimal::from(900))),
        (&rule["stock_buy"], "stock_fund", Decimal::MAX),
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
            symbol: rule["rebalancing_rule"][fund].as_str().unwrap().into(),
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
    // Cash of 104.14 over a reserve of 100, fractional-cent marks, and a
    // commission of 0.35 cents a share: each order's rounded rows move the
    // closing cash by a few cents from the exact decimals.
    let mut request = proposal_request("104.14", "100", "42.8671", "31.5695");
    for lot in request["lots"].as_array_mut().unwrap() {
        lot["price_usd"] = json!("99.8841");
    }
    let mut basket = rule_basket(&request);
    let old = decimal_buys(&request, &basket);
    let result = finalize(verifier_request(&request, &basket)).unwrap();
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
    let result = finalize(verifier_request(&request, &basket)).unwrap();
    assert!(violation(&result, "budget"));
}

#[test]
fn rule_baskets_pass_the_budget_with_minimum_commissions_and_tight_cash() {
    for (cash, mark) in [
        ("100", "41.1237"),
        ("100.01", "47.4999"),
        ("350.55", "12.3449"),
        ("900", "99.9951"),
    ] {
        let mut request = proposal_request(cash, "100", mark, "31.5695");
        request["rebalancing_rule"]["fees"]["min_commission"] = json!("1.25");
        let proposed = crate::proposal::propose(serde_json::from_value(request).unwrap()).unwrap();
        assert!(
            proposed.receipt.violations.is_empty(),
            "{cash}: {:?}",
            proposed.receipt.violations
        );
        assert!(!proposed.basket.buys.is_empty());
    }
}

#[test]
fn a_basket_that_leaves_a_company_outside_the_limit_is_rejected_for_the_company_band() {
    let request = proposal_request("100.45", "100", "41.1237", "31.5695");
    let basket = rule_basket(&request);
    assert!(!basket.sells.is_empty() && !basket.buys.is_empty());
    let result = finalize(verifier_request(&request, &basket)).unwrap();
    assert!(
        !violation(&result, "company_band"),
        "{:?}",
        result.violations
    );
    // The same basket booked against a limit it cannot meet.
    let mut tight = request;
    tight["composition"]["max_company_drift_weight"] = json!("0.001");
    let result = finalize(verifier_request(&tight, &basket)).unwrap();
    assert_eq!(result.status, "rejected");
    assert!(violation(&result, "company_band"));
    assert!(result.composition.is_some_and(|review| !review.within_band));
}
