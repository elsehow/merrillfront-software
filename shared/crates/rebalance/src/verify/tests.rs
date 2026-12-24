use super::*;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

fn example() -> Value {
    json!({
        "as_of": "2026-11-15",
        "cash_usd": "50", "valued_cash_usd": "500", "settled_cash_usd": "45",
        "min_cash_reserve": "20",
        "lots": [{"symbol": "OLD", "lot_id": "invented-lot-1", "quantity": "2",
                  "basis_usd": "300", "price_usd": "100", "acquired": "2022-05-01",
                  "holding_started": "2022-05-01", "exposure": {"US": "1"}}],
        "sells": [{"lot": 0, "quantity": "1"}],
        "orders": [{"symbol": "ALT", "shares": 1, "mark": "90", "limit": "90.90",
                    "limit_value": "90.90", "exposure": {"US": "1"}}],
        "fees": {"commission_per_share": "0.01", "min_commission": "1", "spread_rate": "0.01", "limit_buffer": "0.01"},
        "sheltered_trades": [],
        "sheltered_acquisitions": [],
        "withdrawals": [],
        "replacement_groups": {},
        "composition": null, "review": true, "outside_company_limit": [],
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
fn checks_recent_and_contemporaneous_replacement_risk() {
    let mut v = example();
    v["lots"][0]["acquired"] = json!("2026-10-15");
    assert!(violation(&check(v), "wash_sale"));
    let mut v = example();
    v["orders"][0]["symbol"] = json!("OLD");
    assert!(violation(&check(v), "wash_sale"));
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
fn a_share_count_finer_than_the_books_is_refused() {
    let mut v = example();
    v["lots"][0]["quantity"] = json!("2.0000000001");
    assert!(finalize(serde_json::from_value(v).unwrap()).is_err());
}

#[test]
fn an_exact_nine_decimal_fraction_can_close_a_position() {
    let mut v = example();
    v["lots"][0]["quantity"] = json!("1.000028571");
    v["sells"][0]["quantity"] = json!("1.000028571");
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
    assert!(!violation(&check(v), "lot_identity"));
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
fn the_books_convert_at_the_rate_to_twelve_decimals_to_the_nearest_cent() {
    let booked = |rate: &str| {
        let mut v = example();
        v["tax"]["reference"]["usd_per_cad"] = json!(rate);
        let r = check(v);
        assert!(r.violations.is_empty(), "{:?}", r.violations);
        let sale = &r.sells[0];
        let net = sale.gross_proceeds_usd - sale.commission_usd;
        assert_eq!(net, Decimal::from(99));
        (sale.cad_proceeds, r.purchases[0].basis_cad)
    };
    // 99 and 91 US dollars over 0.731234567891: 135.387... and 124.447...
    let rounded = booked("0.731234567891");
    assert_eq!(
        rounded,
        (Some(Decimal::new(13539, 2)), Some(Decimal::new(12445, 2)))
    );
    assert_eq!(booked("0.7312345678912345678"), rounded);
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
    v["transaction_cost"] = json!("3.90");
    assert!(serde_json::from_value::<Request>(v).is_err());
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
    use crate::costs::{commission, spread};
    use portfolio::units::round_cents;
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
        let limit = round_cents(mark * (Decimal::ONE + buffer));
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
