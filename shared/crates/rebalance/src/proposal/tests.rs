use super::*;
use crate::rule::tests::{Rng, d};
use serde_json::{Value, json};

/// The request for an invented household of one directly held stock sold down
/// to the band, with fractional-cent marks and minimum commissions.
pub(crate) fn request(cash: &str, reserve: &str, stock_mark: &str, bond_mark: &str) -> Value {
    let us = json!({"US": "1"});
    json!({
        "schema_version": 1, "as_of": "2026-11-15",
        "cash_usd": cash, "valued_cash_usd": cash, "settled_cash_usd": null,
        "cash_needed_usd": "0", "review": true,
        "lots": [
            {"symbol": "AAA", "lot_id": "invented-0", "quantity": "45",
             "basis_usd": "3000", "price_usd": "100.0049", "acquired": "2020-01-02",
             "holding_started": "2020-01-02", "exposure": us},
            {"symbol": "AAA", "lot_id": "invented-1", "quantity": "45",
             "basis_usd": "4000", "price_usd": "100.0049", "acquired": "2020-01-02",
             "holding_started": "2020-01-02", "exposure": us}],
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
            "cash_order": ["taxable"],
            "replacements": {}
        },
        "stock_buy": {"mark": stock_mark, "asset_class": "US", "exposure": us},
        "bond_buy": {"mark": bond_mark, "asset_class": "US", "exposure": us},
        "realized_trades": [],
        "non_tradable": [],
        "sheltered": [],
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

/// The funds the proposal's basket names as barred, each with the day it frees.
fn barred(value: Value) -> Vec<(String, String)> {
    proposed(value)
        .unwrap()
        .basket
        .barred
        .iter()
        .map(|b| (b.symbol.clone(), b.buyable_on.to_string()))
        .collect()
}

#[test]
fn a_loss_realized_on_a_purchase_fund_in_the_last_thirty_days_bars_it_from_the_proposal() {
    for (symbol, day, frees) in [
        ("WORLD", "2026-11-01", Some("2026-12-02")),
        ("WORLD", "2026-10-16", Some("2026-11-16")),
        ("WORLD", "2026-10-15", None),
        ("BONDS", "2026-11-15", Some("2026-12-16")),
        ("BONDS", "2026-11-16", None),
        ("OTHER", "2026-11-01", None),
    ] {
        let mut value = request("100.45", "100", "41.1237", "31.5695");
        value["realized_trades"] = json!([{"symbol": symbol, "date": day, "result_usd": "-1"}]);
        let proposed = proposed(value.clone()).unwrap();
        assert!(
            proposed
                .basket
                .buys
                .iter()
                .all(|b| Some(b.symbol.as_str()) != frees.map(|_| symbol)),
            "{symbol} {day}"
        );
        let expected: Vec<(String, String)> = frees
            .map(|frees| (symbol.to_string(), frees.to_string()))
            .into_iter()
            .collect();
        assert_eq!(barred(value), expected, "{symbol} {day}");
    }
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    value["non_tradable"] = json!(["BONDS"]);
    assert_eq!(
        proposed(value).err(),
        Some("BONDS cannot be bought: it is not tradable".into())
    );
}

#[test]
fn a_loss_on_a_security_that_lists_a_purchase_fund_bars_it_one_way_only() {
    let with = |replacements: Value| {
        let mut value = request("100.45", "100", "41.1237", "31.5695");
        value["realized_trades"] =
            json!([{"symbol": "OTHER", "date": "2026-11-01", "result_usd": "-0.01"}]);
        value["rebalancing_rule"]["replacements"] = replacements;
        barred(value)
    };
    assert!(with(json!({})).is_empty());
    assert_eq!(
        with(json!({"OTHER": ["WORLD"]})),
        [("WORLD".to_string(), "2026-12-02".to_string())]
    );
    assert!(with(json!({"WORLD": ["OTHER"]})).is_empty());
}

/// The lots the rule's gate leaves on offer for a request.
fn rule_lots(value: Value) -> Vec<usize> {
    let request: Request = serde_json::from_value(value).unwrap();
    let request = rule_request(&request).unwrap();
    let plan = rule::sheltered_plan(&request).unwrap();
    let held = rule::screen_of(&request, &plan)
        .held_back(&request, request.lots.iter(), true)
        .unwrap();
    request
        .lots
        .iter()
        .map(|lot| lot.lot)
        .filter(|lot| !held.contains(lot))
        .collect()
}

/// The request with lot 0 at a loss in US dollars, lot 1 at a gain, and a third
/// lot, of `BBB`, acquired on `acquired`, that is not offered: the composition
/// does not class `BBB`.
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

/// A tax context for the three lots of `replacement_request`: their pools, lot
/// 0's three Canadian costs, and the pools the purchases join.
fn tax(pools: [&str; 3], costs: [&str; 3], buy_pools: Value) -> Value {
    json!({"owner_index": 0, "owner_evidenced": false, "low": null, "high": null,
           "reference": {"year": 2026, "usd_per_cad": "0.8", "joint": false,
                         "people": [{"born": "1980-01-01", "us": [], "canada": [],
                                     "canada_losses": "0"}],
                         "us_losses": ["0", "0"]},
           "native_basis": {"0": {"pool": pools[0], "costs_cad": costs},
                            "1": {"pool": pools[1], "costs_cad": ["1", "1", "1"]},
                            "2": {"pool": pools[2], "costs_cad": ["1", "1", "1"]}},
           "buy_pools": buy_pools, "provenance": "invented"})
}

#[test]
fn a_loss_at_the_low_canadian_estimate_alone_holds_a_lot_back() {
    let mut value = replacement_request("2026-11-10");
    value["lots"][0]["basis_usd"] = json!("3000");
    // Lot 1 is of the same pool, and is held back with it: what a share of either costs is the average of their 90.
    // A share brings 9,997 US cents after its charges. Without the margin of 7
    // that covers 12,487 Canadian, less one for each doubling of its pool's two
    // lots: 12,485, and 11,236.50 dollars for the 90 shares, a dollar of it lot 1's.
    value["tax"] = tax(["AAA", "AAA", "BBB"], ["1", "11235.51", "1"], json!({}));
    assert_eq!(rule_lots(value.clone()), Vec::<usize>::new());
    value["tax"] = tax(["AAA", "AAA", "BBB"], ["1", "11235.50", "1"], json!({}));
    assert_eq!(rule_lots(value), vec![0, 1]);
}

/// What lot `at` cost in Canadian dollars at the three estimates: its shares at
/// the average of its pool.
fn pooled_costs(request: &Request, at: usize) -> Option<[Decimal; 3]> {
    let native = &request.tax.as_ref()?.native_basis;
    let name = &native.get(&at)?.pool;
    let pool = || native.iter().filter(|(_, basis)| basis.pool == *name);
    let shares: Decimal = pool().map(|(i, _)| request.lots[*i].quantity).sum();
    Some([0, 1, 2].map(|estimate| {
        let cost: Decimal = pool().map(|(_, basis)| basis.costs_cad[estimate]).sum();
        cost * request.lots[at].quantity / shares
    }))
}

/// The hold-back as it was before the gate moved into the rule, but at the
/// pool's average cost, kept here only to compare: a loss in US dollars at the marks or at the low-gain Canadian
/// cost, beside a lot of the symbol or of one it lists acquired near the order,
/// or of a symbol that is, or lists, a fund the rule buys.
fn held_before(request: &Request, at: usize) -> bool {
    use books::basket::{SCREENING_DAYS, near};
    let listed_with = |symbol: &str, other: &str| {
        symbol == other
            || request
                .rebalancing_rule
                .replacements
                .get(symbol)
                .is_some_and(|group| group.contains(other))
    };
    let lot = &request.lots[at];
    let market = lot.quantity * lot.price_usd;
    let low_loss = request.tax.as_ref().and_then(|tax| {
        let cost = pooled_costs(request, at)?[1];
        Some(market / tax.reference.usd_per_cad < cost)
    });
    if !(market < lot.basis_usd || low_loss == Some(true)) {
        return false;
    }
    let today = crate::gate::day(request.as_of);
    request.lots.iter().any(|other| {
        listed_with(&lot.symbol, &other.symbol)
            && near(crate::gate::day(other.acquired), today, SCREENING_DAYS)
    }) || [
        &request.rebalancing_rule.stock_fund,
        &request.rebalancing_rule.bond_fund,
    ]
    .into_iter()
    .any(|fund| listed_with(&lot.symbol, fund))
}

/// Whether lot 0 was held back before, and whether the gate holds it back.
fn lot_0_held(value: Value) -> (bool, bool) {
    let request: Request = serde_json::from_value(value.clone()).unwrap();
    (held_before(&request, 0), !rule_lots(value).contains(&0))
}

#[test]
fn the_gate_is_stricter_only_for_a_canadian_loss_at_another_cost_or_beside_its_pool() {
    // Lot 0, of AAA, is worth 4,500.2205 USD against a cost of 3,000: a gain in
    // US dollars. It is worth 5,625.275625 CAD.
    let gain = |acquired: &str| {
        let mut value = replacement_request(acquired);
        value["lots"][0]["basis_usd"] = json!("3000");
        value
    };
    // 1. A loss at the reference cost or at the high-gain cost, and not at the
    //    low-gain one. BBB, which AAA lists, was acquired five days before the order.
    //    Lot 0 is alone in its pool.
    for costs in [["5625.28", "1", "1"], ["1", "1", "5625.28"]] {
        let mut value = gain("2026-11-10");
        value["tax"] = tax(["AAA", "Q", "BBB"], costs, json!({}));
        assert_eq!(lot_0_held(value), (false, true), "{costs:?}");
    }
    // 2. A loss at the low-gain cost beside a lot of its Canadian pool acquired
    //    five days before the order, of a security AAA does not list. The pool's
    //    46 shares cost more than 125.01 CAD each.
    let mut value = gain("2026-11-10");
    value["rebalancing_rule"]["replacements"] = json!({});
    value["tax"] = tax(["P", "AAA", "P"], ["1", "5750.28", "1"], json!({}));
    assert_eq!(lot_0_held(value.clone()), (false, true));
    value["tax"] = tax(["P", "AAA", "Q"], ["1", "5625.28", "1"], json!({}));
    assert_eq!(lot_0_held(value), (false, false));
    // 3. A loss at the low-gain cost while a fund the rule buys joins its pool,
    //    with no lot acquired near the order.
    let mut value = gain("2026-01-01");
    value["tax"] = tax(
        ["P", "AAA", "BBB"],
        ["1", "5625.28", "1"],
        json!({"WORLD": "P"}),
    );
    assert_eq!(lot_0_held(value.clone()), (false, true));
    value["tax"] = tax(["P", "AAA", "BBB"], ["1", "5625.28", "1"], json!({}));
    assert_eq!(lot_0_held(value), (false, false));
}

/// An invented account: lots of five symbols at gains, at losses and at cost,
/// acquired long ago or near the order, offered or not (a lot with no price is
/// not), with or without Canadian costs and pools, and invented one-way
/// relations.
fn invented_book(rng: &mut Rng) -> Value {
    let symbols = ["AAA", "BBB", "CCC", "WORLD", "BONDS"];
    let pick = |rng: &mut Rng, from: &[&str]| {
        from[rng.between(0, from.len() as u64 - 1) as usize].to_string()
    };
    let as_of = NaiveDate::from_ymd_opt(2026, 11, 15).unwrap();
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    let prices = symbols.map(|symbol| (symbol, rng.decimal(200, 4).max(Decimal::ONE)));
    let prices = BTreeMap::from(prices);
    let mut lots = vec![];
    let mut native = serde_json::Map::new();
    for at in 0..rng.between(2, 7) as usize {
        let symbol = pick(rng, &symbols);
        let quantity = Decimal::from(rng.between(1, 50));
        let price = prices[symbol.as_str()];
        let market = quantity * price;
        let factor: Decimal = pick(rng, &["0.7", "0.999", "1", "1.001", "1.3"])
            .parse()
            .unwrap();
        let acquired = if rng.between(0, 1) == 0 {
            (as_of + chrono::Duration::days(rng.between(0, 80) as i64 - 40)).to_string()
        } else {
            "2020-01-02".to_string()
        };
        let offered = rng.between(0, 3) > 0;
        lots.push(json!({
            "symbol": symbol, "lot_id": format!("invented-{at}"),
            "quantity": quantity.to_string(),
            "price_usd": if offered { price } else { Decimal::ZERO }.to_string(),
            "basis_usd": (market * factor).round_dp(2).to_string(),
            "acquired": acquired, "holding_started": acquired, "exposure": {"US": "1"}}));
        if rng.between(0, 4) > 0 {
            let costs: Vec<String> = (0..3)
                .map(|_| {
                    let factor: Decimal = pick(rng, &["0.8", "0.999", "1.001", "1.3"])
                        .parse()
                        .unwrap();
                    (market / Decimal::new(8, 1) * factor)
                        .round_dp(2)
                        .to_string()
                })
                .collect();
            let pool = pick(rng, &[symbol.as_str(), "PA", "PB"]);
            native.insert(at.to_string(), json!({"pool": pool, "costs_cad": costs}));
        }
    }
    value["lots"] = json!(lots);
    // Every symbol is classed, as the courier's composition states it.
    for symbol in ["BBB", "CCC"] {
        value["composition"]["instruments"][symbol] = json!("Equity");
    }
    let mut replacements = serde_json::Map::new();
    for _ in 0..rng.between(0, 2) {
        replacements.insert(pick(rng, &symbols), json!([pick(rng, &symbols)]));
    }
    value["rebalancing_rule"]["replacements"] = Value::Object(replacements);
    if rng.between(0, 4) > 0 {
        let buy_pools = match rng.between(0, 3) {
            0 => json!({"WORLD": "PA"}),
            1 => json!({"BONDS": "PB", "WORLD": "AAA"}),
            _ => json!({}),
        };
        let mut context = tax(["x", "x", "x"], ["1", "1", "1"], buy_pools);
        context["native_basis"] = Value::Object(native);
        value["tax"] = context;
    }
    value
}

#[test]
fn every_lot_held_back_before_is_held_back_by_the_gate() {
    use books::basket::{SCREENING_DAYS, near};
    let mut rng = Rng(41);
    let (mut before, mut now, mut near_cost) = (0, 0, 0);
    let (mut another_cost, mut its_pool) = (0, 0);
    for case in 0..6_000 {
        let value = invented_book(&mut rng);
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        let facts = rule_request(&request).unwrap();
        let plan = rule::sheltered_plan(&facts).unwrap();
        let held = rule::screen_of(&facts, &plan)
            .held_back(&facts, facts.lots.iter(), true)
            .unwrap();
        for (at, _) in offered(&request) {
            let (was, is) = (held_before(&request, at), held.contains(&at));
            assert!(
                !was || is,
                "case {case}: lot {at} is no longer held back: {value}"
            );
            before += usize::from(was);
            now += usize::from(is);
            if was == is {
                continue;
            }
            // The gate counts a gain that one share's charges and the margin,
            // under 25 US cents here, would take; and else is stricter only
            // for a lot with a Canadian result.
            let lot = &request.lots[at];
            let market = lot.quantity * lot.price_usd;
            let least = market - d("0.25") * lot.quantity.max(Decimal::ONE);
            let tax = request.tax.as_ref();
            let basis = tax.and_then(|tax| tax.native_basis.get(&at));
            let costs = pooled_costs(&request, at);
            let near_canadian = tax.zip(costs).is_some_and(|(tax, costs)| {
                let rate = tax.reference.usd_per_cad;
                let near = |cost| (least / rate..=market / rate).contains(cost);
                costs.iter().any(near)
            });
            if (least..=market).contains(&lot.basis_usd) || near_canadian {
                near_cost += 1;
                continue;
            }
            let tax = tax.expect("a tax context");
            let basis = basis.expect("a Canadian cost");
            let costs = costs.expect("a Canadian cost");
            let canadian = market / tax.reference.usd_per_cad;
            if !(market < lot.basis_usd || canadian < costs[1]) {
                // No loss before: a loss at the reference or the high-gain cost.
                assert!(
                    canadian < costs[0] || canadian < costs[2],
                    "case {case}: lot {at}: {value}"
                );
                another_cost += 1;
                continue;
            }
            // A loss before that nothing barred: its Canadian pool does, by a
            // lot acquired near the order or by a fund the rule buys.
            let today = crate::gate::day(request.as_of);
            let pooled_lot = request.lots.iter().enumerate().any(|(i, other)| {
                near(crate::gate::day(other.acquired), today, SCREENING_DAYS)
                    && tax
                        .native_basis
                        .get(&i)
                        .is_some_and(|b| b.pool == basis.pool)
            });
            let section = &request.rebalancing_rule;
            let pooled_fund = [&section.stock_fund, &section.bond_fund]
                .into_iter()
                .any(|fund| tax.buy_pool(fund) == basis.pool);
            assert!(pooled_lot || pooled_fund, "case {case}: lot {at}: {value}");
            its_pool += 1;
        }
    }
    assert!(
        before > 1_000 && near_cost > 100 && another_cost > 100 && its_pool > 100,
        "held before {before}, now {now}: {near_cost} near a cost, {another_cost} another cost, \
         {its_pool} its pool"
    );
}

#[test]
fn the_wire_operation_replies_with_the_basket_its_totals_and_the_receipt_alone() {
    let reply = run(&request("100.45", "100", "41.1237", "31.5695")).unwrap();
    let mut keys: Vec<_> = reply.as_object().unwrap().keys().cloned().collect();
    keys.sort();
    assert_eq!(keys, ["basket", "realized", "receipt"]);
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

#[test]
fn the_two_cash_facts_are_required_and_reach_the_rule_and_the_books() {
    // Neither fact has a default.
    for fact in ["cash_needed_usd", "review"] {
        let mut value = request("100", "100", "41.1237", "31.5695");
        value.as_object_mut().unwrap().remove(fact);
        let error = run(&value).unwrap_err();
        assert!(error.contains(fact), "{error}");
    }
    // 500 is needed beyond the reserve of 100, which is all the cash there is.
    // The band's sale of stock counts toward it: the purchase is smaller, and
    // the books close with the 600 at the limit prices.
    let mut value = request("100", "100", "41.1237", "31.5695");
    let plain = proposed(value.clone()).unwrap();
    value["cash_needed_usd"] = json!("500");
    let raised = proposed(value.clone()).unwrap();
    assert_ne!(
        raised.receipt.status, "rejected",
        "{:?}",
        raised.receipt.violations
    );
    assert_eq!(raised.basket.sells, plain.basket.sells);
    let limits = |result: &Proposed| -> Decimal {
        result.basket.buys.iter().map(|b| b.limit_value_usd).sum()
    };
    assert!(limits(&raised) < limits(&plain));
    let booking = raised.receipt.booking.as_ref().unwrap();
    assert!(booking.closing_usd_at_limits >= Decimal::from(600));
    assert_eq!(booking.usable_cash_reserve_usd, Decimal::from(100));
    assert_eq!(raised.basket.measures.cash_short_usd, Decimal::ZERO);
    assert_eq!(
        raised.basket.measures.cash_raised_usd,
        booking.closing_usd_at_limits - Decimal::from(100)
    );
    // A run that is not a review sells for the cash alone, and buys nothing.
    value["review"] = json!(false);
    let cash_run = proposed(value).unwrap();
    assert_ne!(
        cash_run.receipt.status, "rejected",
        "{:?}",
        cash_run.receipt.violations
    );
    assert!(!cash_run.basket.sells.is_empty() && cash_run.basket.buys.is_empty());
    assert!(
        cash_run
            .basket
            .sells
            .iter()
            .all(|sale| sale.reason == rule::Reason::Cash)
    );
    let booking = cash_run.receipt.booking.as_ref().unwrap();
    assert!(booking.closing_usd_at_limits >= Decimal::from(600));
    // Less than one share more than the 600 is raised.
    assert!(booking.closing_usd_at_limits < Decimal::from(701));
}

#[test]
fn the_books_close_with_the_cash_the_rule_says_it_raised_or_is_short() {
    let mut rng = Rng(53);
    let (mut booked, mut raised, mut still_short, mut invested) = (0, 0, 0, 0);
    for case in 0..8_000 {
        let mut value = invented_book(&mut rng);
        let reserve = ["0", "50", "100", "100.45"][rng.between(0, 3) as usize];
        let needed = if rng.between(0, 2) == 0 {
            Decimal::ZERO
        } else {
            Decimal::new(rng.between(0, 300_000) as i64, 2)
        };
        value["rebalancing_rule"]["min_cash_reserve"] = json!(reserve);
        value["cash_needed_usd"] = json!(needed.to_string());
        value["review"] = json!(rng.between(0, 2) > 0);
        value["rebalancing_rule"]["invest_cash"] = json!(rng.between(0, 1) == 1);
        let Ok(result) = proposed(value.clone()) else {
            continue;
        };
        let Some(booking) = &result.receipt.booking else {
            continue;
        };
        booked += 1;
        assert!(
            result.receipt.violations.iter().all(|v| v.kind != "budget"),
            "case {case}: {:?}: {value}",
            result.receipt.violations
        );
        let (cash, keep) = (
            "100.45".parse::<Decimal>().unwrap(),
            reserve.parse::<Decimal>().unwrap() + needed,
        );
        let measures = &result.basket.measures;
        let closing = booking.closing_usd_at_limits;
        if measures.cash_short_usd == Decimal::ZERO {
            assert!(closing >= keep, "case {case}: {value}");
        }
        if !result.basket.buys.is_empty() {
            assert!(
                closing >= keep && booking.closing_usd_at_marks >= keep,
                "case {case}: {value}"
            );
        }
        if cash < keep {
            assert_eq!(
                measures.cash_raised_usd,
                closing - cash,
                "case {case}: {value}"
            );
            assert_eq!(
                measures.cash_short_usd,
                (keep - closing).max(Decimal::ZERO),
                "case {case}: {value}"
            );
            raised += usize::from(measures.cash_short_usd == Decimal::ZERO);
            still_short += usize::from(measures.cash_short_usd > Decimal::ZERO);
        }
        invested +=
            usize::from(measures.cash_to_stock_usd + measures.cash_to_bond_usd > Decimal::ZERO);
    }
    println!("{booked} booked, {raised} raised, {still_short} still short, {invested} invested");
    assert!(
        booked > 1_000 && raised > 200 && still_short > 200 && invested > 100,
        "{booked} booked, {raised} raised, {still_short} still short, {invested} invested"
    );
}

/// The invented account under a policy of 60 percent stock, traded above 66
/// percent to 63, beside a sheltered RRSP of WORLD, NOTES and 400 of cash that
/// last bought NOTES on 2026-09-01 and is first to sell stock.
fn with_rrsp() -> Value {
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    let section = &mut value["rebalancing_rule"];
    section["target"] = json!("0.6");
    section["band"] = json!({"lower_trigger": "0.55", "lower_destination": "0.57",
                             "upper_destination": "0.63", "upper_trigger": "0.66"});
    section["max_gain_per_excess"] = json!("0.3");
    section["min_excess_share"] = json!("0.15");
    section["sheltered"]["sell_stock_order"] = json!(["RRSP"]);
    value["sheltered"] = json!([{"account": 4, "name": "RRSP",
        "stock": {"symbol": "WORLD", "value_usd": "1500"},
        "bond": {"symbol": "NOTES", "value_usd": "2000"},
        "cash_usd": "400", "last_bought": {"stock": null, "bond": "2026-09-01"},
        "withholding_rate": "0"}]);
    let composition = &mut value["composition"];
    composition["instruments"]["NOTES"] = json!("Bond");
    composition["projection"]["allocation"] =
        json!({"equity": "0.6", "bond": "0.4", "reit": "0", "cash": "0"});
    composition["projection"]["holdings"] = json!([
        {"symbol": "AAA", "asset_class": "Equity", "value_usd": "9000"},
        {"symbol": "WORLD", "asset_class": "Equity", "value_usd": "1500"},
        {"symbol": "BONDS", "asset_class": "Bond", "value_usd": "1000"},
        {"symbol": "NOTES", "asset_class": "Bond", "value_usd": "2000"},
        {"symbol": "USD", "asset_class": "Cash", "value_usd": "500.45"}]);
    value
}

#[test]
fn the_sheltered_accounts_are_required_and_their_exchanges_reach_the_books() {
    let mut value = request("100", "100", "41.1237", "31.5695");
    value.as_object_mut().unwrap().remove("sheltered");
    let error = run(&value).unwrap_err();
    assert!(error.contains("sheltered"), "{error}");
    // Stock is 10,500 of 14,000.45. The band sells 1,679.72; the RRSP's 1,500
    // of WORLD go first, with its 400 of cash, into NOTES, and the taxable
    // account sells the other 179.72 of AAA.
    let result = proposed(with_rrsp()).unwrap();
    let basket = &result.basket;
    let exchanges: Vec<_> = basket
        .exchanges
        .iter()
        .map(|e| {
            (
                e.account,
                e.name.as_str(),
                e.stock_usd,
                e.bond_usd,
                e.cash_usd,
            )
        })
        .collect();
    let d = |text: &str| text.parse::<Decimal>().unwrap();
    assert_eq!(exchanges, [(4, "RRSP", d("-1500"), d("1900"), d("-400"))]);
    assert_eq!(basket.measures.band_usd, d("1679.72"));
    assert_eq!(basket.measures.sheltered_usd, d("-1500"));
    // The band's sales cover the 179.72: AAA is the cheapest excess, so its
    // piece is taken whole, as without a sheltered account.
    let for_band: Decimal = basket
        .sells
        .iter()
        .filter(|s| s.reason == rule::Reason::Band)
        .map(|s| s.value_usd)
        .sum();
    assert!(for_band >= d("179.72"), "{for_band}");
    // The books see the exchanges as trades of each fund and the RRSP's last
    // purchase, and the company review takes them in.
    assert_ne!(
        result.receipt.status, "rejected",
        "{:?}",
        result.receipt.violations
    );
    let request: Request = serde_json::from_value(with_rrsp()).unwrap();
    let books = verifier_request(request, basket).unwrap();
    let trades: Vec<_> = books
        .sheltered_trades
        .iter()
        .map(|t| (t.symbol.as_str(), t.delta_usd))
        .collect();
    assert_eq!(trades, [("WORLD", d("-1500")), ("NOTES", d("1900"))]);
    let acquired: Vec<_> = books
        .sheltered_acquisitions
        .iter()
        .map(|a| (a.symbol.as_str(), a.acquired.to_string()))
        .collect();
    assert_eq!(acquired, [("NOTES", "2026-09-01".to_string())]);
    // A recent loss on NOTES bars the RRSP's purchase: the RRSP exchanges
    // nothing, and the proposal names the fund and the day it frees.
    let mut value = with_rrsp();
    value["realized_trades"] =
        json!([{"symbol": "NOTES", "date": "2026-11-01", "result_usd": "-40"}]);
    let reply = run(&value).unwrap();
    assert_eq!(
        reply["basket"]["barred"],
        json!([{"symbol": "NOTES", "buyable_on": "2026-12-02"}])
    );
    assert_eq!(reply["basket"]["exchanges"], json!([]));
}

#[test]
fn a_withdrawal_reaches_the_reply_and_the_receipt_lists_it() {
    // The household needs 500 beside its reserve of 100 and has 100.45: the
    // RRSP, first in the cash order and withheld at a quarter, gives the
    // 499.55 short: a gross of 666.07, of which 166.52 is withheld. The
    // exchange first puts its WORLD and cash into NOTES; its turn then sells
    // 666.07 of NOTES, and its row carries both.
    let mut value = with_rrsp();
    value["cash_needed_usd"] = json!("500");
    value["sheltered"][0]["withholding_rate"] = json!("0.25");
    value["rebalancing_rule"]["cash_order"] = json!(["RRSP", "taxable"]);
    let reply = run(&value).unwrap();
    let wanted = json!([{"account": 4, "name": "RRSP", "gross_usd": "666.07",
                         "withheld_usd": "166.52", "net_usd": "499.55"}]);
    assert_eq!(reply["basket"]["withdrawals"], wanted);
    assert_eq!(
        reply["basket"]["exchanges"],
        json!([{"account": 4, "name": "RRSP", "stock_usd": "-1500",
                "bond_usd": "1233.93", "cash_usd": "266.07"}])
    );
    assert_eq!(
        reply["basket"]["measures"]["cash_raised_usd"],
        json!("499.55")
    );
    assert_eq!(reply["basket"]["measures"]["cash_short_usd"], json!("0"));
    let receipt = &reply["receipt"];
    assert_ne!(receipt["status"], json!("rejected"), "{receipt}");
    let mut listed = wanted.clone();
    listed[0].as_object_mut().unwrap().remove("account");
    assert_eq!(receipt["withdrawals"], listed);
}

#[test]
fn the_rule_offers_every_lot_it_may_sell_and_names_the_others() {
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    let lot = |symbol: &str, lot_id: Value, quantity: &str, price: &str| {
        json!({"symbol": symbol, "lot_id": lot_id, "quantity": quantity,
               "basis_usd": "300", "price_usd": price, "acquired": "2021-03-04",
               "holding_started": "2021-03-04", "exposure": {"US": "1"}})
    };
    let mut split = lot("AAA", json!("order-7"), "3", "100");
    split["originating_reference"] = json!(true);
    let lots = value["lots"].as_array_mut().unwrap();
    lots.extend([
        // 2, 3: twins with no broker reference.
        lot("AAA", Value::Null, "3", "100"),
        lot("AAA", Value::Null, "3", "100"),
        // 4, 5: twins split from one order.
        split.clone(),
        split,
        // 6: a symbol that is not tradable; 7: no price; 8: no class.
        lot("OLD", json!("old"), "3", "100"),
        lot("AAA", json!("unpriced"), "3", "0"),
        lot("UNCLASSED", json!("u"), "3", "100"),
        // 9: under one share; 10: a bond.
        lot("AAA", json!("half"), "0.5", "100"),
        lot("BONDS", json!("b"), "3", "100"),
    ]);
    // A lot that differs from its twin is told apart from it.
    let mut apart = lot("AAA", Value::Null, "3", "100");
    apart["basis_usd"] = json!("301");
    lots.push(apart);
    value["non_tradable"] = json!(["OLD"]);
    value["composition"]["instruments"]["OLD"] = json!("Equity");
    let request: Request = serde_json::from_value(value).unwrap();
    let offer = offered(&request);
    assert_eq!(
        offer,
        [(0, false), (1, false), (9, false), (10, true), (11, false)]
    );
    // What the courier offered differs only by the lot under one share.
    let before = offered_by_the_courier(&request);
    assert_eq!(before, [(0, false), (1, false), (10, true), (11, false)]);
    // Every lot not offered is another acquisition, so its security is not
    // exited.
    let facts = rule_request(&request).unwrap();
    let others: Vec<_> = (facts.other_acquisitions.iter())
        .map(|a| a.symbol.as_str())
        .collect();
    assert_eq!(
        others,
        ["AAA", "AAA", "AAA", "AAA", "OLD", "AAA", "UNCLASSED"]
    );
}

/// The lots the courier offered before the rule chose them (`sellable_lots` of
/// the planner's `rule.py`), kept here only to compare: every lot except one of
/// a symbol not tradable, one of less than one share,
/// one with no price above zero, one whose symbol is not classed as stock, REIT
/// or bond, and one with no broker lot reference, or a reference shared by the
/// lots split from one order, that has an identical twin.
fn offered_by_the_courier(request: &Request) -> Vec<(usize, bool)> {
    let key = |lot: &verify::Lot| {
        format!(
            "{} {:?} {} {} {} {}",
            lot.symbol,
            lot.lot_id,
            lot.acquired,
            lot.holding_started,
            lot.quantity.normalize(),
            lot.basis_usd.normalize()
        )
    };
    let mut twins = BTreeMap::<String, usize>::new();
    for lot in &request.lots {
        *twins.entry(key(lot)).or_default() += 1;
    }
    let mut rows = vec![];
    for (i, lot) in request.lots.iter().enumerate() {
        let class = request.composition.asset_class(&lot.symbol);
        if request.non_tradable.contains(&lot.symbol)
            || lot.quantity < Decimal::ONE
            || lot.price_usd <= Decimal::ZERO
            || !matches!(
                class,
                Some(AssetClass::Equity | AssetClass::Reit | AssetClass::Bond)
            )
        {
            continue;
        }
        if (lot.lot_id.is_none() || lot.originating_reference) && twins[&key(lot)] > 1 {
            continue;
        }
        rows.push((i, class == Some(AssetClass::Bond)));
    }
    rows
}

/// The recent losses as the courier derived them before the rule did: for each
/// realized trade at a loss, its day under its symbol, in the trades' order.
fn losses_by_the_courier(value: &Value) -> BTreeMap<String, Vec<NaiveDate>> {
    let mut losses = BTreeMap::<String, Vec<NaiveDate>>::new();
    for trade in value["realized_trades"].as_array().unwrap() {
        let result: Decimal = trade["result_usd"].as_str().unwrap().parse().unwrap();
        if result < Decimal::ZERO {
            let day = trade["date"].as_str().unwrap().parse().unwrap();
            let symbol = trade["symbol"].as_str().unwrap().to_string();
            losses.entry(symbol).or_default().push(day);
        }
    }
    losses
}

/// `propose`'s reply when the courier chose the lots and derived the recent
/// losses: the rule's view with the courier's offer and losses, then the
/// books; and the totals the courier summed from the basket's sales.
fn proposed_as_before(value: &Value) -> Result<(Value, [Decimal; 2]), String> {
    let request: Request = serde_json::from_value(value.clone()).unwrap();
    let mut facts = offering(&request, &offered_by_the_courier(&request)).unwrap();
    facts.recent_losses = losses_by_the_courier(value);
    let basket = rule::propose(facts)?;
    let receipt = verify::finalize(verifier_request(request, &basket)?)?;
    let gain = |sale: &rule::Sale| sale.gain_usd;
    let totals = [
        basket
            .sells
            .iter()
            .map(|s| (-gain(s)).max(Decimal::ZERO))
            .sum(),
        basket
            .sells
            .iter()
            .map(|s| gain(s).max(Decimal::ZERO))
            .sum(),
    ];
    let reply = json!({"basket": basket, "receipt": receipt});
    Ok((reply, totals))
}

/// Realized trades of the invented symbols, at gains, at losses and at none,
/// near the order or long before it.
fn realized_trades(rng: &mut Rng) -> Value {
    let symbols = ["AAA", "BBB", "CCC", "WORLD", "BONDS", "NOTES"];
    let as_of = NaiveDate::from_ymd_opt(2026, 11, 15).unwrap();
    let trades: Vec<Value> = (0..rng.between(0, 4))
        .map(|_| {
            let day = as_of - chrono::Duration::days(rng.between(0, 90) as i64);
            let result = ["-120.5", "-0.01", "0", "0.01", "75"][rng.between(0, 4) as usize];
            json!({"symbol": symbols[rng.between(0, 5) as usize], "date": day.to_string(),
                   "result_usd": result})
        })
        .collect();
    json!(trades)
}

/// `invented_book` with lots the courier and the rule leave out: a lot with no
/// broker reference beside its twin, one of two split from one order, a lot of
/// a symbol not tradable, one with no price and one of a symbol with no class.
fn with_lots_left_out(rng: &mut Rng) -> Value {
    let mut value = invented_book(rng);
    let lots = value["lots"].as_array_mut().unwrap();
    let n = lots.len();
    for at in 0..n {
        match rng.between(0, 9) {
            0 => {
                lots[at]["lot_id"] = Value::Null;
                let twin = lots[at].clone();
                lots.push(twin);
            }
            1 => {
                lots[at]["originating_reference"] = json!(true);
                let twin = lots[at].clone();
                lots.push(twin);
            }
            2 => lots[at]["lot_id"] = Value::Null,
            3 => lots[at]["price_usd"] = json!("0"),
            4 => lots[at]["symbol"] = json!("UNCLASSED"),
            _ => {}
        }
    }
    if rng.between(0, 2) == 0 {
        value["non_tradable"] = json!(["CCC"]);
    }
    value
}

#[test]
fn for_lots_of_whole_shares_propose_answers_as_when_the_courier_chose_them() {
    let mut fixtures = vec![
        request("100.45", "100", "41.1237", "31.5695"),
        request("100", "100", "41.1237", "31.5695"),
        with_rrsp(),
    ];
    let mut needing = request("100", "100", "41.1237", "31.5695");
    needing["cash_needed_usd"] = json!("500");
    fixtures.push(needing.clone());
    needing["review"] = json!(false);
    fixtures.push(needing);
    let mut withdrawing = with_rrsp();
    withdrawing["cash_needed_usd"] = json!("500");
    withdrawing["sheltered"][0]["withholding_rate"] = json!("0.25");
    withdrawing["rebalancing_rule"]["cash_order"] = json!(["RRSP", "taxable"]);
    fixtures.push(withdrawing);
    for acquired in ["2026-11-10", "2026-10-14", "2026-12-17", "2026-01-01"] {
        let mut value = replacement_request(acquired);
        fixtures.push(value.clone());
        value["lots"][0]["basis_usd"] = json!("3000");
        for (pools, costs) in [
            (["AAA", "AAA", "BBB"], ["1", "5625.28", "1"]),
            (["P", "AAA", "P"], ["5625.28", "1", "1"]),
        ] {
            value["tax"] = tax(pools, costs, json!({"WORLD": "P"}));
            fixtures.push(value.clone());
        }
    }
    let named = fixtures.len();
    let (mut rng, mut other, mut trades) = (Rng(41), Rng(53), Rng(59));
    for _ in 0..2_000 {
        fixtures.push(invented_book(&mut rng));
        fixtures.push(with_lots_left_out(&mut other));
    }
    for value in &mut fixtures[named..] {
        value["realized_trades"] = realized_trades(&mut trades);
    }
    let (mut answered, mut left_out, mut losses, mut harvested) = (0, 0, 0, 0);
    for (case, value) in fixtures.iter().enumerate() {
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        assert!(request.lots.iter().all(|lot| lot.quantity >= Decimal::ONE));
        let before = proposed_as_before(value);
        let now = proposed(value.clone());
        let (before, now) = match (before, now) {
            (Err(before), Err(now)) => {
                assert_eq!(before, now, "case {case}: {value}");
                continue;
            }
            (Ok(before), Ok(now)) => (before, now),
            (before, now) => panic!("case {case}: {:?} {:?}: {value}", before.err(), now.err()),
        };
        let (reply, [lost, gained]) = before;
        let totals = [now.realized.losses_usd, now.realized.gains_usd];
        assert_eq!([lost, gained], totals, "case {case}: {value}");
        let mut now = serde_json::to_value(now).unwrap();
        now.as_object_mut().unwrap().remove("realized");
        assert_eq!(reply, now, "case {case}: {value}");
        answered += 1;
        left_out += usize::from(offered(&request).len() < request.lots.len());
        losses += usize::from(!recent_losses(&request).is_empty());
        harvested += usize::from(lost > Decimal::ZERO);
    }
    println!(
        "{} requests ({named} named), {answered} answered: {left_out} leaving lots out, \
         {losses} with recent losses, {harvested} harvesting losses",
        fixtures.len()
    );
    assert!(
        answered > 1_000 && left_out > 500 && losses > 300 && harvested > 100,
        "{answered} {left_out} {losses} {harvested}"
    );
}

#[test]
fn the_recent_losses_are_the_realized_trades_at_a_loss() {
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    value["realized_trades"] = json!([
        {"symbol": "AAA", "date": "2026-11-03", "result_usd": "-1"},
        {"symbol": "WORLD", "date": "2026-11-02", "result_usd": "0"},
        {"symbol": "AAA", "date": "2026-10-01", "result_usd": "-2"},
        {"symbol": "WORLD", "date": "2026-11-04", "result_usd": "3"},
        {"symbol": "BBB", "date": "2026-11-05", "result_usd": "-0.01"}]);
    let request: Request = serde_json::from_value(value.clone()).unwrap();
    let day = |text: &str| text.parse::<NaiveDate>().unwrap();
    assert_eq!(
        recent_losses(&request),
        BTreeMap::from([
            (
                "AAA".to_string(),
                vec![day("2026-11-03"), day("2026-10-01")]
            ),
            ("BBB".to_string(), vec![day("2026-11-05")]),
        ])
    );
    // A gain or a result of nothing on a fund does not bar it.
    assert!(barred(value.clone()).is_empty());
    value["realized_trades"][1]["result_usd"] = json!("-0.01");
    assert_eq!(barred(value), [("WORLD".into(), "2026-12-03".into())]);
}

#[test]
fn the_reply_totals_the_gains_and_the_losses_of_the_sales() {
    // Cash for 8,000 sells lot 1 at a loss, the closer to its cost, then
    // some of lot 0 at a gain.
    let mut value = request("100.45", "100", "41.1237", "31.5695");
    value["lots"][1]["basis_usd"] = json!("4600");
    value["cash_needed_usd"] = json!("8000");
    value["review"] = json!(false);
    let result = proposed(value).unwrap();
    let gains: Vec<Decimal> = result.basket.sells.iter().map(|s| s.gain_usd).collect();
    assert!(
        gains.iter().any(|g| *g > Decimal::ZERO) && gains.iter().any(|g| *g < Decimal::ZERO),
        "{gains:?}"
    );
    let total =
        |sign: Decimal| -> Decimal { gains.iter().map(|g| (sign * g).max(Decimal::ZERO)).sum() };
    assert_eq!(
        result.realized,
        Realized {
            gains_usd: total(Decimal::ONE),
            losses_usd: total(Decimal::NEGATIVE_ONE),
        }
    );
}

#[test]
fn a_company_no_lot_can_move_is_a_note_and_the_basket_stands() {
    // The stock's lots may not be sold, so its company stays far above the limit.
    let mut value = request("20000", "100", "41.1237", "31.5695");
    value["composition"]["max_company_drift_weight"] = json!("0.01");
    value["rebalancing_rule"]["invest_cash"] = json!(true);
    value["non_tradable"] = json!(["AAA"]);
    let result = proposed(value.clone()).unwrap();
    assert!(!result.basket.buys.is_empty());
    assert!(!result.basket.outside_company_limit.is_empty());
    let receipt = &result.receipt;
    assert!(receipt.violations.is_empty(), "{:?}", receipt.violations);
    assert_ne!(receipt.status, "rejected");
    let review = receipt.composition.as_ref().unwrap();
    assert!(!review.within_band);
    assert_eq!(receipt.notes.len(), 1);
    for company in &review.violations {
        assert!(receipt.notes[0].contains(company), "{:?}", receipt.notes);
    }
    // Of those the rule does not name, one held too much of still refuses the
    // basket, and one held too little of is a note.
    let request: Request = serde_json::from_value(value).unwrap();
    let mut basket = result.basket;
    basket.outside_company_limit.clear();
    let receipt = verify::finalize(verifier_request(request, &basket).unwrap()).unwrap();
    let review = receipt.composition.as_ref().unwrap();
    let of = |much: bool| {
        let names = review.violations.iter();
        let names =
            names.filter(|name| (review.fixed_target_drift_usd[*name] > Decimal::ZERO) == much);
        names.cloned().collect::<Vec<_>>().join(", ")
    };
    assert!(!of(true).is_empty() && !of(false).is_empty());
    assert_eq!(receipt.violations.len(), 1);
    assert_eq!(receipt.violations[0].kind, "company_band");
    assert!(
        receipt.violations[0]
            .message
            .ends_with(&format!(": {}", of(true)))
    );
    assert_eq!(
        receipt.notes,
        [format!(
            "Held less of than the company limit allows: {}",
            of(false)
        )]
    );
}

#[test]
fn a_lot_is_judged_on_what_its_canadian_pool_cost_as_the_books_release_it() {
    // Lots 0 and 1 are one pool, worth 125.01 CAD a share. Lot 0 cost less than
    // that, and lot 1 so much more that their average is above it. BBB, which AAA
    // lists, was acquired five days before the order. Money is needed.
    let judged = |costs: [&str; 2]| {
        let mut value = replacement_request("2026-11-10");
        value["lots"][0]["basis_usd"] = json!("3000");
        value["review"] = json!(false);
        value["cash_needed_usd"] = json!("500");
        value["composition"]["instruments"]["BBB"] = json!("Equity");
        value["composition"]["projection"]["book"]["direct"]["BBB"] = json!("co:BBB");
        value["tax"] = tax(["AAA", "AAA", "BBB"], [costs[0]; 3], json!({}));
        value["tax"]["native_basis"]["1"]["costs_cad"] = json!(vec![costs[1]; 3]);
        proposed(value).unwrap()
    };
    let sells = |p: &Proposed| p.basket.sells.iter().any(|sale| sale.symbol == "AAA");
    let dear = judged(["4500", "9000"]);
    assert!(
        dear.receipt.violations.is_empty(),
        "{:?}",
        dear.receipt.violations
    );
    assert!(!sells(&dear));
    // A lot that cost more than it is worth is sold when its pool did not.
    let cheap = judged(["5800", "4500"]);
    assert!(
        cheap.receipt.violations.is_empty(),
        "{:?}",
        cheap.receipt.violations
    );
    assert!(sells(&cheap));
}

#[test]
fn outside_a_review_a_company_past_the_limit_is_a_note() {
    let mut value = request("20000", "100", "41.1237", "31.5695");
    value["composition"]["max_company_drift_weight"] = json!("0.01");
    value["cash_needed_usd"] = json!("500");
    value["review"] = json!(false);
    let result = proposed(value).unwrap();
    // The rule did not look, and so names none.
    assert!(result.basket.outside_company_limit.is_empty());
    let receipt = &result.receipt;
    assert!(receipt.violations.is_empty(), "{:?}", receipt.violations);
    let review = receipt.composition.as_ref().unwrap();
    assert!(!review.violations.is_empty());
    assert_eq!(receipt.notes.len(), 1);
    assert!(receipt.notes[0].starts_with("Companies were not reviewed in this run."));
    for company in &review.violations {
        assert!(receipt.notes[0].contains(company), "{:?}", receipt.notes);
    }
}

#[test]
fn a_lot_with_an_identical_twin_is_not_offered_whatever_reference_they_share() {
    let of = |twin: Value| {
        let mut value = request("100.45", "100", "41.1237", "31.5695");
        let mut other = value["lots"][0].clone();
        for (key, stated) in twin.as_object().unwrap() {
            other[key] = stated.clone();
        }
        value["lots"].as_array_mut().unwrap().push(other);
        let request: Request = serde_json::from_value(value).unwrap();
        offered(&request)
            .iter()
            .map(|(at, _)| *at)
            .collect::<Vec<_>>()
    };
    // One of an order split in two, that carries the reference of the first lot.
    assert_eq!(of(json!({"originating_reference": true})), [1]);
    // At another cost, or with a reference of its own, it is told apart.
    assert_eq!(
        of(json!({"originating_reference": true, "basis_usd": "2999"})),
        [0, 1, 2]
    );
    assert_eq!(of(json!({"lot_id": "invented-2"})), [0, 1, 2]);
}

#[test]
fn part_of_a_share_is_sold_only_when_every_lot_of_the_symbol_is_sold() {
    let mut rng = Rng(67);
    let (mut exits, mut whole_beside_a_part) = (0, 0);
    for case in 0..3_000 {
        let mut value = with_lots_left_out(&mut rng);
        for lot in value["lots"].as_array_mut().unwrap() {
            if rng.between(0, 1) == 0 {
                let held: Decimal = lot["quantity"].as_str().unwrap().parse().unwrap();
                lot["quantity"] = json!((held * Decimal::new(637, 3)).to_string());
            }
        }
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        let Ok(proposal) = proposed(value.clone()) else {
            continue;
        };
        let mut sold = BTreeMap::new();
        for sale in &proposal.basket.sells {
            assert_eq!(sale.symbol, request.lots[sale.lot].symbol, "case {case}");
            assert!(sale.shares > Decimal::ZERO && sale.shares <= request.lots[sale.lot].quantity);
            assert!(sold.insert(sale.lot, sale.shares).is_none(), "case {case}");
        }
        for sale in &proposal.basket.sells {
            let mut position =
                (request.lots.iter().enumerate()).filter(|(_, lot)| lot.symbol == sale.symbol);
            let exit = position.all(|(at, lot)| sold.get(&at) == Some(&lot.quantity));
            assert!(
                sale.shares.fract().is_zero() || exit,
                "case {case}: {value}"
            );
            exits += usize::from(!sale.shares.fract().is_zero());
            whole_beside_a_part +=
                usize::from(!exit && !request.lots[sale.lot].quantity.fract().is_zero());
        }
    }
    assert!(
        exits > 50 && whole_beside_a_part > 50,
        "{exits} {whole_beside_a_part}"
    );
}
