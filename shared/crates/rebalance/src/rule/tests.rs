use super::*;
use books::broker_cash as cash;
use rust_decimal::prelude::ToPrimitive;
use serde_json::{Value, json};

pub(crate) fn d(text: &str) -> Decimal {
    text.parse().unwrap()
}

/// An invented world: the benchmark WORLD holds companies a, b and c at 50, 30
/// and 20 percent; EAST holds only c; AAA is company a held directly.
fn request(holdings: Value, lots: Value) -> Value {
    json!({
        "schema_version": 1,
        "as_of": "2026-06-30",
        "projection": {
            "schema_version": 1,
            "composition_id": "a".repeat(64),
            "book": {
                "funds": {
                    "WORLD": {"co:a": "0.5", "co:b": "0.3", "co:c": "0.2"},
                    "EAST": {"co:c": "1"}
                },
                "direct": {"AAA": "co:a"}
            },
            "target_fund": "WORLD",
            "allocation": {"equity": "0.8", "bond": "0.2", "reit": "0", "cash": "0"},
            "holdings": holdings
        },
        "lots": lots,
        "other_acquisitions": [],
        "recent_losses": {},
        "non_tradable": [],
        "sheltered": [],
        "rebalancing_rule": {
            "schema_version": 1, "target": "0.8",
            "band": {"lower_trigger": "0.78", "lower_destination": "0.79",
                     "upper_destination": "0.81", "upper_trigger": "0.82"},
            "review_months": [6, 12],
            "min_cash_reserve": "0",
            "stock_fund": "WORLD", "bond_fund": "BONDS",
            "fees": {"commission_per_share": "0", "min_commission": "0", "spread_rate": "0", "limit_buffer": "0.02"},
            "max_gain_per_excess": "0.25", "min_excess_share": "0.10",
            "trading_cost": "0.001", "min_order_usd": "0",
            "invest_cash": false,
            "sheltered": {"buy_stock_order": [], "sell_stock_order": []},
            "cash_order": ["taxable"],
            "replacements": {}
        },
        "stock_buy": {"mark": "50"},
        "bond_buy": {"mark": "25"},
        "cash_usd": "1000",
        "cash_needed_usd": "0",
        "review": true
    })
}

fn run(value: Value) -> Basket {
    propose(serde_json::from_value(value).unwrap()).unwrap()
}

fn holdings(rows: &[(&str, &str, &str)]) -> Value {
    rows.iter()
        .map(|(symbol, class, value)| json!({"symbol": symbol, "asset_class": class, "value_usd": value}))
        .collect()
}

fn lot(lot: usize, symbol: &str, quantity: &str, price: &str, basis: &str) -> Value {
    json!({"lot": lot, "symbol": symbol, "quantity": quantity, "price_usd": price, "basis_usd": basis,
           "holding_started": "2020-01-02", "acquired": "2020-01-02", "canadian_needs": 0})
}

fn sold(basket: &Basket) -> Vec<(usize, Decimal, Reason)> {
    basket
        .sells
        .iter()
        .map(|s| (s.lot, s.shares, s.reason))
        .collect()
}

#[test]
fn a_household_on_target_inside_the_band_trades_nothing() {
    let basket = run(request(
        holdings(&[("WORLD", "Equity", "8000"), ("BONDS", "Bond", "2000")]),
        json!([lot(0, "WORLD", "160", "50", "6000")]),
    ));
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(basket.measures.drift_before_usd, Decimal::ZERO);
}

#[test]
fn with_nothing_to_sell_a_fraction_of_a_cent_of_cash_is_no_shortfall() {
    // 100.004 is booked as 100.00, which the reserve of 100 asks for: no trade,
    // no refusal.
    let mut value = request(
        holdings(&[("WORLD", "Equity", "8000"), ("BONDS", "Bond", "2000")]),
        json!([lot(0, "WORLD", "160", "50", "6000")]),
    );
    value["cash_usd"] = json!("100.004");
    value["rebalancing_rule"]["min_cash_reserve"] = json!("100");
    let basket = run(value.clone());
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(basket.measures.estimated_fees_usd, Decimal::ZERO);
    // The rule reads both in whole cents, the reserve rounded up: of 100.004 it
    // asks for 100.01, and a share raises the cent.
    value["rebalancing_rule"]["min_cash_reserve"] = json!("100.004");
    assert_eq!(sold(&run(value)), [(0, d("1"), Reason::Cash)]);
}

#[test]
fn above_the_band_the_holding_above_target_is_sold_closest_to_cost_first() {
    // Stock is 90% of 10,000; the destination is 8,100, so 900 goes to bonds.
    // Company c is 4,000 above its target, all of it in EAST.
    let basket = run(request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([
            lot(0, "EAST", "30", "100", "2900"),
            lot(1, "EAST", "20", "100", "2000"),
            lot(2, "WORLD", "80", "50", "1000"),
        ]),
    ));
    // The lot at cost goes first and whole, because its excess is cheap; then
    // the lot with a 3% gain. The benchmark fund itself is never sold.
    assert_eq!(
        sold(&basket),
        [(1, d("20"), Reason::Band), (0, d("30"), Reason::Excess)]
    );
    assert_eq!(
        basket.buys[0],
        Purchase {
            symbol: "BONDS".into(),
            shares: d("36"),
            mark: d("25"),
            limit: d("25.50"),
            mark_value_usd: d("900"),
            limit_value_usd: d("918.00"),
            commission_usd: Decimal::ZERO,
            spread_usd: Decimal::ZERO,
        }
    );
    assert_eq!(
        (basket.buys[1].symbol.as_str(), basket.buys[1].shares),
        ("WORLD", d("82"))
    );
    assert_eq!(basket.measures.drift_before_usd, d("4000"));
    assert_eq!(basket.measures.drift_after_usd, Decimal::ZERO);
    assert_eq!(basket.measures.stock_after_usd, d("8100"));
    assert_eq!(basket.measures.band_shortfall_usd, Decimal::ZERO);
}

#[test]
fn excess_that_costs_more_than_the_price_is_kept_once_the_band_is_met() {
    let basket = run(request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([
            lot(0, "EAST", "30", "100", "1500"),
            lot(1, "EAST", "20", "100", "2000")
        ]),
    ));
    // Lot 0 carries 50 cents of gain a dollar: 0.501 / 0.8 is above the price.
    assert_eq!(sold(&basket), [(1, d("20"), Reason::Band)]);
    assert!(basket.measures.drift_after_usd > Decimal::ZERO);
}

#[test]
fn the_band_takes_only_what_it_needs_from_a_lot_that_is_not_cheap() {
    let basket = run(request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([lot(0, "EAST", "50", "100", "2500")]),
    ));
    assert_eq!(sold(&basket), [(0, d("9"), Reason::Band)]);
    assert_eq!(basket.buys.len(), 1);
}

#[test]
fn with_no_excess_on_offer_the_band_sells_the_lot_closest_to_cost() {
    // Only the benchmark fund is on offer, and it removes no excess.
    let basket = run(request(
        holdings(&[("WORLD", "Equity", "9000"), ("BONDS", "Bond", "1000")]),
        json!([
            lot(0, "WORLD", "100", "50", "2000"),
            lot(1, "WORLD", "80", "50", "3900")
        ]),
    ));
    assert_eq!(sold(&basket), [(1, d("18"), Reason::Band)]);
}

#[test]
fn an_excess_sale_below_the_minimum_is_left_out() {
    let inside = |minimum: &str| {
        let mut value = request(
            holdings(&[
                ("WORLD", "Equity", "6000"),
                ("EAST", "Equity", "2000"),
                ("BONDS", "Bond", "2000"),
            ]),
            json!([lot(0, "EAST", "20", "100", "2000")]),
        );
        value["rebalancing_rule"]["min_order_usd"] = json!(minimum);
        run(value)
    };
    assert_eq!(sold(&inside("1000")), [(0, d("20"), Reason::Excess)]);
    let small = inside("2500");
    assert!(small.sells.is_empty() && small.buys.is_empty());
    assert_eq!(small.below_minimum, ["EAST"]);
}

#[test]
fn a_direct_stock_is_sold_lot_by_lot_until_its_company_is_on_target() {
    // Company a: 2,000 direct plus 3,000 through WORLD against a target of 4,000.
    let ask = |basis: &str| {
        sold(&run(request(
            holdings(&[
                ("WORLD", "Equity", "6000"),
                ("AAA", "Equity", "2000"),
                ("BONDS", "Bond", "2000"),
            ]),
            json!([
                lot(0, "AAA", "12", "100", basis),
                lot(1, "AAA", "8", "100", "800")
            ]),
        )))
    };
    // Half of each dollar sold is excess, because the benchmark bought back is
    // half company a: all twenty shares remove the 1,000. The lot at cost goes
    // first, and the other when its gain is within the price.
    let excess = |at, shares| (at, d(shares), Reason::Excess);
    assert_eq!(ask("1080"), [excess(1, "8"), excess(0, "12")]);
    assert_eq!(ask("900"), [excess(1, "8")]);
}

#[test]
fn a_stock_waits_for_the_long_term_rate_and_a_fund_does_not() {
    // One holding of 1,000 beside 7,000 of the benchmark, in two lots at cost.
    // A lot held since July 1, 2025 is long-term from July 2, 2026, after the June 30 as-of date.
    let held = |symbol: &str, recent: &str| {
        let mut lots = json!([
            lot(0, symbol, "5", "100", "500"),
            lot(1, symbol, "5", "100", "500")
        ]);
        lots[1]["holding_started"] = json!(recent);
        run(request(
            holdings(&[
                ("WORLD", "Equity", "7000"),
                (symbol, "Equity", "1000"),
                ("BONDS", "Bond", "2000"),
            ]),
            lots,
        ))
    };
    // The stock is held back whole while its last gain lot turns long-term this year.
    let waits = held("AAA", "2025-07-01");
    assert!(waits.sells.is_empty());
    let long_term_on = "2026-07-02".parse().unwrap();
    assert_eq!(
        waits.held_back,
        [HeldBack {
            symbol: "AAA".into(),
            long_term_on
        }]
    );
    // When that lot turns long-term next year only the long-term lot is sold.
    let partly = held("AAA", "2026-01-15");
    assert_eq!(sold(&partly), [(0, d("5"), Reason::Excess)]);
    assert!(partly.held_back.is_empty());
    // A lot at a loss does not wait.
    let mut loss = request(
        holdings(&[
            ("WORLD", "Equity", "7000"),
            ("AAA", "Equity", "1000"),
            ("BONDS", "Bond", "2000"),
        ]),
        json!([lot(0, "AAA", "5", "100", "510")]),
    );
    loss["lots"][0]["holding_started"] = json!("2026-06-01");
    assert_eq!(sold(&run(loss)), [(0, d("5"), Reason::Excess)]);
    // A fund's lots are sold whatever their age.
    assert_eq!(sold(&held("EAST", "2026-06-01")).len(), 2);
}

#[test]
fn a_company_above_the_limit_is_sold_down_whatever_the_gain() {
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "5000"),
            ("AAA", "Equity", "3000"),
            ("BONDS", "Bond", "2000"),
        ]),
        json!([lot(0, "AAA", "30", "100", "600")]),
    );
    // Company a is 1,500 above target. Without a limit the 80% gain keeps it.
    assert!(run(value.clone()).sells.is_empty());
    // With a limit of 10% of the household, 500 of excess must go; each dollar
    // sold removes 50 cents, so ten shares.
    value["max_company_drift_weight"] = json!("0.10");
    let basket = run(value);
    assert_eq!(sold(&basket), [(0, d("10"), Reason::CompanyLimit)]);
    assert_eq!(
        basket.measures.largest_excess_after,
        Some(Excess {
            company: "co:a".into(),
            usd: d("1000")
        })
    );
}

#[test]
fn a_company_below_the_limit_is_raised_by_selling_what_holds_least_of_it() {
    // Stock is at its 80%. Company b is held only through WORLD: 600 against a
    // target of 2,400. Company c is 1,800 above target and company a on target.
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "2000"),
            ("EAST", "Equity", "3000"),
            ("AAA", "Equity", "3000"),
            ("BONDS", "Bond", "2000"),
        ]),
        json!([
            lot(0, "EAST", "30", "100", "3000"),
            lot(1, "AAA", "30", "100", "600")
        ]),
    );
    value["max_company_drift_weight"] = json!("0.10");
    value["rebalancing_rule"]["max_gain_per_excess"] = json!("0");
    let basket = run(value);
    // No sale is within the price. Each dollar moved into WORLD adds 30 cents of
    // b: 27 shares of EAST, the cheaper lot, bring b to 990 below. That leaves a
    // 1,350 above, and seven shares of AAA bring it to the limit of 1,000.
    assert_eq!(
        sold(&basket),
        [
            (0, d("27"), Reason::CompanyLimit),
            (1, d("7"), Reason::CompanyLimit)
        ]
    );
    assert!(basket.outside_company_limit.is_empty());
}

#[test]
fn a_lot_sold_in_two_steps_is_one_row() {
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "5000"),
            ("AAA", "Equity", "4000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([lot(0, "AAA", "40", "100", "1000")]),
    );
    value["max_company_drift_weight"] = json!("0.10");
    // The band sells nine shares for bonds. Company a is then 1,600 above its
    // part of the 8,000, and twelve more bring it to the limit of 1,000.
    assert_eq!(sold(&run(value)), [(0, d("21"), Reason::Band)]);
}

#[test]
fn below_the_band_bonds_closest_to_cost_buy_the_benchmark_fund() {
    let bond = |at: usize, basis: &str| {
        let mut row = lot(at, "BONDS", "60", "25", basis);
        row["bond"] = json!(true);
        row
    };
    let basket = run(request(
        holdings(&[("WORLD", "Equity", "7000"), ("BONDS", "Bond", "3000")]),
        json!([bond(0, "1400"), bond(1, "1425")]),
    ));
    // Stock is 70%; the destination is 7,900, so 900 of bonds are sold.
    assert_eq!(sold(&basket), [(1, d("36"), Reason::Band)]);
    assert_eq!(
        (basket.buys[0].symbol.as_str(), basket.buys[0].shares),
        ("WORLD", d("18"))
    );
    assert_eq!(basket.measures.stock_after_usd, d("7900"));
}

#[test]
fn a_sale_that_leaves_only_parts_of_a_share_exits_the_security() {
    let value = request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([
            lot(0, "EAST", "30.75", "100", "3075"),
            lot(1, "EAST", "0.5", "100", "50")
        ]),
    );
    // The band sells nine shares and the excess the other whole shares of EAST,
    // so every lot of it goes in full: lot 0's part of a share, and lot 1,
    // under one share.
    assert_eq!(
        sold(&run(value.clone())),
        [(0, d("30.75"), Reason::Band), (1, d("0.5"), Reason::Excess)]
    );
    // With a lot of EAST that is not offered, EAST cannot be exited: shares
    // are whole and never more than the lot holds.
    let mut kept = value;
    kept["other_acquisitions"] =
        json!([{"symbol": "EAST", "pool": null, "acquired": "2020-01-02"}]);
    assert_eq!(sold(&run(kept)), [(0, d("30"), Reason::Band)]);
}

#[test]
fn purchases_fit_the_proceeds_at_their_limit_prices() {
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([lot(0, "EAST", "50", "100", "5000")]),
    );
    value["rebalancing_rule"]["min_cash_reserve"] = json!("1000");
    value["rebalancing_rule"]["fees"] = json!({"commission_per_share": "0.01", "min_commission": "1", "spread_rate": "0.001", "limit_buffer": "0.02"});
    let basket = run(value);
    let limit: Decimal = basket.buys.iter().map(|b| b.limit_value_usd).sum();
    // Fees: 6.00 on the 5,000 sold, 1.90 on 900 of bonds and 4.95 on 3,950 of stock.
    assert_eq!(basket.measures.estimated_fees_usd, d("12.850"));
    assert!(limit + basket.measures.estimated_fees_usd <= basket.measures.sold_usd);
    assert_eq!(
        (basket.buys[0].shares, basket.buys[1].shares),
        (d("36"), d("79"))
    );
}

#[test]
fn malformed_requests_are_refused() {
    let good = || {
        request(
            holdings(&[("WORLD", "Equity", "8000"), ("BONDS", "Bond", "2000")]),
            json!([]),
        )
    };
    let refuse = |change: &dyn Fn(&mut Value)| {
        let mut value = good();
        change(&mut value);
        serde_json::from_value::<Request>(value)
            .map_err(|e| e.to_string())
            .and_then(propose)
            .is_err()
    };
    assert!(refuse(&|v| v["schema_version"] = json!(2)));
    assert!(refuse(
        &|v| v["rebalancing_rule"]["band"]["upper_destination"] = json!("0.9")
    ));
    assert!(refuse(
        &|v| v["rebalancing_rule"]["min_excess_share"] = json!("0")
    ));
    // A band bound is a whole number of millionths.
    assert!(refuse(
        &|v| v["rebalancing_rule"]["band"]["lower_trigger"] = json!("0.7800001")
    ));
    assert!(refuse(
        &|v| v["rebalancing_rule"]["band"]["upper_trigger"] = json!("0.8200005")
    ));
    assert!(refuse(&|v| v["stock_buy"]["mark"] = json!("0")));
    assert!(refuse(
        &|v| v["rebalancing_rule"]["stock_fund"] = json!("NOWHERE")
    ));
    assert!(refuse(
        &|v| v["lots"] = json!([lot(0, "WORLD", "0", "50", "0")])
    ));
    assert!(refuse(&|v| v["unknown"] = json!(1)));
    assert!(refuse(&|v| v["rebalancing_rule"]["unknown"] = json!(1)));
    assert!(refuse(&|v| {
        v["rebalancing_rule"]
            .as_object_mut()
            .unwrap()
            .remove("trading_cost");
    }));
    // The mandate and the section state one target and one benchmark fund.
    assert!(refuse(&|v| v["rebalancing_rule"]["target"] = json!("0.81")));
    assert!(refuse(
        &|v| v["rebalancing_rule"]["stock_fund"] = json!("EAST")
    ));
    // An order names only a sheltered account the request states.
    assert!(refuse(
        &|v| v["rebalancing_rule"]["sheltered"]["buy_stock_order"] = json!(["IRA"])
    ));
    // Spare cash is invested toward a target in whole millionths.
    assert!(!refuse(
        &|v| v["rebalancing_rule"]["invest_cash"] = json!(true)
    ));
    let odd_target = |invest: bool| {
        refuse(&|v| {
            v["rebalancing_rule"]["invest_cash"] = json!(invest);
            v["rebalancing_rule"]["target"] = json!("0.8000001");
            v["projection"]["allocation"] =
                json!({"equity": "0.8000001", "bond": "0.1999999", "reit": "0", "cash": "0"});
        })
    };
    assert!(odd_target(true) && !odd_target(false));
    // The two cash facts have no defaults, and the cash needed is not negative.
    assert!(refuse(&|v| {
        v.as_object_mut().unwrap().remove("cash_needed_usd");
    }));
    assert!(refuse(&|v| {
        v.as_object_mut().unwrap().remove("review");
    }));
    assert!(refuse(&|v| v["cash_needed_usd"] = json!("-0.01")));
    assert!(refuse(
        &|v| v["rebalancing_rule"]["review_months"] = json!([12, 6])
    ));
}

#[test]
fn the_basket_carries_the_digest_of_the_section_it_was_chosen_under() {
    let section = |value: &Value| {
        serde_json::from_value::<crate::policy::RebalancingRule>(value["rebalancing_rule"].clone())
            .unwrap()
    };
    let base = request(
        holdings(&[("WORLD", "Equity", "8000"), ("BONDS", "Bond", "2000")]),
        json!([]),
    );
    let basket = run(base.clone());
    assert_eq!(basket.rebalancing_rule_sha256, section(&base).sha256());
    // The same numbers written differently hash alike; another number does not.
    let mut spelled = base.clone();
    spelled["rebalancing_rule"]["target"] = json!("0.800");
    assert_eq!(section(&spelled).sha256(), section(&base).sha256());
    let mut other = base;
    other["rebalancing_rule"]["trading_cost"] = json!("0.002");
    assert_ne!(section(&other).sha256(), basket.rebalancing_rule_sha256);
}

#[test]
fn the_rule_operation_replies_with_the_section_and_its_digest() {
    let base = request(holdings(&[]), json!([]));
    let wire = json!({"operation": "rebalancing_rule", "request": base["rebalancing_rule"]});
    let reply = crate::run(&serde_json::to_vec(&wire).unwrap()).unwrap();
    assert_eq!(reply["rebalancing_rule"]["stock_fund"], "WORLD");
    assert_eq!(reply["rebalancing_rule_sha256"].as_str().unwrap().len(), 64);
}

#[test]
fn a_band_bound_of_a_whole_number_of_millionths_is_accepted() {
    let mut value = request(
        holdings(&[("WORLD", "Equity", "8000"), ("BONDS", "Bond", "2000")]),
        json!([]),
    );
    value["rebalancing_rule"]["band"]["lower_trigger"] = json!("0.780001");
    assert!(propose(serde_json::from_value(value).unwrap()).is_ok());
}

#[test]
fn stock_that_ends_inside_the_band_it_opened_above_has_no_shortfall() {
    // The same case as the sale above the band: stock is 9,000 of 10,000, the
    // destinations are 7,900 and 8,100, and it ends at 8,100.
    let basket = run(request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([
            lot(0, "EAST", "30", "100", "2900"),
            lot(1, "EAST", "20", "100", "2000")
        ]),
    ));
    assert_eq!(basket.measures.stock_after_usd, d("8100"));
    assert_eq!(basket.measures.band_shortfall_usd, Decimal::ZERO);
    assert_eq!(
        serde_json::to_value(&basket.measures).unwrap()["band_shortfall_usd"],
        json!("0")
    );
}

#[test]
fn too_few_lots_leave_the_distance_stock_ends_above_the_band() {
    // Stock is 9,000 of 10,000. The one lot offered is worth 500, so stock ends at
    // 8,500: 400 above the upper destination of 8,100.
    let basket = run(request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([lot(0, "EAST", "5", "100", "500")]),
    ));
    assert_eq!(basket.measures.stock_after_usd, d("8500"));
    assert_eq!(basket.measures.band_shortfall_usd, d("400"));
}

#[test]
fn whole_shares_that_leave_stock_short_of_the_destination_are_measured_exactly() {
    // Stock is 7,000 of 10,000, below the lower trigger; the destination is 7,900,
    // so 900 is wanted. Bond shares of 40 sell for 920, but the fund costs 400 a
    // share: two shares buy 800, and stock ends at 7,800, 100 short. The dollars
    // the rule found (920) meet the 900 asked, which is what the measure reported
    // before.
    let mut value = request(
        holdings(&[("WORLD", "Equity", "7000"), ("BONDS", "Bond", "3000")]),
        json!([lot(0, "BONDS", "75", "40", "2925")]),
    );
    value["lots"][0]["bond"] = json!(true);
    value["stock_buy"]["mark"] = json!("400");
    let basket = run(value);
    assert_eq!(basket.measures.sold_usd, d("920"));
    assert_eq!(basket.measures.stock_after_usd, d("7800"));
    assert_eq!(basket.measures.band_shortfall_usd, d("100"));
}

#[test]
fn the_band_triggers_and_stops_to_the_cent() {
    let asked = |stock: &str, bonds: &str| {
        run(request(
            holdings(&[("WORLD", "Equity", stock), ("BONDS", "Bond", bonds)]),
            json!([]),
        ))
        .measures
        .band_usd
    };
    // Of 10,000.00 the triggers are 7,800.00 and 8,200.00 and the destinations
    // 7,900.00 and 8,100.00. Stock at a trigger stays; a cent past it goes to
    // the destination.
    assert_eq!(asked("8200.00", "1800.00"), Decimal::ZERO);
    assert_eq!(asked("8200.01", "1799.99"), d("100.01"));
    assert_eq!(asked("7800.00", "2200.00"), Decimal::ZERO);
    assert_eq!(asked("7799.99", "2200.01"), d("100.01"));
    // Of 10,000.01 the destinations are 7,900.0079 and 8,100.0081: the band
    // asks for the next whole cent, 200.01 for a distance of 200.0019 above and
    // of 200.0079 below.
    assert_eq!(asked("8300.01", "1700.00"), d("200.01"));
    assert_eq!(asked("7700.00", "2300.01"), d("200.01"));
    // The household and its stock are read to the nearest cent: 8,200.004 of
    // 10,000.004 is at the trigger, and 8,200.006 of 10,000.006 a cent past it.
    assert_eq!(asked("8200.004", "1800.00"), Decimal::ZERO);
    assert_eq!(asked("8200.006", "1800.00"), d("100.01"));
}

#[test]
fn the_band_sells_whole_shares_that_cover_the_cents_it_asks() {
    // Stock is 8,300.01 of 10,000.01, and the band asks 200.01. A share at
    // 100.003 covers 100.003 of it: two shares are 200.006, short of the whole
    // cent, so three are sold.
    let basket = run(request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "4300.01"),
            ("BONDS", "Bond", "1700"),
        ]),
        json!([lot(0, "EAST", "40", "100.003", "2000")]),
    ));
    assert_eq!(basket.measures.band_usd, d("200.01"));
    assert_eq!(sold(&basket), [(0, d("3"), Reason::Band)]);
}

/// A small deterministic generator (SplitMix64), so that the property tests
/// need no new dependency and replay the same cases every run.
pub(crate) struct Rng(pub(crate) u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A value in `low..=high`.
    pub(crate) fn between(&mut self, low: u64, high: u64) -> u64 {
        low + self.next() % (high - low + 1)
    }

    /// A decimal below `ceiling` with up to `places` decimal places.
    pub(crate) fn decimal(&mut self, ceiling: u64, places: u32) -> Decimal {
        let scale = self.between(0, u64::from(places)) as u32;
        Decimal::new(self.between(0, ceiling * 10u64.pow(scale)) as i64, scale)
    }
}

#[test]
fn the_integer_prices_equal_the_decimal_formulas() {
    use crate::cash_rows::{Schedule, limit_cents, quote};
    use crate::costs::{commission, spread};
    use portfolio::units::cents;
    use portfolio::units::{round_cents, to_cents};

    let mut rng = Rng(7);
    for case in 0..20_000 {
        let mark = rng.decimal(2_000, 6);
        let schedule = Schedule {
            min_commission: rng.decimal(30, 4),
            commission_per_share: rng.decimal(1, 4),
            spread_rate: rng.decimal(1, 6) / Decimal::from(10),
        };
        let buffer = rng.decimal(1, 6) / Decimal::from(10);
        let shares = rng.between(0, 10_000_000);
        let quantity = Decimal::from(shares);

        let limit = limit_cents(mark, buffer);
        let wanted = to_cents(round_cents(mark * (Decimal::ONE + buffer))).unwrap();
        if wanted == 0 {
            assert!(limit.is_err(), "case {case}: {mark} {buffer}");
            continue;
        }
        assert_eq!(limit, Ok(wanted), "case {case}: {mark} {buffer}");

        let charges = schedule.charges().unwrap();
        let (row, spread_cents) =
            cash::price(&quote(4, mark, wanted, shares).unwrap(), &charges, shares).unwrap();
        let at_marks = mark * quantity;
        let cents_of = |v: Decimal| cents(round_cents(v)).unwrap();
        assert_eq!(row.marked, cents_of(at_marks), "case {case}");
        assert_eq!(
            row.commission,
            cents_of(commission(
                schedule.min_commission,
                schedule.commission_per_share,
                quantity
            )),
            "case {case}"
        );
        assert_eq!(
            spread_cents,
            cents_of(spread(schedule.spread_rate, at_marks)),
            "case {case}"
        );
        assert_eq!(row.limit, wanted * shares, "case {case}");
        assert_eq!(row.shares, shares * 1_000_000_000, "case {case}");
        assert_eq!((row.security, row.cad_basis), (4, None), "case {case}");
    }
}

/// An invented household that holds too much stock, with fractional-cent
/// marks and prices, odd fees and cash.
fn invented(rng: &mut Rng) -> Value {
    let quantity = rng.between(20, 400);
    let price = rng.decimal(150, 4).max(d("5"));
    let value = Decimal::from(quantity) * price;
    let world = Decimal::from(rng.between(800, 3_000));
    let bonds = Decimal::from(rng.between(100, 600));
    let cash = rng.decimal(3_000, 2);
    let mut request = request(
        holdings(&[
            ("WORLD", "Equity", &world.to_string()),
            ("EAST", "Equity", &value.to_string()),
            ("BONDS", "Bond", &bonds.to_string()),
        ]),
        json!([lot(
            0,
            "EAST",
            &quantity.to_string(),
            &price.to_string(),
            &(value * d("0.9")).round_dp(2).to_string()
        )]),
    );
    request["stock_buy"]["mark"] = json!(rng.decimal(120, 4).max(d("1")).to_string());
    request["bond_buy"]["mark"] = json!(rng.decimal(90, 4).max(d("1")).to_string());
    request["cash_usd"] = json!(cash.to_string());
    request["rebalancing_rule"]["min_cash_reserve"] = json!(rng.decimal(3_500, 2).to_string());
    request["rebalancing_rule"]["fees"] = json!({
        "commission_per_share": rng.decimal(1, 4).to_string(),
        "min_commission": rng.decimal(12, 4).to_string(),
        "spread_rate": (rng.decimal(1, 6) / Decimal::from(100)).to_string(),
        "limit_buffer": (rng.decimal(1, 6) / Decimal::from(20)).to_string(),
    });
    request
}

#[test]
fn the_purchases_keep_the_reserve_in_both_cash_views() {
    use crate::cash_rows::{Opening, Schedule, Sold, quote, sale_rows};

    let mut rng = Rng(11);
    let (mut baskets, mut bought) = (0, 0);
    for case in 0..600 {
        let value = invented(&mut rng);
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        let Ok(basket) = propose(serde_json::from_value(value.clone()).unwrap()) else {
            continue;
        };
        baskets += 1;
        let schedule = Schedule {
            min_commission: request.rebalancing_rule.fees.min_commission,
            commission_per_share: request.rebalancing_rule.fees.commission_per_share,
            spread_rate: request.rebalancing_rule.fees.spread_rate,
        };
        let sold: Vec<_> = basket
            .sells
            .iter()
            .map(|s| Sold {
                slot: s.lot,
                symbol: &request.lots[s.lot].symbol,
                held: request.lots[s.lot].quantity,
                quantity: s.shares,
                price: request.lots[s.lot].price_usd,
            })
            .collect();
        let book = sale_rows(&sold, &schedule).unwrap();
        let mut spread = portfolio::units::to_cents(book.spread).unwrap();
        let mut buys = vec![];
        for buy in &basket.buys {
            let shares =
                u64::try_from(buy.shares.mantissa()).unwrap() / 10u64.pow(buy.shares.scale());
            let limit = portfolio::units::to_cents(buy.limit).unwrap();
            let (row, extra) = cash::price(
                &quote(buys.len() + 1, buy.mark, limit, shares).unwrap(),
                &schedule.charges().unwrap(),
                shares,
            )
            .unwrap();
            spread += extra;
            buys.push(row);
        }
        bought += buys.len();
        let opening =
            Opening::new(request.cash_usd, request.rebalancing_rule.min_cash_reserve).unwrap();
        let plan = cash::plan(0, 1, 1, &book.rows, &buys, spread).unwrap();
        let in_cash = opening.opening + plan.gross;
        let protected = opening.cash_ceiling.min(opening.reserve_ceiling);
        let out = plan.commissions + spread + protected;
        assert!(plan.limits + out <= in_cash, "case {case}: limits {value}");
        assert!(plan.marked + out <= in_cash, "case {case}: marks {value}");
    }
    assert!(
        baskets > 300 && bought > 300,
        "{baskets} baskets, {bought} purchases"
    );
}

#[test]
fn a_basket_whose_sales_cannot_pay_their_own_fees_is_refused() {
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([lot(0, "EAST", "50", "100", "5000")]),
    );
    value["cash_usd"] = json!("2");
    value["rebalancing_rule"]["min_cash_reserve"] = json!("100");
    value["rebalancing_rule"]["fees"]["min_commission"] = json!("30");
    // The sales raise 5,000, so a 30 commission is affordable; a 6,000 minimum
    // exceeds the proceeds and the cash.
    assert!(propose(serde_json::from_value(value.clone()).unwrap()).is_ok());
    value["rebalancing_rule"]["fees"]["min_commission"] = json!("6000");
    let error = propose(serde_json::from_value(value).unwrap()).unwrap_err();
    assert!(error.contains("exceed the opening cash"), "{error}");
}

/// The rule's reason not to trade on a request, or none when it answers with a
/// basket; a fault is an error.
fn no_trade(value: Value) -> Result<Option<NoTrade>, String> {
    match answer(serde_json::from_value(value).unwrap())? {
        Answer::Basket(_) => Ok(None),
        Answer::NoTrade(reason) => Ok(Some(reason)),
    }
}

#[test]
fn a_reason_not_to_trade_is_not_a_fault() {
    let mut dear = east("4000");
    dear["rebalancing_rule"]["fees"]["min_commission"] = json!("6000");
    assert_eq!(no_trade(dear), Ok(Some(NoTrade::FeesAboveCash)));
    let mut barred = east("4000");
    barred["non_tradable"] = json!(["BONDS"]);
    let fund = NoTrade::NotTradable {
        fund: "BONDS".into(),
        account: None,
    };
    assert_eq!(no_trade(barred), Ok(Some(fund)));
    let mut nothing = east("4000");
    nothing["projection"]["holdings"] = json!([]);
    nothing["lots"] = json!([]);
    assert_eq!(no_trade(nothing), Ok(Some(NoTrade::HoldsNothing)));
    assert_eq!(no_trade(east("4000")), Ok(None));
    // A lot listed twice, or cash the cent book cannot hold, is a fault.
    let mut twice = east("4000");
    twice["lots"] = json!([twice["lots"][0], twice["lots"][0]]);
    assert!(no_trade(twice).is_err());
    let mut vast = east("4000");
    vast["cash_usd"] = json!("1000000000000000000000");
    assert!(no_trade(vast).is_err());
}

/// The household above its band with one EAST lot on offer, worth 5,000 and
/// with the cost given.
fn east(basis: &str) -> Value {
    request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([lot(0, "EAST", "50", "100", basis)]),
    )
}

fn refusal(value: Value) -> Option<String> {
    propose(serde_json::from_value(value).unwrap()).err()
}

/// Whether the rule sells anything.
fn sells(value: Value) -> bool {
    !run(value).sells.is_empty()
}

/// The funds the basket names as barred, each with the day it frees.
fn barred(basket: &Basket) -> Vec<(&str, String)> {
    basket
        .barred
        .iter()
        .map(|b| (b.symbol.as_str(), b.buyable_on.to_string()))
        .collect()
}

/// The basket with nothing barred: the request without its recent losses.
fn unbarred(mut value: Value) -> Basket {
    value["recent_losses"] = json!({});
    run(value)
}

#[test]
fn a_recent_loss_bars_a_fund_and_names_the_day_it_frees() {
    // The order is on 2026-06-30. A loss on 2026-06-10 is 20 days old; the fund
    // may be bought from the 31st day after it. The band sells 9 shares of EAST
    // for bonds and buys no WORLD, so the basket is the one with nothing
    // barred, the fund named.
    let mut value = east("4000");
    value["recent_losses"] = json!({"WORLD": ["2026-05-01", "2026-06-10"]});
    let basket = run(value.clone());
    assert_eq!(barred(&basket), [("WORLD", "2026-07-11".into())]);
    assert_eq!(sold(&basket), [(0, d("9"), Reason::Band)]);
    assert_eq!(
        Basket {
            barred: vec![],
            ..basket
        },
        unbarred(value.clone())
    );
    // On the day before the one named it is still barred, and on that day it is not.
    value["as_of"] = json!("2026-07-10");
    assert_eq!(
        barred(&run(value.clone())),
        [("WORLD", "2026-07-11".into())]
    );
    value["as_of"] = json!("2026-07-11");
    assert!(run(value).barred.is_empty());
    // A loss today bars the bond fund for 31 days; one dated tomorrow is not yet a loss.
    let mut value = east("4000");
    value["recent_losses"] = json!({"BONDS": ["2026-06-30"]});
    let basket = run(value.clone());
    assert_eq!(barred(&basket), [("BONDS", "2026-07-31".into())]);
    assert!(basket.buys.is_empty());
    value["recent_losses"] = json!({"BONDS": ["2026-07-01"]});
    assert!(run(value).barred.is_empty());
    // A fund that may not be bought at all still stops the rule, with no day.
    let mut value = east("4000");
    value["non_tradable"] = json!(["BONDS"]);
    assert_eq!(
        refusal(value),
        Some("BONDS cannot be bought: it is not tradable".into())
    );
}

#[test]
fn a_recent_loss_bars_the_funds_its_security_lists_and_not_the_other_way() {
    let with = |replacements: Value| {
        let mut value = east("4000");
        value["recent_losses"] = json!({"OTHER": ["2026-06-20"]});
        value["rebalancing_rule"]["replacements"] = replacements;
        run(value).barred
    };
    assert!(with(json!({})).is_empty());
    let day = |text: &str| -> NaiveDate { text.parse().unwrap() };
    assert_eq!(
        with(json!({"OTHER": ["BONDS"]})),
        [Barred {
            symbol: "BONDS".into(),
            buyable_on: day("2026-07-21")
        }]
    );
    assert_eq!(
        with(json!({"OTHER": ["EAST", "WORLD"]})),
        [Barred {
            symbol: "WORLD".into(),
            buyable_on: day("2026-07-21")
        }]
    );
    // The pair is read from the lost security's listing, not from the fund's.
    assert!(with(json!({"BONDS": ["OTHER"], "WORLD": ["OTHER"]})).is_empty());
}

#[test]
fn a_barred_benchmark_fund_is_not_bought_and_no_stock_or_bond_is_sold_for_it() {
    // Above the band: the lot at cost is cheap excess, taken whole for the
    // band, and the lot at a 3% gain is sold as excess for WORLD. With WORLD
    // barred the band takes only the 9 shares it needs, the excess sells
    // nothing, and the 900 still buys bonds.
    let above = request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([
            lot(0, "EAST", "30", "100", "2900"),
            lot(1, "EAST", "20", "100", "2000"),
            lot(2, "WORLD", "80", "50", "1000"),
        ]),
    );
    let mut value = above.clone();
    value["recent_losses"] = json!({"WORLD": ["2026-06-20"]});
    let basket = run(value);
    assert_eq!(barred(&basket), [("WORLD", "2026-07-21".into())]);
    assert_eq!(sold(&basket), [(1, d("9"), Reason::Band)]);
    assert_eq!(bought(&basket), [("BONDS", d("36"))]);
    assert_eq!(
        sold(&run(above)),
        [(1, d("20"), Reason::Band), (0, d("30"), Reason::Excess)]
    );
    // Below the band no bond lot is sold for it, and spare cash the section
    // says to invest stays cash.
    let mut below = request(
        holdings(&[("WORLD", "Equity", "7000"), ("BONDS", "Bond", "3000")]),
        json!([bond(0, "60", "1400"), bond(1, "60", "1425")]),
    );
    below["recent_losses"] = json!({"WORLD": ["2026-06-20"]});
    let basket = run(below.clone());
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(basket.measures.band_usd, d("900"));
    assert_eq!(basket.measures.band_shortfall_usd, d("900"));
    let basket = invested(below);
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(to_funds(&basket), (Decimal::ZERO, Decimal::ZERO));
    // A company outside the limit stays outside: only the benchmark fund
    // would bring it back.
    let mut limited = east("4000");
    limited["max_company_drift_weight"] = json!("0.05");
    let open = run(limited.clone());
    assert!(open.outside_company_limit.is_empty());
    limited["recent_losses"] = json!({"WORLD": ["2026-06-20"]});
    let basket = run(limited);
    assert!(!basket.outside_company_limit.is_empty());
    assert!(basket.sells.iter().all(|s| s.reason == Reason::Band));
}

#[test]
fn a_barred_bond_fund_is_not_bought_and_the_band_still_sells_stock_into_cash() {
    // As above the band in the test before: the band sells the lot at cost
    // whole, 900 of it for bonds; the excess sells the other EAST lot for
    // WORLD. With BONDS barred the same is sold, the same WORLD is bought, and
    // the 900 stays cash.
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([
            lot(0, "EAST", "30", "100", "2900"),
            lot(1, "EAST", "20", "100", "2000"),
            lot(2, "WORLD", "80", "50", "1000"),
        ]),
    );
    value["recent_losses"] = json!({"BONDS": ["2026-06-20"]});
    let basket = run(value.clone());
    let open = unbarred(value);
    assert_eq!(barred(&basket), [("BONDS", "2026-07-21".into())]);
    assert_eq!(sold(&basket), sold(&open));
    assert_eq!(bought(&open)[0], ("BONDS", d("36")));
    assert_eq!(bought(&basket), bought(&open)[1..]);
    assert_eq!(
        basket.measures.stock_after_usd,
        open.measures.stock_after_usd
    );
}

#[test]
fn the_rule_holds_back_a_loss_beside_an_acquisition_near_the_order() {
    let near = |acquired: &str, symbol: &str, replacements: Value| {
        // The lot is worth 5,000 against a cost of 6,000.
        let mut value = east("6000");
        value["other_acquisitions"] =
            json!([{"symbol": symbol, "pool": null, "acquired": acquired}]);
        value["rebalancing_rule"]["replacements"] = replacements;
        sells(value)
    };
    // The order is on 2026-06-30; a lot is near it from 31 days before to 31 days after.
    assert!(near("2026-05-29", "EAST", json!({})));
    assert!(!near("2026-05-30", "EAST", json!({})));
    assert!(!near("2026-07-31", "EAST", json!({})));
    assert!(near("2026-08-01", "EAST", json!({})));
    // Another security counts only when the lot's own lists it.
    assert!(near("2026-06-20", "OTHER", json!({})));
    assert!(!near("2026-06-20", "OTHER", json!({"EAST": ["OTHER"]})));
    assert!(near("2026-06-20", "OTHER", json!({"OTHER": ["EAST"]})));
    // A gain is never held back.
    let mut gain = east("4000");
    gain["other_acquisitions"] =
        json!([{"symbol": "EAST", "pool": null, "acquired": "2026-06-20"}]);
    assert!(sells(gain));
    // A loss lot acquired near the order is held back by itself.
    let mut own = east("6000");
    assert!(sells(own.clone()));
    own["lots"][0]["acquired"] = json!("2026-06-20");
    assert!(!sells(own));
}

#[test]
fn the_rule_holds_back_a_loss_on_a_fund_it_buys_or_on_a_security_that_lists_one() {
    let with = |replacements: Value| {
        let mut value = east("6000");
        value["rebalancing_rule"]["replacements"] = replacements;
        sells(value)
    };
    assert!(with(json!({})));
    assert!(!with(json!({"EAST": ["BONDS"]})));
    assert!(!with(json!({"EAST": ["WORLD"]})));
    assert!(with(json!({"BONDS": ["EAST"], "WORLD": ["EAST"]})));
    // A loss lot of the benchmark fund itself is passed over for the gain lot.
    let mut value = request(
        holdings(&[("WORLD", "Equity", "9000"), ("BONDS", "Bond", "1000")]),
        json!([
            lot(0, "WORLD", "100", "50", "5001"),
            lot(1, "WORLD", "80", "50", "3900")
        ]),
    );
    assert_eq!(sold(&run(value.clone())), [(1, d("18"), Reason::Band)]);
    value["lots"][1]["basis_usd"] = json!("4001");
    assert!(!sells(value));
}

#[test]
fn a_canadian_loss_is_held_back_beside_its_pool_and_a_us_loss_alone_is_not() {
    let pooled = |us_basis: &str, canadian_loss: bool| {
        let mut value = east(us_basis);
        value["lots"][0]["pool"] = json!("P");
        value["lots"][0]["canadian_needs"] = json!(if canadian_loss { u64::MAX } else { 0 });
        value["other_acquisitions"] =
            json!([{"symbol": "OTHER", "pool": "P", "acquired": "2026-06-20"}]);
        sells(value)
    };
    // A lot of another security in the same pool, acquired ten days ago.
    assert!(!pooled("4000", true));
    assert!(pooled("4000", false));
    assert!(pooled("6000", false));
    // The pool the bond fund joins.
    let mut value = east("4000");
    value["lots"][0]["pool"] = json!("P");
    value["lots"][0]["canadian_needs"] = json!(u64::MAX);
    assert!(sells(value.clone()));
    value["bond_buy"]["pool"] = json!("P");
    assert!(!sells(value));
}

/// A household of 13,500 aiming at 70 percent stock, traded above 76 percent
/// to 73: WORLD 4,000, EAST 8,000 and BONDS 1,500, with two EAST lots on offer,
/// lot 0 of 50 shares at its cost and lot 1 of 30 shares at a gain of 600, and
/// a commission of at least `min_commission`.
fn seventy(min_commission: &str) -> Value {
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "8000"),
            ("BONDS", "Bond", "1500"),
        ]),
        json!([
            lot(0, "EAST", "50", "100", "5000"),
            lot(1, "EAST", "30", "100", "2400")
        ]),
    );
    value["projection"]["allocation"] =
        json!({"equity": "0.7", "bond": "0.3", "reit": "0", "cash": "0"});
    let rule = &mut value["rebalancing_rule"];
    rule["target"] = json!("0.7");
    rule["band"] = json!({"lower_trigger": "0.64", "lower_destination": "0.67",
                          "upper_destination": "0.73", "upper_trigger": "0.76"});
    rule["max_gain_per_excess"] = json!("0.3");
    rule["min_excess_share"] = json!("0.15");
    rule["fees"]["min_commission"] = json!(min_commission);
    value
}

/// The request with the lots `moved` no longer on offer, only counted as
/// acquisitions by the replacement rules.
fn not_offered(value: &Value, moved: &[usize]) -> Value {
    let mut value = value.clone();
    let lots = value["lots"].as_array().unwrap().clone();
    let (gone, kept): (Vec<Value>, Vec<Value>) = lots
        .into_iter()
        .partition(|lot| moved.contains(&(lot["lot"].as_u64().unwrap() as usize)));
    value["lots"] = json!(kept);
    let others = value["other_acquisitions"].as_array_mut().unwrap();
    for lot in gone {
        others.push(json!({"symbol": lot["symbol"],
                           "pool": lot.get("pool").cloned().unwrap_or(Value::Null),
                           "acquired": lot["acquired"]}));
    }
    value
}

#[test]
fn a_lot_some_sale_of_which_is_a_barred_loss_is_held_back_and_the_basket_goes_on_without_it() {
    // Lot 0 is at its cost, and as the lot closest to it is sold first. The
    // commission of 1 makes a sale of it a loss.
    let first = |basket: &Basket| basket.sells.first().map(|sale| sale.lot);
    assert_eq!(first(&run(seventy("1"))), Some(0));
    // A purchase of EAST ten days before the order bars that loss, and a
    // purchase of BONDS, which EAST lists as its replacement, does too. Lot 0
    // is held back, the basket is the one the request has with lot 0 not on
    // offer, and it passes both proved checks.
    let mut near = seventy("1");
    near["other_acquisitions"] =
        json!([{"symbol": "EAST", "pool": null, "acquired": "2026-06-20"}]);
    let mut listed = seventy("1");
    listed["rebalancing_rule"]["replacements"] = json!({"EAST": ["BONDS"]});
    for value in [near.clone(), listed] {
        let basket = run(value.clone());
        assert_eq!(first(&basket), Some(1), "{value}");
        assert!(basket.sells.iter().all(|sale| sale.lot != 0));
        assert_eq!(basket, run(not_offered(&value, &[0])));
        let request: Request = serde_json::from_value(value).unwrap();
        assert_eq!(proved_checks(&request, &basket), ((0, 0), (0, 0)));
    }
    // With no commission it is held back still at a gain of seven cents a
    // share, which rounding could take, and sold at a gain of eight.
    near["rebalancing_rule"]["fees"]["min_commission"] = json!("0");
    near["lots"][0]["basis_usd"] = json!("4996.5");
    assert_eq!(first(&run(near.clone())), Some(1));
    near["lots"][0]["basis_usd"] = json!("4996");
    assert_eq!(first(&run(near)), Some(0));
}

/// An invented household above or below its band, with lots at gains, at
/// losses and at cost, acquired long ago or near the order, in Canadian pools
/// or in none, with invented relations, losses and fees.
fn screened(rng: &mut Rng) -> Value {
    let symbols = ["EAST", "WORLD", "AAA", "BONDS"];
    let pick = |rng: &mut Rng, from: &[&str]| {
        from[rng.between(0, from.len() as u64 - 1) as usize].to_string()
    };
    let date = |rng: &mut Rng| {
        if rng.between(0, 2) == 0 {
            let as_of = NaiveDate::from_ymd_opt(2026, 6, 30).unwrap();
            let day = as_of + chrono::Duration::days(rng.between(0, 80) as i64 - 40);
            day.to_string()
        } else {
            "2020-01-02".to_string()
        }
    };
    let pool = |rng: &mut Rng| match rng.between(0, 3) {
        0 => json!("P1"),
        1 => json!("P2"),
        _ => json!(null),
    };
    let above = rng.between(0, 3) > 0;
    let held = if above {
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "4000"),
            ("AAA", "Equity", "1000"),
            ("BONDS", "Bond", "1000"),
        ])
    } else {
        holdings(&[
            ("WORLD", "Equity", "5000"),
            ("EAST", "Equity", "1500"),
            ("AAA", "Equity", "500"),
            ("BONDS", "Bond", "3000"),
        ])
    };
    let prices = symbols.map(|symbol| (symbol, rng.decimal(60, 4).max(d("5"))));
    let prices = BTreeMap::from(prices);
    let mut lots = vec![];
    for at in 0..rng.between(2, 8) as usize {
        let symbol = pick(rng, &symbols);
        let quantity = Decimal::from(rng.between(3, 40));
        let price = prices[symbol.as_str()];
        let factor = ["0.7", "0.98", "0.9999", "1", "1", "1.0001", "1.02", "1.3"];
        let basis = (quantity * price * d(&pick(rng, &factor))).round_dp(2);
        let mut row = lot(
            at,
            &symbol,
            &quantity.to_string(),
            &price.to_string(),
            &basis.to_string(),
        );
        row["bond"] = json!(symbol == "BONDS");
        row["acquired"] = json!(date(rng));
        row["pool"] = pool(rng);
        row["canadian_needs"] = json!(if rng.between(0, 3) == 0 { u64::MAX } else { 0 });
        lots.push(row);
    }
    let mut value = request(held, json!(lots));
    let others: Vec<Value> = (0..rng.between(0, 3))
        .map(|_| {
            json!({"symbol": pick(rng, &["EAST", "WORLD", "AAA", "BONDS", "OTHER"]),
                   "pool": pool(rng), "acquired": date(rng)})
        })
        .collect();
    value["other_acquisitions"] = json!(others);
    let mut replacements = serde_json::Map::new();
    for _ in 0..rng.between(0, 2) {
        let key = pick(rng, &symbols);
        let listed = pick(rng, &symbols);
        replacements.insert(key, json!([listed]));
    }
    value["rebalancing_rule"]["replacements"] = Value::Object(replacements);
    if rng.between(0, 7) == 0 {
        value["recent_losses"] =
            json!({pick(rng, &["EAST", "WORLD", "AAA", "BONDS", "OTHER"]): [date(rng)]});
    }
    if rng.between(0, 19) == 0 {
        value["non_tradable"] = json!([pick(rng, &symbols)]);
    }
    value["stock_buy"]["pool"] = pool(rng);
    value["bond_buy"]["pool"] = pool(rng);
    value["cash_usd"] = json!(rng.decimal(3_000, 2).to_string());
    value["rebalancing_rule"]["fees"] = json!({
        "commission_per_share": rng.decimal(1, 4).to_string(),
        "min_commission": rng.decimal(3, 2).to_string(),
        "spread_rate": (rng.decimal(1, 6) / Decimal::from(100)).to_string(),
        "limit_buffer": (rng.decimal(1, 6) / Decimal::from(20)).to_string(),
    });
    value
}

/// The two proved checks of a basket, with every integer made here from the
/// request and the basket: all the lots, whenever acquired, each sheltered
/// account's last purchases, the purchases of the basket and of its
/// exchanges, and nothing of the gate's own conversions.
fn proved_checks(request: &Request, basket: &Basket) -> ((u8, usize), (u8, usize)) {
    use crate::cash_rows::{Schedule, Sold, sale_rows};
    use books::basket::{
        Bought, HeldLot, Loss, REPLACEMENT_DAYS, Related, SCREENING_DAYS, Sale as Booked,
        check_buys, check_losses,
    };
    use portfolio::units::cents;

    let mut names: Vec<String> = vec![];
    let mut security = |symbol: &str| -> usize {
        names
            .iter()
            .position(|name| name == symbol)
            .unwrap_or_else(|| {
                names.push(symbol.to_string());
                names.len() - 1
            })
    };
    let mut pools: Vec<String> = vec![];
    let mut pool = |name: &Option<String>| -> usize {
        match name {
            Some(name) => pools.iter().position(|p| p == name).unwrap_or_else(|| {
                pools.push(name.clone());
                pools.len() - 1
            }),
            None => {
                pools.push(format!("no pool {}", pools.len()));
                pools.len() - 1
            }
        }
    };
    let day = |date: NaiveDate| u64::try_from(date.num_days_from_ce()).unwrap();
    let section = &request.rebalancing_rule;

    let mut lots: Vec<HeldLot> = request
        .lots
        .iter()
        .map(|lot| HeldLot {
            security: security(&lot.symbol),
            pool: pool(&lot.pool),
            day: day(lot.acquired),
        })
        .collect();
    lots.extend(request.other_acquisitions.iter().map(|other| HeldLot {
        security: security(&other.symbol),
        pool: pool(&other.pool),
        day: day(other.acquired),
    }));
    for account in &request.sheltered {
        let last = &account.last_bought;
        for (symbol, acquired) in [
            (&account.stock.symbol, last.stock),
            (&account.bond.symbol, last.bond),
        ] {
            if let Some(acquired) = acquired {
                lots.push(HeldLot {
                    security: security(symbol),
                    pool: pool(&None),
                    day: day(acquired),
                });
            }
        }
    }
    let schedule = Schedule {
        min_commission: section.fees.min_commission,
        commission_per_share: section.fees.commission_per_share,
        spread_rate: section.fees.spread_rate,
    };
    let place = |reference: usize| {
        request
            .lots
            .iter()
            .position(|lot| lot.lot == reference)
            .unwrap()
    };
    let sold: Vec<_> = basket
        .sells
        .iter()
        .map(|sale| {
            let lot = &request.lots[place(sale.lot)];
            Sold {
                slot: sale.lot,
                symbol: &lot.symbol,
                held: lot.quantity,
                quantity: sale.shares,
                price: lot.price_usd,
            }
        })
        .collect();
    let rows = sale_rows(&sold, &schedule).unwrap().rows;
    let sales: Vec<Booked> = basket
        .sells
        .iter()
        .zip(&rows)
        .map(|(sale, row)| {
            let lot = &request.lots[place(sale.lot)];
            Booked {
                lot: place(sale.lot),
                gross: row.gross,
                commission: row.commission,
                cost: cents(lot.basis_usd * sale.shares / lot.quantity).unwrap(),
                canadian: lot.canadian_needs > 0,
                ca_negative: lot.canadian_needs > 0,
                ca_proceeds: 0,
                ca_cost0: 0,
                ca_cost1: 0,
                ca_cost2: 0,
            }
        })
        .collect();
    let mut buys: Vec<Bought> = basket
        .buys
        .iter()
        .map(|buy| {
            let quote = if buy.symbol == section.stock_fund {
                &request.stock_buy
            } else {
                &request.bond_buy
            };
            Bought {
                security: security(&buy.symbol),
                pool: pool(&quote.pool),
            }
        })
        .collect();
    let mut related = vec![];
    let mut losses = vec![];
    for (symbol, listed) in &section.replacements {
        for other in listed {
            related.push(Related {
                a: security(symbol),
                b: security(other),
            });
        }
    }
    for (symbol, days) in &request.recent_losses {
        for date in days {
            let mut on = vec![symbol];
            on.extend(section.replacements.get(symbol).into_iter().flatten());
            for name in on {
                losses.push(Loss {
                    security: security(name),
                    day: day(*date),
                });
            }
        }
    }
    for exchange in &basket.exchanges {
        let account = request
            .sheltered
            .iter()
            .find(|account| account.account == exchange.account)
            .unwrap();
        for (symbol, delta) in [
            (&account.stock.symbol, exchange.stock_usd),
            (&account.bond.symbol, exchange.bond_usd),
        ] {
            if delta > Decimal::ZERO {
                buys.push(Bought {
                    security: security(symbol),
                    pool: pool(&None),
                });
            }
        }
    }
    // The list the review reads bars what this one does: each sale by itself, were
    // it at a loss in US dollars or in Canadian dollars alone.
    let beside = match gated(request).unwrap() {
        Ok((_, screen, _)) => screen.beside(section, basket),
        Err(reason) => panic!("{reason}"),
    };
    for (at, sale) in sales.iter().enumerate() {
        for canadian in [false, true] {
            let at_a_loss = |lot| Booked {
                lot,
                gross: 0,
                commission: 0,
                cost: u64::from(!canadian),
                canadian,
                ca_negative: false,
                ca_proceeds: 0,
                ca_cost0: 1,
                ca_cost1: 1,
                ca_cost2: 1,
            };
            let here = (&lots, &buys, &related, day(request.as_of));
            let there = (
                &beside.lots,
                &beside.buys,
                &beside.related,
                crate::gate::day(request.as_of),
            );
            let [here, there] = [(sale.lot, here), (at, there)].map(|(lot, (l, b, r, today))| {
                check_losses(&[at_a_loss(lot)], l, b, r, today, SCREENING_DAYS).0
            });
            assert_eq!(here, there, "sale {at}, canadian {canadian}");
        }
    }
    let barred: Vec<usize> = request.non_tradable.iter().map(|s| security(s)).collect();
    // A security bought in two accounts is one purchase to the purchase check.
    let mut bought: Vec<usize> = vec![];
    for buy in &buys {
        if !bought.contains(&buy.security) {
            bought.push(buy.security);
        }
    }
    let today = day(request.as_of);
    (
        check_losses(&sales, &lots, &buys, &related, today, SCREENING_DAYS),
        check_buys(&bought, &barred, &losses, today, REPLACEMENT_DAYS),
    )
}

#[test]
fn no_basket_the_rule_returns_fails_the_two_proved_checks() {
    let mut rng = Rng(23);
    let (mut baskets, mut sales, mut purchases) = (0, 0, 0);
    let (mut held, mut fund_refused, mut barred_baskets) = (0, 0, 0);
    for case in 0..4_000 {
        let value = screened(&mut rng);
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        let plan = sheltered_plan(&request).unwrap();
        held += usize::from(
            !screen_of(&request, &plan)
                .held_back(&request, request.lots.iter(), true)
                .unwrap()
                .is_empty(),
        );
        match propose(serde_json::from_value(value.clone()).unwrap()) {
            Ok(basket) => {
                baskets += 1;
                barred_baskets += usize::from(!basket.barred.is_empty());
                sales += basket.sells.len();
                purchases += basket.buys.len();
                assert_eq!(
                    proved_checks(&request, &basket),
                    ((0, 0), (0, 0)),
                    "case {case}: {value}"
                );
            }
            Err(error) if error.contains("cannot be bought") => fund_refused += 1,
            // A sale the loss check refuses holds its lot back instead.
            Err(error) => assert!(
                !error.contains("at a loss"),
                "case {case}: {error}: {value}"
            ),
        }
    }
    assert!(
        baskets > 2_000 && sales > 2_000 && purchases > 2_000,
        "{baskets} baskets, {sales} sales, {purchases} purchases"
    );
    assert!(
        held > 300 && fund_refused > 50 && barred_baskets > 20,
        "{held} with a lot held back, {fund_refused} funds refused, {barred_baskets} with a fund barred"
    );
}

#[test]
fn the_loss_check_never_refuses_a_finished_basket() {
    // Raises from lots about their cost, where a commission makes a loss of a
    // small gain: what could lose is held back, so both checks, run on the
    // finished basket here, accept it.
    let mut rng = Rng(67);
    let (mut held, mut baskets) = (0, 0);
    for case in 0..3_000 {
        let value = cash_book(&mut rng);
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        let screen = screen_of(&request, &sheltered_plan(&request).unwrap());
        let back = screen.held_back(&request, request.lots.iter(), false);
        if let Ok(Answer::Basket(basket)) = answer(request) {
            baskets += usize::from(!basket.sells.is_empty());
            held += usize::from(!back.unwrap().is_empty());
            let request: Request = serde_json::from_value(value.clone()).unwrap();
            assert_eq!(
                proved_checks(&request, &basket),
                ((0, 0), (0, 0)),
                "case {case}: {value}"
            );
        }
    }
    println!("{baskets} baskets that sell, {held} with a lot held back");
    assert!(
        held > 300 && baskets > 300,
        "{held} held, {baskets} baskets"
    );
}

/// A household on target inside its band (8,000 of stock and 2,000 of bonds)
/// with 1,000 of cash, the reserve and the cash needed given, and these lots.
fn steady(reserve: &str, needed: &str, lots: Value) -> Value {
    let mut value = request(
        holdings(&[("WORLD", "Equity", "8000"), ("BONDS", "Bond", "2000")]),
        lots,
    );
    value["rebalancing_rule"]["min_cash_reserve"] = json!(reserve);
    value["cash_needed_usd"] = json!(needed);
    value
}

/// A lot of the bond fund at 25 a share.
fn bond(at: usize, quantity: &str, basis: &str) -> Value {
    let mut row = lot(at, "BONDS", quantity, "25", basis);
    row["bond"] = json!(true);
    row
}

/// What the basket raised and what it is still short of, in dollars.
fn cash(basket: &Basket) -> (Decimal, Decimal) {
    (
        basket.measures.cash_raised_usd,
        basket.measures.cash_short_usd,
    )
}

fn bought(basket: &Basket) -> Vec<(&str, Decimal)> {
    basket
        .buys
        .iter()
        .map(|b| (b.symbol.as_str(), b.shares))
        .collect()
}

#[test]
fn cash_at_the_cash_to_keep_trades_nothing_and_a_cent_short_sells_one_share() {
    let lots = || json!([bond(0, "60", "1425"), lot(1, "WORLD", "160", "50", "7840")]);
    for review in [true, false] {
        // The reserve of 400 and the 600 needed are the 1,000 on hand.
        let mut exact = steady("400", "600", lots());
        exact["review"] = json!(review);
        let basket = run(exact);
        assert!(basket.sells.is_empty() && basket.buys.is_empty());
        assert_eq!(cash(&basket), (Decimal::ZERO, Decimal::ZERO));
        // A cent more is needed: one bond share is the least that covers it.
        let mut short = steady("400", "600.01", lots());
        short["review"] = json!(review);
        let basket = run(short);
        assert_eq!(sold(&basket), [(0, d("1"), Reason::Cash)]);
        assert!(basket.buys.is_empty());
        assert_eq!(cash(&basket), (d("25"), Decimal::ZERO));
    }
}

#[test]
fn cash_below_the_reserve_alone_is_raised_to_it() {
    // Nothing is needed beyond the reserve of 1,400, and 1,000 is on hand.
    let basket = run(steady(
        "1400",
        "0",
        json!([lot(0, "WORLD", "160", "50", "7840")]),
    ));
    assert_eq!(sold(&basket), [(0, d("8"), Reason::Cash)]);
    assert!(basket.buys.is_empty());
    assert_eq!(cash(&basket), (d("400"), Decimal::ZERO));
}

#[test]
fn a_raise_is_met_by_bonds_closest_to_cost_in_the_least_whole_shares() {
    let lots = || {
        json!([
            bond(0, "60", "1400"),
            bond(1, "60", "1425"),
            lot(2, "WORLD", "160", "50", "7840")
        ])
    };
    // 900 short of 1,900. The bond lot nearer its cost goes before the other,
    // and before any stock.
    let basket = run(steady("100", "1800", lots()));
    assert_eq!(sold(&basket), [(1, d("36"), Reason::Cash)]);
    assert!(basket.buys.is_empty());
    assert_eq!(cash(&basket), (d("900"), Decimal::ZERO));
    assert_eq!(basket.measures.sold_usd, d("900"));
    assert_eq!(basket.measures.stock_after_usd, d("8000"));
    // A cent more takes one more share.
    let basket = run(steady("100", "1800.01", lots()));
    assert_eq!(sold(&basket), [(1, d("37"), Reason::Cash)]);
    assert_eq!(cash(&basket), (d("925"), Decimal::ZERO));
    // More than the first lot holds goes on to the next bond lot.
    let basket = run(steady("100", "2500", lots()));
    assert_eq!(
        sold(&basket),
        [(1, d("60"), Reason::Cash), (0, d("4"), Reason::Cash)]
    );
    assert_eq!(cash(&basket), (d("1600"), Decimal::ZERO));
}

/// `row`, acquired and held since `day`.
fn since(mut row: Value, day: &str) -> Value {
    row["acquired"] = json!(day);
    row["holding_started"] = json!(day);
    row
}

#[test]
fn lots_equally_near_their_cost_go_long_term_first_then_the_oldest_then_by_reference() {
    // Each lot is worth 250 and lies 50 from its cost, above or below, but the
    // last, which lies closer. All are sold for the 1,250 missing, and for a
    // dollar only the first reached is.
    for stock in [false, true] {
        let row = |at: usize, basis: &str, day: &str| {
            let row = if stock {
                lot(at, "WORLD", "5", "50", basis)
            } else {
                bond(at, "10", basis)
            };
            since(row, day)
        };
        let ask = |needed: &str| {
            let mut value = steady(
                "0",
                needed,
                json!([
                    row(0, "200", "2026-01-05"),
                    row(1, "200", "2022-03-01"),
                    row(2, "300", "2021-03-01"),
                    row(3, "200", "2022-03-01"),
                    row(4, "260", "2026-01-05"),
                ]),
            );
            value["review"] = json!(false);
            let sales = sold(&run(value));
            sales.into_iter().map(|(at, ..)| at).collect::<Vec<_>>()
        };
        assert_eq!(ask("2250"), [4, 2, 1, 3, 0]);
        assert_eq!(ask("1001"), [4]);
    }
}

#[test]
fn a_trace_under_a_cent_asks_for_no_share_more() {
    // Four bond shares leave a trace under or over 900 of the 1,000 missing.
    // The books post both as 100.00, so eighteen shares of stock cover the rest;
    // a cent less a share leaves four cents, which take one more.
    for (price, stock) in [
        ("25.00000000000001", "18"),
        ("24.99999999999999", "18"),
        ("24.99", "19"),
    ] {
        let mut fine = bond(0, "4", "100");
        fine["price_usd"] = json!(price);
        let mut value = steady(
            "0",
            "2000",
            json!([fine, lot(1, "WORLD", "160", "50", "7840")]),
        );
        value["review"] = json!(false);
        assert_eq!(
            sold(&run(value)),
            [(0, d("4"), Reason::Cash), (1, d(stock), Reason::Cash)]
        );
    }
}

#[test]
fn a_price_and_a_quantity_with_every_decimal_are_ordered_and_sold() {
    // Prices converted at a rate of 28 digits, and shares to the ninth decimal.
    let fine = |at: usize, price: &str, basis: &str| {
        let mut row = bond(at, "10.123456789", basis);
        row["price_usd"] = json!(price);
        row
    };
    let mut value = steady(
        "0",
        "1100",
        json!([
            fine(
                0,
                "24.690123456789012345678901234",
                "200.1234567890123456789012345"
            ),
            fine(1, "24.690123456789012345678901234", "249.9"),
        ]),
    );
    value["review"] = json!(false);
    let basket = run(value);
    assert_eq!(sold(&basket), [(1, d("5"), Reason::Cash)]);
    assert_eq!(
        basket.sells[0].value_usd,
        d("5") * d("24.690123456789012345678901234")
    );
}

#[test]
fn a_lot_worth_nothing_is_never_offered_and_does_not_stop_the_rule() {
    // A delisted share, a price that rounds to nothing, and less than a share
    // unit. Everything else is sold but a part of a share beside a lot of its
    // security that is worth nothing.
    for (symbol, field, figure, last) in [
        ("GONE", "price_usd", "0", "2.5"),
        ("GONE", "price_usd", "0.000000000000001", "2.5"),
        ("BONDS", "quantity", "0.0000000001", "2"),
    ] {
        let mut worthless = bond(7, "60", "20");
        worthless["symbol"] = json!(symbol);
        worthless[field] = json!(figure);
        let mut value = steady(
            "0",
            "5000",
            json!([worthless, bond(0, "3", "60"), bond(1, "2.5", "60")]),
        );
        value["review"] = json!(false);
        let basket = run(value);
        assert_eq!(
            sold(&basket),
            [(1, d(last), Reason::Cash), (0, d("3"), Reason::Cash)],
            "{field} {figure}"
        );
        assert!(basket.exhausted.bonds);
    }
}

#[test]
fn a_security_with_two_prices_is_refused() {
    let mut other = bond(1, "60", "1400");
    let ask = |other: &Value| refusal(steady("100", "1800", json!([bond(0, "60", "1400"), other])));
    assert_eq!(ask(&other), None);
    // The same price written with more decimals is one price.
    other["price_usd"] = json!("25.00");
    assert_eq!(ask(&other), None);
    other["price_usd"] = json!("25.01");
    assert_eq!(
        ask(&other).as_deref(),
        Some("the lots of BONDS have two prices, 25 and 25.01: state one price a security")
    );
}

#[test]
fn a_lot_worth_too_much_to_order_is_refused_by_its_reference() {
    let mut wrong = bond(7, "60", "20");
    wrong["price_usd"] = json!("1000000000000000000000000000");
    let mut value = steady("100", "1800", json!([wrong]));
    value["review"] = json!(false);
    let refused = refusal(value).unwrap();
    assert!(
        refused.starts_with("the worth or the cost of lot 7 of BONDS is too large"),
        "{refused}"
    );
}

#[test]
fn a_raise_covers_the_fees_of_its_own_sales() {
    let mut value = steady(
        "100",
        "1800",
        json!([bond(0, "60", "1400"), bond(1, "60", "1425")]),
    );
    value["rebalancing_rule"]["fees"] = json!({"commission_per_share": "0.01", "min_commission": "1", "spread_rate": "0.001", "limit_buffer": "0.02"});
    // 36 shares bring 900.00 and cost 1.00 and 0.90, so one more is sold: 925.00
    // less 1.00 and 0.92 (0.925 to the even cent).
    let basket = run(value);
    assert_eq!(sold(&basket), [(1, d("37"), Reason::Cash)]);
    assert_eq!(basket.measures.estimated_fees_usd, d("1.92"));
    assert_eq!(cash(&basket), (d("923.08"), Decimal::ZERO));
}

#[test]
fn a_raise_bonds_cannot_meet_takes_stock_closest_to_cost() {
    let basket = run(steady(
        "100",
        "1800",
        json!([
            bond(0, "20", "475"),
            lot(1, "WORLD", "80", "50", "2000"),
            lot(2, "WORLD", "80", "50", "3900")
        ]),
    ));
    // The bonds bring 500; eight shares of the stock lot nearer its cost the other 400.
    assert_eq!(
        sold(&basket),
        [(0, d("20"), Reason::Cash), (2, d("8"), Reason::Cash)]
    );
    assert!(basket.buys.is_empty());
    assert_eq!(cash(&basket), (d("900"), Decimal::ZERO));
    assert_eq!(basket.measures.stock_after_usd, d("7600"));
    assert_eq!(basket.measures.sold_usd, d("900"));
}

#[test]
fn a_loss_lot_the_gate_bars_is_passed_over_for_the_next_lot() {
    // Bond lot 0 is nearest its cost, at a loss of 10; the bond fund is one the
    // rule buys, so the gate holds the lot back and the next one is sold.
    let basket = run(steady(
        "100",
        "1800",
        json!([bond(0, "60", "1510"), bond(1, "60", "1400")]),
    ));
    assert_eq!(sold(&basket), [(1, d("36"), Reason::Cash)]);
    // A stock lot at a loss goes first, unless it was acquired near the order.
    let stock = |acquired: &str| {
        let mut value = request(
            holdings(&[
                ("WORLD", "Equity", "6000"),
                ("EAST", "Equity", "2000"),
                ("BONDS", "Bond", "2000"),
            ]),
            json!([
                lot(0, "EAST", "20", "100", "2010"),
                lot(1, "EAST", "20", "100", "1500")
            ]),
        );
        value["lots"][0]["acquired"] = json!(acquired);
        value["cash_needed_usd"] = json!("1900");
        value["review"] = json!(false);
        run(value)
    };
    assert_eq!(sold(&stock("2020-01-02")), [(0, d("9"), Reason::Cash)]);
    let barred = stock("2026-06-20");
    assert_eq!(sold(&barred), [(1, d("9"), Reason::Cash)]);
    assert_eq!(cash(&barred), (d("900"), Decimal::ZERO));
}

#[test]
fn a_security_held_only_under_one_share_is_exited_when_a_walk_reaches_it() {
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "6000"),
            ("EAST", "Equity", "2000"),
            ("BONDS", "Bond", "2000"),
        ]),
        json!([
            lot(0, "WORLD", "5", "50", "250"),
            lot(1, "EAST", "0.4", "100", "40"),
            lot(2, "WORLD", "2", "50", "150"),
            bond(3, "0.3", "7.5")
        ]),
    );
    value["cash_needed_usd"] = json!("1900");
    value["review"] = json!(false);
    let basket = run(value);
    // The bond fund is held only in part of a share: the bond walk exits it.
    // The stock walk takes the lots with a whole share first, closest to
    // their cost, lot 2 exiting WORLD; then lot 1 of EAST, under one share,
    // whose sale exits EAST, though it is at its cost. The walks run out.
    assert_eq!(
        sold(&basket),
        [
            (3, d("0.3"), Reason::Cash),
            (0, d("5"), Reason::Cash),
            (2, d("2"), Reason::Cash),
            (1, d("0.4"), Reason::Cash)
        ]
    );
    assert!(basket.exhausted.stock && basket.exhausted.bonds);
}

#[test]
fn what_the_offered_lots_cannot_raise_is_reported_and_not_refused() {
    // The bond fund's only lot goes in full, its part of a share included.
    let basket = run(steady("100", "1800", json!([bond(0, "20.5", "500")])));
    assert_eq!(sold(&basket), [(0, d("20.5"), Reason::Cash)]);
    assert_eq!(cash(&basket), (d("512.5"), d("387.5")));
    // With nothing on offer nothing is raised.
    let basket = run(steady("100", "1800", json!([])));
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(cash(&basket), (Decimal::ZERO, d("900")));
    // A lot the gate holds back is not on offer.
    let basket = run(steady("100", "1800", json!([bond(0, "60", "1510")])));
    assert!(basket.sells.is_empty());
    assert_eq!(cash(&basket), (Decimal::ZERO, d("900")));
}

#[test]
fn a_run_that_is_not_a_review_sells_only_for_cash() {
    // Stock is 9,000 of 10,000 and the lot is at its cost: a review sells it.
    assert!(sells(east("5000")));
    let mut value = east("5000");
    value["review"] = json!(false);
    let basket = run(value.clone());
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(basket.measures.band_usd, Decimal::ZERO);
    assert_eq!(basket.measures.band_shortfall_usd, d("900"));
    // 250 more than the 1,000 on hand is needed: three shares, and no purchase.
    value["cash_needed_usd"] = json!("1250");
    let basket = run(value);
    assert_eq!(sold(&basket), [(0, d("3"), Reason::Cash)]);
    assert!(basket.buys.is_empty());
    assert_eq!(cash(&basket), (d("300"), Decimal::ZERO));
    assert_eq!(basket.measures.stock_after_usd, d("8700"));
}

#[test]
fn above_the_band_the_stock_sold_counts_toward_the_raise_and_the_bond_purchase_shrinks() {
    // The band sells nine shares, 900, of a lot that is not cheap.
    let mut value = request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([lot(0, "EAST", "50", "100", "2500")]),
    );
    assert_eq!(bought(&run(value.clone())), [("BONDS", d("36"))]);
    // 300 more than the 1,000 on hand is needed: nothing more is sold, and 600
    // buys 23 bond shares at their limit of 25.50.
    value["cash_needed_usd"] = json!("1300");
    let basket = run(value.clone());
    assert_eq!(sold(&basket), [(0, d("9"), Reason::Band)]);
    assert_eq!(bought(&basket), [("BONDS", d("23"))]);
    assert_eq!(cash(&basket), (d("313.5"), Decimal::ZERO));
    // The raise moves 300 from bonds-to-be to cash and leaves the household
    // at 10,000: stock ends at 8,100, the destination of that household.
    assert_eq!(basket.measures.household_usd, d("10000"));
    assert_eq!(basket.measures.stock_after_usd, d("8100"));
    assert_eq!(basket.measures.band_shortfall_usd, Decimal::ZERO);
    // A raise the band's sale cannot meet, with no bond lot on offer, sells
    // six more shares of the lot, which stays one row, and nothing is bought.
    // Stock ends 400 under the lower destination of 7,900.
    value["cash_needed_usd"] = json!("2500");
    let basket = run(value.clone());
    assert_eq!(sold(&basket), [(0, d("15"), Reason::Band)]);
    assert!(basket.buys.is_empty());
    assert_eq!(cash(&basket), (d("1500"), Decimal::ZERO));
    assert_eq!(basket.measures.stock_after_usd, d("7500"));
    assert_eq!(basket.measures.band_shortfall_usd, d("400"));
    // With a bond lot on offer the rest comes from bonds, and stock stays at
    // its destination.
    value["lots"] = json!([lot(0, "EAST", "50", "100", "2500"), bond(1, "40", "950")]);
    let basket = run(value);
    assert_eq!(
        sold(&basket),
        [(0, d("9"), Reason::Band), (1, d("24"), Reason::Cash)]
    );
    assert!(basket.buys.is_empty());
    assert_eq!(cash(&basket), (d("1500"), Decimal::ZERO));
    assert_eq!(basket.measures.stock_after_usd, d("8100"));
    assert_eq!(basket.measures.band_shortfall_usd, Decimal::ZERO);
}

#[test]
fn below_the_band_the_raise_is_added_to_the_bond_sale_and_the_stock_purchase_is_not_smaller() {
    // Stock is 7,000 of 10,000, and the band sells 900 of bonds for stock.
    let below = |cash: &str, needed: &str, lots: Value| {
        let mut value = request(
            holdings(&[("WORLD", "Equity", "7000"), ("BONDS", "Bond", "3000")]),
            lots,
        );
        value["cash_usd"] = json!(cash);
        value["cash_needed_usd"] = json!(needed);
        run(value)
    };
    let two = || json!([bond(0, "60", "1400"), bond(1, "60", "1425")]);
    // With the 1,300 to keep on hand, 900 buys 17 shares at their limit of 51.
    let at_keep = below("1300", "1300", two());
    assert_eq!(sold(&at_keep), [(1, d("36"), Reason::Band)]);
    assert_eq!(bought(&at_keep), [("WORLD", d("17"))]);
    // With 300 of it missing, twelve more bond shares are sold, and the same
    // stock is bought: it ends where it does with the cash on hand.
    let basket = below("1000", "1300", two());
    assert_eq!(sold(&basket), [(1, d("48"), Reason::Band)]);
    assert_eq!(bought(&basket), bought(&at_keep));
    assert_eq!(cash(&basket), (d("333"), Decimal::ZERO));
    assert_eq!(basket.measures.stock_after_usd, d("7850"));
    assert_eq!(
        basket.measures.band_shortfall_usd,
        at_keep.measures.band_shortfall_usd
    );
    // The first lot runs out and the next bond lot is sold for the rest.
    let basket = below("1000", "1700", two());
    assert_eq!(
        sold(&basket),
        [(1, d("60"), Reason::Band), (0, d("4"), Reason::Cash)]
    );
    assert_eq!(bought(&basket), bought(&at_keep));
    // The raise pays its own fees: the band's 36 shares bring 898.10 after
    // 1.00 and 0.90, and 49 shares bring 300.00 more (1,225.00 less 1.00 and
    // 1.22 (1.225 to the even cent) is 1,222.78; 48 shares would bring 299.70).
    let fees = |cash: &str| {
        let mut value = request(
            holdings(&[("WORLD", "Equity", "7000"), ("BONDS", "Bond", "3000")]),
            two(),
        );
        value["cash_usd"] = json!(cash);
        value["cash_needed_usd"] = json!("1300");
        value["rebalancing_rule"]["fees"] = json!({"commission_per_share": "0.01", "min_commission": "1", "spread_rate": "0.001", "limit_buffer": "0.02"});
        run(value)
    };
    let (at_keep, raised) = (fees("1300"), fees("1000"));
    assert_eq!(sold(&at_keep), [(1, d("36"), Reason::Band)]);
    assert_eq!(sold(&raised), [(1, d("49"), Reason::Band)]);
    // The purchase is no smaller. The 49th share leaves 922.78 for it, which
    // an 18th share of the 900 the band asked for fits: 918.00, 1.00 and 0.90.
    assert_eq!(bought(&at_keep), [("WORLD", d("17"))]);
    assert_eq!(bought(&raised), [("WORLD", d("18"))]);
    assert_eq!(raised.measures.cash_short_usd, Decimal::ZERO);
}

#[test]
fn below_the_band_when_the_bonds_run_out_the_cash_comes_before_the_stock_purchase() {
    // Stock is 7,000 of 10,000 and the band asks for 900 of stock, but only
    // 40 bond shares, 1,000, are on offer, beside a stock lot at its cost.
    let below = |needed: &str| {
        let mut value = request(
            holdings(&[("WORLD", "Equity", "7000"), ("BONDS", "Bond", "3000")]),
            json!([bond(0, "40", "950"), lot(1, "EAST", "30", "100", "3000")]),
        );
        value["cash_needed_usd"] = json!(needed);
        run(value)
    };
    // 300 is missing: it is kept from the 1,000, and 700 buys 13 shares at 51.
    // No stock is sold to buy stock. Stock ends 250 short of its destination.
    let basket = below("1300");
    assert_eq!(sold(&basket), [(0, d("40"), Reason::Band)]);
    assert_eq!(bought(&basket), [("WORLD", d("13"))]);
    assert_eq!(cash(&basket), (d("337"), Decimal::ZERO));
    assert_eq!(basket.measures.stock_after_usd, d("7650"));
    assert_eq!(basket.measures.band_shortfall_usd, d("250"));
    // 1,500 is missing: all the bonds and five shares of stock are sold for
    // it, and nothing is bought.
    let basket = below("2500");
    assert_eq!(
        sold(&basket),
        [(0, d("40"), Reason::Band), (1, d("5"), Reason::Cash)]
    );
    assert!(basket.buys.is_empty());
    assert_eq!(cash(&basket), (d("1500"), Decimal::ZERO));
    assert_eq!(basket.measures.band_shortfall_usd, d("1400"));
    // 5,000 is missing and the lots bring 4,000: the rest is reported.
    let basket = below("6000");
    assert!(basket.buys.is_empty());
    assert_eq!(cash(&basket), (d("4000"), d("1000")));
}

#[test]
fn an_excess_sale_still_buys_the_benchmark_fund_and_bonds_cover_the_raise() {
    // Inside the band, 2,000 of EAST at its cost is excess and is exchanged
    // for the benchmark fund.
    let excess = |cash: &str, bonds: &str| {
        let mut value = request(
            holdings(&[
                ("WORLD", "Equity", "6000"),
                ("EAST", "Equity", "2000"),
                ("BONDS", "Bond", "2000"),
            ]),
            json!([lot(0, "EAST", "20", "100", "2000"), bond(1, bonds, "1500")]),
        );
        value["lots"][1]["basis_usd"] = json!((d(bonds) * d("24")).to_string());
        value["cash_usd"] = json!(cash);
        value["cash_needed_usd"] = json!("1300");
        run(value)
    };
    // With the 1,300 to keep on hand, the 2,000 buys 39 shares at their limit of 51.
    let at_keep = excess("1300", "60");
    assert_eq!(sold(&at_keep), [(0, d("20"), Reason::Excess)]);
    assert_eq!(bought(&at_keep), [("WORLD", d("39"))]);
    assert_eq!(at_keep.measures.stock_after_usd, d("7950"));
    // With 300 of it missing, twelve bond shares are sold for the cash and the
    // same stock is bought.
    let basket = excess("1000", "60");
    assert_eq!(
        sold(&basket),
        [(0, d("20"), Reason::Excess), (1, d("12"), Reason::Cash)]
    );
    assert_eq!(bought(&basket), bought(&at_keep));
    assert_eq!(cash(&basket), (d("311"), Decimal::ZERO));
    assert_eq!(basket.measures.stock_after_usd, d("7950"));
    assert_eq!(basket.measures.band_shortfall_usd, Decimal::ZERO);
    // Only four bond shares, 100, are on offer: the cash comes first, and
    // 1,800 buys 35 shares. Stock ends at 7,750, 50 under its lower trigger.
    let basket = excess("1000", "4");
    assert_eq!(
        sold(&basket),
        [(0, d("20"), Reason::Excess), (1, d("4"), Reason::Cash)]
    );
    assert_eq!(bought(&basket), [("WORLD", d("35"))]);
    assert_eq!(cash(&basket), (d("315"), Decimal::ZERO));
    assert_eq!(basket.measures.stock_after_usd, d("7750"));
    assert_eq!(basket.measures.band_shortfall_usd, d("50"));
}

#[test]
fn above_the_band_the_raise_takes_the_bond_purchase_and_not_the_excess_exchange() {
    // The band sells a lot at its cost whole, 2,000 against the 900 it needs,
    // and the excess sells 3,000 more: 900 is for bonds and 4,100 for stock.
    let above = |cash: &str| {
        let mut value = request(
            holdings(&[
                ("WORLD", "Equity", "4000"),
                ("EAST", "Equity", "5000"),
                ("BONDS", "Bond", "1000"),
            ]),
            json!([
                lot(0, "EAST", "30", "100", "2900"),
                lot(1, "EAST", "20", "100", "2000"),
            ]),
        );
        value["cash_usd"] = json!(cash);
        value["cash_needed_usd"] = json!("1300");
        run(value)
    };
    let at_keep = above("1300");
    assert_eq!(bought(&at_keep), [("BONDS", d("36")), ("WORLD", d("80"))]);
    // With 300 missing nothing more is sold: 600 buys 23 bond shares, and the
    // same stock is bought.
    let basket = above("1000");
    assert_eq!(sold(&basket), sold(&at_keep));
    assert_eq!(bought(&basket), [("BONDS", d("23")), ("WORLD", d("80"))]);
    assert_eq!(basket.measures.cash_short_usd, Decimal::ZERO);
    assert_eq!(
        basket.measures.stock_after_usd,
        at_keep.measures.stock_after_usd
    );
}

#[test]
fn a_run_that_can_buy_nothing_is_not_held_to_purchases_it_will_not_make() {
    // 900 is missing, and the one bond lot is at a loss of 10 with nothing
    // acquired near the order.
    let short = |review: bool| {
        let mut value = steady("100", "1800", json!([bond(0, "60", "1510")]));
        value["review"] = json!(review);
        value
    };
    // A review can buy the bond fund, so the lot is held back.
    let review = run(short(true));
    assert!(review.sells.is_empty());
    assert_eq!(cash(&review), (Decimal::ZERO, d("900")));
    // A run that only raises cash buys nothing, and sells it.
    let cash_run = run(short(false));
    assert_eq!(sold(&cash_run), [(0, d("36"), Reason::Cash)]);
    assert!(cash_run.buys.is_empty());
    assert_eq!(cash(&cash_run), (d("900"), Decimal::ZERO));
    // An acquisition of the fund ten days before the order still holds it back.
    let mut near = short(false);
    near["other_acquisitions"] =
        json!([{"symbol": "BONDS", "pool": null, "acquired": "2026-06-20"}]);
    assert!(run(near).sells.is_empty());
    // A loss realized on a fund ten days ago bars it from a review, which
    // still holds the lot back beside the bond fund it can buy; the cash run,
    // which buys nothing, names no fund and sells the lot.
    let mut value = short(true);
    value["recent_losses"] = json!({"WORLD": ["2026-06-20"]});
    let basket = run(value.clone());
    assert_eq!(barred(&basket), [("WORLD", "2026-07-21".into())]);
    assert!(basket.sells.is_empty());
    value["review"] = json!(false);
    let basket = run(value);
    assert!(basket.barred.is_empty());
    assert_eq!(sold(&basket), [(0, d("36"), Reason::Cash)]);
    // A fund that is not tradable refuses a review and not the cash run.
    let mut value = short(true);
    value["non_tradable"] = json!(["WORLD"]);
    let error = propose(serde_json::from_value(value.clone()).unwrap()).unwrap_err();
    assert!(
        error.starts_with("WORLD cannot be bought: it is not tradable"),
        "{error}"
    );
    value["review"] = json!(false);
    assert_eq!(sold(&run(value)), [(0, d("36"), Reason::Cash)]);
    // Spare cash the section says to invest is a purchase: the bond fund is
    // barred, and the spare cash it would have bought stays cash. With
    // invest_cash off there is no purchase to bar.
    let mut spare = steady("0", "0", json!([]));
    spare["review"] = json!(false);
    spare["recent_losses"] = json!({"BONDS": ["2026-06-20"]});
    let basket = run(spare.clone());
    assert!(basket.buys.is_empty() && basket.barred.is_empty());
    spare["rebalancing_rule"]["invest_cash"] = json!(true);
    let basket = run(spare.clone());
    assert_eq!(barred(&basket), [("BONDS", "2026-07-21".into())]);
    assert!(basket.buys.is_empty());
    assert_eq!(to_funds(&basket), (Decimal::ZERO, Decimal::ZERO));
    spare["recent_losses"] = json!({});
    assert_eq!(bought(&run(spare)), [("BONDS", d("39"))]);
}

fn invested(mut value: Value) -> Basket {
    value["rebalancing_rule"]["invest_cash"] = json!(true);
    run(value)
}

fn to_funds(basket: &Basket) -> (Decimal, Decimal) {
    (
        basket.measures.cash_to_stock_usd,
        basket.measures.cash_to_bond_usd,
    )
}

#[test]
fn spare_cash_buys_the_benchmark_fund_up_to_the_target_and_then_the_bond_fund() {
    // On target with 1,000 of cash and nothing to keep. Left alone unless the
    // section says to invest it; then all of it is for bonds, and 39 shares fit
    // at their limit of 25.50.
    let on_target = steady("0", "0", json!([]));
    let off = run(on_target.clone());
    assert!(off.buys.is_empty());
    assert_eq!(to_funds(&off), (Decimal::ZERO, Decimal::ZERO));
    for review in [true, false] {
        let mut value = on_target.clone();
        value["review"] = json!(review);
        let basket = invested(value);
        assert!(basket.sells.is_empty());
        assert_eq!(bought(&basket), [("BONDS", d("39"))]);
        assert_eq!(to_funds(&basket), (Decimal::ZERO, d("1000")));
        assert_eq!(cash(&basket), (Decimal::ZERO, Decimal::ZERO));
    }
    // Stock is 7,900 of 10,000, inside the band and 100 under the target: 100
    // is for stock and 900 for bonds. Bonds are sized first, at 918.00, and the
    // 82.00 left buys one share of stock at its limit of 51.
    let basket = invested(request(
        holdings(&[("WORLD", "Equity", "7900"), ("BONDS", "Bond", "2100")]),
        json!([]),
    ));
    assert_eq!(to_funds(&basket), (d("100"), d("900")));
    assert_eq!(bought(&basket), [("BONDS", d("36")), ("WORLD", d("1"))]);
    assert_eq!(basket.measures.stock_after_usd, d("7950"));
    // A reserve of 300 and 200 needed leave 500 spare: 19 bond shares, 484.50.
    let basket = invested(steady("300", "200", json!([])));
    assert_eq!(to_funds(&basket), (Decimal::ZERO, d("500")));
    assert_eq!(bought(&basket), [("BONDS", d("19"))]);
}

#[test]
fn below_the_band_spare_cash_buys_stock_before_any_bond_lot_is_sold() {
    // Stock is 7,000 of 10,000: the band asks for 900 of stock.
    let below = |cash: &str| {
        let mut value = request(
            holdings(&[("WORLD", "Equity", "7000"), ("BONDS", "Bond", "3000")]),
            json!([bond(0, "60", "1400"), bond(1, "60", "1425")]),
        );
        value["cash_usd"] = json!(cash);
        value
    };
    assert_eq!(sold(&run(below("1000"))), [(1, d("36"), Reason::Band)]);
    // 1,000 spare covers the band's 900 and the 100 up to the target: no bond
    // is sold, and 19 shares fit at their limit of 51.
    let basket = invested(below("1000"));
    assert!(basket.sells.is_empty());
    assert_eq!(bought(&basket), [("WORLD", d("19"))]);
    assert_eq!(to_funds(&basket), (d("1000"), Decimal::ZERO));
    assert_eq!(basket.measures.band_usd, d("900"));
    assert_eq!(basket.measures.stock_after_usd, d("7950"));
    assert_eq!(basket.measures.band_shortfall_usd, Decimal::ZERO);
    // 500 spare leaves 400 for the bonds to pay.
    let basket = invested(below("500"));
    assert_eq!(sold(&basket), [(1, d("16"), Reason::Band)]);
    assert_eq!(bought(&basket), [("WORLD", d("17"))]);
    assert_eq!(to_funds(&basket), (d("500"), Decimal::ZERO));
    assert_eq!(basket.measures.band_usd, d("900"));
}

/// The cash at the close in whole cents, at the limit prices and at the
/// marks, booked by the proved plan from the basket's own rows.
fn closing_cash(request: &Request, basket: &Basket) -> (u64, u64) {
    use crate::cash_rows::{Schedule, Sold, quote, sale_rows};
    use portfolio::units::{cents, to_cents};

    let fees = &request.rebalancing_rule.fees;
    let schedule = Schedule {
        min_commission: fees.min_commission,
        commission_per_share: fees.commission_per_share,
        spread_rate: fees.spread_rate,
    };
    let offered = |reference: usize| {
        request
            .lots
            .iter()
            .find(|lot| lot.lot == reference)
            .unwrap()
    };
    let sold: Vec<_> = basket
        .sells
        .iter()
        .map(|sale| Sold {
            slot: sale.lot,
            symbol: &offered(sale.lot).symbol,
            held: offered(sale.lot).quantity,
            quantity: sale.shares,
            price: offered(sale.lot).price_usd,
        })
        .collect();
    let book = sale_rows(&sold, &schedule).unwrap();
    let mut spread = to_cents(book.spread).unwrap();
    let mut buys = vec![];
    for buy in &basket.buys {
        let shares = buy.shares.to_u64().unwrap();
        let (row, extra) = cash::price(
            &quote(
                buys.len() + 1,
                buy.mark,
                to_cents(buy.limit).unwrap(),
                shares,
            )
            .unwrap(),
            &schedule.charges().unwrap(),
            shares,
        )
        .unwrap();
        spread += extra;
        buys.push(row);
    }
    let plan = cash::plan(0, 1, 1, &book.rows, &buys, spread).unwrap();
    let after_sales = cents(request.cash_usd).unwrap() + plan.gross - plan.commissions - spread;
    (after_sales - plan.limits, after_sales - plan.marked)
}

/// An invented household as `screened` makes them, with a reserve, cash needed
/// beyond it, and the review and the investing of spare cash on or off. Every
/// amount of cash is in whole cents.
fn cash_book(rng: &mut Rng) -> Value {
    let mut value = screened(rng);
    let cents = |rng: &mut Rng, ceiling: u64| Decimal::new(rng.between(0, ceiling * 100) as i64, 2);
    value["cash_usd"] = json!(cents(rng, 3_000).to_string());
    value["rebalancing_rule"]["min_cash_reserve"] = json!(cents(rng, 1_500).to_string());
    value["cash_needed_usd"] = json!(
        match rng.between(0, 3) {
            0 => Decimal::ZERO,
            1 => cents(rng, 800),
            _ => cents(rng, 4_000),
        }
        .to_string()
    );
    value["review"] = json!(rng.between(0, 2) > 0);
    value["rebalancing_rule"]["invest_cash"] = json!(rng.between(0, 1) == 1);
    value
}

#[test]
fn every_basket_keeps_the_cash_to_keep_or_reports_what_it_is_short() {
    use portfolio::units::cents;

    let mut rng = Rng(41);
    let (mut baskets, mut raised, mut still_short, mut counted_first) = (0, 0, 0, 0);
    let (mut invested, mut cash_runs, mut cash_run_purchases) = (0, 0, 0);
    for case in 0..8_000 {
        let value = cash_book(&mut rng);
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        let Ok(basket) = propose(serde_json::from_value(value.clone()).unwrap()) else {
            continue;
        };
        baskets += 1;
        let section = &request.rebalancing_rule;
        let keep = section.min_cash_reserve + request.cash_needed_usd;
        let (keep_cents, opening) = (cents(keep).unwrap(), cents(request.cash_usd).unwrap());
        let (short, spare) = (request.cash_usd < keep, request.cash_usd > keep);
        let measures = &basket.measures;
        let (at_limits, at_marks) = closing_cash(&request, &basket);
        let for_cash = basket
            .sells
            .iter()
            .filter(|sale| sale.reason == Reason::Cash)
            .count();

        // The cash that closes, at the limit prices, is at least the cash to
        // keep whenever nothing is reported short.
        if measures.cash_short_usd == Decimal::ZERO {
            assert!(at_limits >= keep_cents, "case {case}: {value}");
        }
        // No purchase is paid out of the cash to keep, in either cash view.
        if !basket.buys.is_empty() {
            assert!(
                at_limits >= keep_cents && at_marks >= keep_cents,
                "case {case}: {value}"
            );
        }
        assert!(at_limits >= opening.min(keep_cents), "case {case}: {value}");
        // The two measures are the booked figures, and together cover what
        // the account opened short of.
        if short {
            assert_eq!(
                measures.cash_raised_usd,
                from_cents(at_limits - opening),
                "case {case}: {value}"
            );
            assert_eq!(
                measures.cash_short_usd,
                from_cents(keep_cents.saturating_sub(at_limits)),
                "case {case}: {value}"
            );
            assert!(
                measures.cash_raised_usd + measures.cash_short_usd >= keep - request.cash_usd,
                "case {case}: {value}"
            );
        } else {
            assert_eq!(
                (measures.cash_raised_usd, measures.cash_short_usd, for_cash),
                (Decimal::ZERO, Decimal::ZERO, 0),
                "case {case}: {value}"
            );
        }
        // Spare cash is spent only when the section says so, and none of it
        // on a barred fund.
        let to_funds = measures.cash_to_stock_usd + measures.cash_to_bond_usd;
        if section.invest_cash && spare && basket.barred.is_empty() {
            assert_eq!(to_funds, request.cash_usd - keep, "case {case}: {value}");
        } else if section.invest_cash && spare {
            assert!(to_funds <= request.cash_usd - keep, "case {case}: {value}");
            for (fund, part) in [
                (&section.stock_fund, measures.cash_to_stock_usd),
                (&section.bond_fund, measures.cash_to_bond_usd),
            ] {
                if basket.barred.iter().any(|b| b.symbol == *fund) {
                    assert_eq!(part, Decimal::ZERO, "case {case}: {value}");
                }
            }
        } else {
            assert_eq!(to_funds, Decimal::ZERO, "case {case}: {value}");
        }
        // What is still short is short of lots: every whole share the rule
        // could sell has been sold.
        if measures.cash_short_usd > Decimal::ZERO {
            let mut rest: Request = serde_json::from_value(value.clone()).unwrap();
            // Those the first asking holds back, and the second beside them.
            let screen = screen_of(&rest, &sheltered_plan(&rest).unwrap());
            let [first, second] = [false, true]
                .map(|alone| screen.held_back(&rest, rest.lots.iter(), alone).unwrap());
            rest.lots.retain(|lot| !first.contains(&lot.lot));
            let (wait, _) = waiting(&rest, &screen).unwrap();
            for lot in rest.lots.iter().filter(|lot| !wait.contains(&lot.lot)) {
                let shares: Decimal = basket
                    .sells
                    .iter()
                    .filter(|sale| sale.lot == lot.lot)
                    .map(|sale| sale.shares)
                    .sum();
                if shares > Decimal::ZERO || !second.contains(&lot.lot) {
                    assert_eq!(shares, lot.quantity.floor(), "case {case}: {value}");
                }
            }
            assert!(basket.buys.is_empty(), "case {case}: {value}");
        }
        // A run that is not a review sells only for cash, and buys only with
        // spare cash the section says to invest.
        if !request.review {
            cash_runs += 1;
            assert_eq!(for_cash, basket.sells.len(), "case {case}: {value}");
            assert!(
                basket.buys.is_empty() || (section.invest_cash && spare),
                "case {case}: {value}"
            );
            assert_eq!(measures.band_usd, Decimal::ZERO, "case {case}: {value}");
            cash_run_purchases += usize::from(!basket.buys.is_empty());
        }
        // The wash-sale gate's two proved checks pass.
        assert_eq!(
            proved_checks(&request, &basket),
            ((0, 0), (0, 0)),
            "case {case}: {value}"
        );
        raised += usize::from(for_cash > 0 && measures.cash_short_usd == Decimal::ZERO);
        still_short += usize::from(measures.cash_short_usd > Decimal::ZERO);
        counted_first += usize::from(short && for_cash == 0 && !basket.sells.is_empty());
        invested += usize::from(to_funds > Decimal::ZERO && !basket.buys.is_empty());
    }
    println!(
        "{baskets} baskets, {raised} raised, {still_short} still short, {counted_first} short with no sale for \
         cash alone, {invested} invested, {cash_runs} cash runs of which \
         {cash_run_purchases} bought"
    );
    assert!(
        baskets > 4_000 && raised > 500 && still_short > 300 && counted_first > 100,
        "{baskets} baskets, {raised} raised, {still_short} still short, {counted_first} short with no sale for \
         cash alone"
    );
    assert!(
        invested > 500 && cash_runs > 1_000 && cash_run_purchases > 150,
        "{invested} invested, {cash_runs} cash runs of which {cash_run_purchases} bought"
    );
}

/// A sheltered account: its stock fund and bond fund with their values, and
/// its cash, with no purchase on record.
fn account(
    reference: usize,
    name: &str,
    stock: (&str, &str),
    bond: (&str, &str),
    cash: &str,
) -> Value {
    json!({"account": reference, "name": name,
           "stock": {"symbol": stock.0, "value_usd": stock.1},
           "bond": {"symbol": bond.0, "value_usd": bond.1},
           "cash_usd": cash, "last_bought": {"stock": null, "bond": null},
           "withholding_rate": "0"})
}

/// The household's holdings: the taxable account's rows and every sheltered
/// account's funds and cash, one row a symbol and class.
fn household(taxable: &[(&str, &str, &str)], accounts: &Value) -> Value {
    let mut rows: Vec<(String, String, Decimal)> = vec![];
    let mut add = |symbol: &str, class: &str, value: Decimal| match rows
        .iter_mut()
        .find(|row| row.0 == symbol && row.1 == class)
    {
        Some(row) => row.2 += value,
        None => rows.push((symbol.into(), class.into(), value)),
    };
    for (symbol, class, value) in taxable {
        add(symbol, class, d(value));
    }
    for account in accounts.as_array().unwrap() {
        let figure = |value: &Value| d(value.as_str().unwrap());
        add(
            account["stock"]["symbol"].as_str().unwrap(),
            "Equity",
            figure(&account["stock"]["value_usd"]),
        );
        add(
            account["bond"]["symbol"].as_str().unwrap(),
            "Bond",
            figure(&account["bond"]["value_usd"]),
        );
        add("USD", "Cash", figure(&account["cash_usd"]));
    }
    rows.iter()
        .filter(|row| row.2 > Decimal::ZERO || row.1 != "Cash")
        .map(|(symbol, class, value)| json!({"symbol": symbol, "asset_class": class, "value_usd": value.to_string()}))
        .collect()
}

/// An invented policy of 60 percent stock, traded below 55 percent to 57 and
/// above 66 percent to 63, with its own sale prices.
fn sixty(value: &mut Value) {
    value["projection"]["allocation"] =
        json!({"equity": "0.6", "bond": "0.4", "reit": "0", "cash": "0"});
    let section = &mut value["rebalancing_rule"];
    section["target"] = json!("0.6");
    section["band"] = json!({"lower_trigger": "0.55", "lower_destination": "0.57",
                             "upper_destination": "0.63", "upper_trigger": "0.66"});
    section["max_gain_per_excess"] = json!("0.3");
    section["min_excess_share"] = json!("0.15");
}

/// A household under the sixty-percent policy with these taxable holdings and
/// lots, these sheltered accounts and these orders.
fn sheltered(
    taxable: &[(&str, &str, &str)],
    lots: Value,
    accounts: Value,
    buy: &[&str],
    sell: &[&str],
) -> Value {
    let mut value = request(household(taxable, &accounts), lots);
    sixty(&mut value);
    value["sheltered"] = accounts;
    value["rebalancing_rule"]["sheltered"] =
        json!({"buy_stock_order": buy, "sell_stock_order": sell});
    value
}

fn exchanged(basket: &Basket) -> Vec<(usize, &str, Decimal, Decimal, Decimal)> {
    basket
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
        .collect()
}

/// Stock is 8,500 of 11,500 (about 73.9 percent): above the upper trigger of
/// 66 percent, the band sells 1,255 to reach 63 percent, 7,245. The RRSP holds
/// EAST, all company c; the TFSA holds the benchmark WORLD.
fn above(world: &str, tfsa_world: &str, tfsa_notes: &str, sell: &[&str]) -> Value {
    sheltered(
        &[("WORLD", "Equity", world), ("BONDS", "Bond", "1000")],
        json!([lot(
            0,
            "WORLD",
            &(d(world) / d("50")).to_string(),
            "50",
            "4000"
        )]),
        json!([
            account(3, "RRSP", ("EAST", "2000"), ("NOTES", "1000"), "500"),
            account(8, "TFSA", ("WORLD", tfsa_world), ("NOTES", tfsa_notes), "0")
        ]),
        &[],
        sell,
    )
}

#[test]
fn above_the_band_the_sheltered_accounts_sell_stock_first_in_their_order() {
    // The TFSA first: it holds 1,500 of stock, enough for the whole 1,255, and
    // the RRSP only sweeps its 500 of cash into its bond fund. Nothing is left
    // for the taxable account.
    let basket = run(above("5000", "1500", "500", &["TFSA", "RRSP"]));
    assert_eq!(
        exchanged(&basket),
        [
            (3, "RRSP", Decimal::ZERO, d("500"), d("-500")),
            (8, "TFSA", d("-1255"), d("1255"), Decimal::ZERO)
        ]
    );
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    let measures = &basket.measures;
    assert_eq!(
        (measures.band_usd, measures.sheltered_usd),
        (d("1255"), d("-1255"))
    );
    assert_eq!(measures.stock_after_usd, d("7245"));
    assert_eq!(measures.band_shortfall_usd, Decimal::ZERO);
    // The benchmark leaves every company where it was against its target:
    // company c is still 1,600 above.
    assert_eq!(measures.drift_before_usd, d("1600"));
    assert_eq!(measures.drift_after_usd, d("1600"));
    // The RRSP first: its EAST is sold, and its cash and the proceeds buy NOTES.
    // Company c falls by the 1,255 sold and rises by its fifth of the 1,255
    // less in stock: 1,600 - 1,255 + 251.
    let basket = run(above("5000", "1500", "500", &["RRSP", "TFSA"]));
    assert_eq!(
        exchanged(&basket),
        [(3, "RRSP", d("-1255"), d("1755"), d("-500"))]
    );
    assert_eq!(basket.measures.drift_after_usd, d("596"));
    assert_eq!(
        basket.measures.largest_excess_after,
        Some(Excess {
            company: "co:c".into(),
            usd: d("596")
        })
    );
}

#[test]
fn the_taxable_band_acts_only_on_what_the_sheltered_accounts_leave() {
    // The TFSA holds 700 of stock: the taxable account sells the other 555, in
    // 12 whole shares of WORLD at 50. With no order it sells all 1,255, in 26.
    // The RRSP, in no order, invests its 500 of cash in its bond fund, stock
    // being above the target, and takes no part in the shift.
    let basket = run(above("5800", "700", "500", &["TFSA"]));
    let rrsp = (3, "RRSP", Decimal::ZERO, d("500"), d("-500"));
    assert_eq!(
        exchanged(&basket),
        [rrsp, (8, "TFSA", d("-700"), d("700"), Decimal::ZERO)]
    );
    assert_eq!(sold(&basket), [(0, d("12"), Reason::Band)]);
    assert_eq!(basket.measures.sheltered_usd, d("-700"));
    assert_eq!(basket.measures.band_usd, d("1255"));
    // The bond purchase is the 555 the band still asked for: 22 shares at 25,
    // and the other 50 of the 600 buys one share of WORLD.
    assert_eq!(bought(&basket), [("BONDS", d("22")), ("WORLD", d("1"))]);
    let alone = run(above("5800", "700", "500", &[]));
    assert_eq!(exchanged(&alone), [rrsp]);
    assert_eq!(alone.measures.sheltered_usd, Decimal::ZERO);
    assert_eq!(sold(&alone), [(0, d("26"), Reason::Band)]);
}

/// The household above its band with no sheltered order, its RRSP holding
/// `east` of EAST, `notes` of NOTES and `cash`.
fn unnamed(east: &str, notes: &str, cash: &str) -> Value {
    sheltered(
        &[("WORLD", "Equity", "5800"), ("BONDS", "Bond", "1000")],
        json!([lot(0, "WORLD", "116", "50", "4000")]),
        json!([account(3, "RRSP", ("EAST", east), ("NOTES", notes), cash)]),
        &[],
        &[],
    )
}

/// A household with taxable WORLD of 2,600 and BONDS of 2,400, both on offer,
/// and these sheltered accounts in no order.
fn toward(accounts: Value) -> Value {
    sheltered(
        &[("WORLD", "Equity", "2600"), ("BONDS", "Bond", "2400")],
        json!([bond(0, "96", "2400"), lot(1, "WORLD", "52", "50", "2600")]),
        accounts,
        &[],
        &[],
    )
}

/// An RRSP of EAST 2,400 and NOTES 2,000, and a TFSA of WORLD 2,000 and NOTES
/// 1,000, each with 1,500 of cash, in the order given.
fn two_unnamed(rrsp_first: bool) -> Value {
    let rrsp = account(3, "RRSP", ("EAST", "2400"), ("NOTES", "2000"), "1500");
    let tfsa = account(8, "TFSA", ("WORLD", "2000"), ("NOTES", "1000"), "1500");
    toward(if rrsp_first {
        json!([rrsp, tfsa])
    } else {
        json!([tfsa, rrsp])
    })
}

#[test]
fn a_review_first_invests_the_cash_of_an_account_no_order_names_toward_the_target() {
    // Stock is 5,000 of 10,000, below the lower trigger of 55 percent and 1,000
    // short of the target. The RRSP's 600 buys EAST before the band reads the
    // household, which is then at 56 percent, inside the band: nothing else
    // trades.
    let rrsp = |cash: &str| {
        json!([account(
            3,
            "RRSP",
            ("EAST", "2400"),
            ("NOTES", "2000"),
            cash
        )])
    };
    let basket = run(toward(rrsp("600")));
    assert_eq!(
        exchanged(&basket),
        [(3, "RRSP", d("600"), Decimal::ZERO, d("-600"))]
    );
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    let measures = &basket.measures;
    assert_eq!(
        (
            measures.stock_before_usd,
            measures.band_usd,
            measures.sheltered_usd
        ),
        (d("5000"), Decimal::ZERO, d("600"))
    );
    assert_eq!(measures.stock_after_usd, d("5600"));
    // With 1,500 the target is 6,540 of 10,900: 1,540 short, so all of it
    // buys EAST; above the target, as in `unnamed`, all of it buys NOTES, and
    // so does an account holding neither fund.
    assert_eq!(
        exchanged(&run(toward(rrsp("1500")))),
        [(3, "RRSP", d("1500"), Decimal::ZERO, d("-1500"))]
    );
    assert_eq!(
        exchanged(&run(unnamed("2000", "1000", "500"))),
        [(3, "RRSP", Decimal::ZERO, d("500"), d("-500"))]
    );
    assert_eq!(
        exchanged(&run(unnamed("0", "0", "500"))),
        [(3, "RRSP", Decimal::ZERO, d("500"), d("-500"))]
    );
    // Two accounts, in the order the request states them. Stock is 7,000 of
    // 15,400 and the target 9,240: the first account's 1,500 buys its stock
    // fund, the second buys the 740 still short, and its other 760 its bond
    // fund. Stock is then at the target, inside the band.
    let basket = run(two_unnamed(true));
    assert_eq!(
        exchanged(&basket),
        [
            (3, "RRSP", d("1500"), Decimal::ZERO, d("-1500")),
            (8, "TFSA", d("740"), d("760"), d("-1500"))
        ]
    );
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(basket.measures.stock_after_usd, d("9240"));
    assert_eq!(
        exchanged(&run(two_unnamed(false))),
        [
            (8, "TFSA", d("1500"), Decimal::ZERO, d("-1500")),
            (3, "RRSP", d("740"), d("760"), d("-1500"))
        ]
    );
    // With no cash nothing is bought in it. Outside a review it is bought
    // only under invest_cash, and then the same 600 buys EAST.
    assert!(run(unnamed("2000", "1000", "0")).exchanges.is_empty());
    let mut value = toward(rrsp("600"));
    value["review"] = json!(false);
    assert!(run(value.clone()).exchanges.is_empty());
    value["rebalancing_rule"]["invest_cash"] = json!(true);
    assert_eq!(
        exchanged(&run(value)),
        [(3, "RRSP", d("600"), Decimal::ZERO, d("-600"))]
    );
}

#[test]
fn a_barred_fund_leaves_its_part_of_the_cash_in_cash_and_buys_nothing_toward_the_target() {
    // A loss on EAST twelve days before the order bars it: the RRSP's 1,500
    // stays cash and counts for nothing, so the TFSA's 1,500 all buys WORLD.
    let mut value = two_unnamed(true);
    value["recent_losses"] = json!({"EAST": ["2026-06-18"]});
    let basket = run(value);
    assert_eq!(barred(&basket), [("EAST", "2026-07-19".into())]);
    assert_eq!(
        exchanged(&basket),
        [(8, "TFSA", d("1500"), Decimal::ZERO, d("-1500"))]
    );
    // A loss on NOTES bars the TFSA's bond part: its 760 stays cash.
    let mut value = two_unnamed(true);
    value["recent_losses"] = json!({"NOTES": ["2026-06-18"]});
    let basket = run(value);
    assert_eq!(barred(&basket), [("NOTES", "2026-07-19".into())]);
    assert_eq!(
        exchanged(&basket),
        [
            (3, "RRSP", d("1500"), Decimal::ZERO, d("-1500")),
            (8, "TFSA", d("740"), Decimal::ZERO, d("-740"))
        ]
    );
}

#[test]
fn a_purchase_with_the_cash_of_an_account_no_order_names_holds_back_a_related_loss() {
    // The EAST lot at a loss is the cheapest excess, and EAST lists NOTES. With
    // the RRSP's cash on hand, the review buys NOTES in it, and the loss is
    // held back.
    let related = || json!({"EAST": ["NOTES"]});
    assert!(sells_lot(loss_beside(&[], related(), None), 0));
    assert!(!sells_lot(
        rrsp_beside(&[], related(), None, ("1000", "500")),
        0
    ));
}

/// Stock is 5,000 of 11,000 (about 45.5 percent): below the lower trigger of
/// 55 percent, the band buys 1,270 to reach 57 percent, 6,270.
fn below(buy: &[&str]) -> Value {
    sheltered(
        &[("WORLD", "Equity", "3000"), ("BONDS", "Bond", "3000")],
        json!([bond(0, "120", "2850")]),
        json!([
            account(3, "RRSP", ("EAST", "1000"), ("NOTES", "1500"), "500"),
            account(8, "TFSA", ("WORLD", "1000"), ("NOTES", "1000"), "0")
        ]),
        buy,
        &[],
    )
}

#[test]
fn below_the_band_the_sheltered_accounts_buy_stock_with_cash_and_bonds_in_their_order() {
    // The RRSP's 500 of cash and 770 of its bonds buy the whole 1,270 of EAST.
    let basket = run(below(&["RRSP", "TFSA"]));
    assert_eq!(
        exchanged(&basket),
        [(3, "RRSP", d("1270"), d("-770"), d("-500"))]
    );
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(basket.measures.stock_after_usd, d("6270"));
    // The TFSA first. The RRSP's 500 of cash first buys EAST toward the
    // target, so the band reads 5,500 and asks for 770, which the TFSA's bonds
    // fill.
    let basket = run(below(&["TFSA", "RRSP"]));
    assert_eq!(
        exchanged(&basket),
        [
            (3, "RRSP", d("500"), Decimal::ZERO, d("-500")),
            (8, "TFSA", d("770"), d("-770"), Decimal::ZERO)
        ]
    );
    // An account named in an order only for the other direction is not
    // exchanged, but its cash is still invested. With the TFSA's bonds at
    // 300, stock is 5,500 of 10,300 after the RRSP's purchase, the band asks
    // for 371 and the TFSA gives 300.
    let basket = run(sheltered(
        &[("WORLD", "Equity", "3000"), ("BONDS", "Bond", "3000")],
        json!([bond(0, "120", "2850")]),
        json!([
            account(3, "RRSP", ("EAST", "1000"), ("NOTES", "1500"), "500"),
            account(8, "TFSA", ("WORLD", "1000"), ("NOTES", "300"), "0")
        ]),
        &["TFSA"],
        &["RRSP"],
    ));
    assert_eq!(
        exchanged(&basket),
        [
            (3, "RRSP", d("500"), Decimal::ZERO, d("-500")),
            (8, "TFSA", d("300"), d("-300"), Decimal::ZERO)
        ]
    );
    // The taxable bonds pay for the other 71, in 3 shares at 25, and buy
    // WORLD, which the TFSA buys too: the gate checks it once.
    assert_eq!(sold(&basket), [(0, d("3"), Reason::Band)]);
    assert_eq!(bought(&basket), [("WORLD", d("1"))]);
}

#[test]
fn inside_the_band_an_exchangeable_account_only_invests_its_cash_in_its_bond_fund() {
    // Stock is 7,000 of 11,000 (about 63.6 percent), inside the band.
    let basket = run(sheltered(
        &[("WORLD", "Equity", "4000"), ("BONDS", "Bond", "2000")],
        json!([]),
        json!([
            account(3, "RRSP", ("EAST", "2000"), ("NOTES", "1000"), "500"),
            account(8, "TFSA", ("WORLD", "1000"), ("NOTES", "500"), "0")
        ]),
        &["RRSP"],
        &["RRSP", "TFSA"],
    ));
    assert_eq!(
        exchanged(&basket),
        [(3, "RRSP", Decimal::ZERO, d("500"), d("-500"))]
    );
    assert_eq!(basket.measures.band_usd, Decimal::ZERO);
    assert_eq!(basket.measures.sheltered_usd, Decimal::ZERO);
    // A run that is not a review does not exchange; under invest_cash it
    // only buys with the accounts' cash.
    let mut value = above("5000", "1500", "500", &["TFSA", "RRSP"]);
    value["review"] = json!(false);
    assert!(run(value.clone()).exchanges.is_empty());
    value["rebalancing_rule"]["invest_cash"] = json!(true);
    let basket = run(value);
    assert!(!basket.exchanges.is_empty());
    for row in &basket.exchanges {
        assert!(row.stock_usd >= Decimal::ZERO && row.bond_usd >= Decimal::ZERO);
        assert_eq!(row.stock_usd + row.bond_usd, -row.cash_usd);
    }
}

/// An invented household under the sixty-percent policy with up to three
/// sheltered accounts, each in an order or not, with or without purchases on
/// record, and the lots, relations and losses `screened` makes, some of them
/// on the sheltered funds.
fn sheltered_book(rng: &mut Rng) -> Value {
    let mut value = screened(rng);
    let pick = |rng: &mut Rng, from: &[&str]| {
        from[rng.between(0, from.len() as u64 - 1) as usize].to_string()
    };
    let as_of = NaiveDate::from_ymd_opt(2026, 6, 30).unwrap();
    let money = |rng: &mut Rng, ceiling: u64| {
        Decimal::new(rng.between(0, ceiling * 100) as i64, 2).to_string()
    };
    let names = ["RRSP", "TFSA", "LIRA"];
    let mut accounts = vec![];
    for (at, name) in names.iter().enumerate().take(rng.between(0, 3) as usize) {
        let mut row = account(
            at + 1,
            name,
            (&pick(rng, &["WORLD", "EAST"]), &money(rng, 4_000)),
            (&pick(rng, &["BONDS", "NOTES"]), &money(rng, 4_000)),
            &if rng.between(0, 1) == 0 {
                "0".to_string()
            } else {
                money(rng, 900)
            },
        );
        for fund in ["stock", "bond"] {
            if rng.between(0, 2) == 0 {
                row["last_bought"][fund] =
                    json!((as_of - chrono::Duration::days(rng.between(0, 60) as i64)).to_string());
            }
        }
        accounts.push(row);
    }
    let accounts = json!(accounts);
    let taxable = [
        ("WORLD", money(rng, 6_000)),
        ("EAST", money(rng, 2_500)),
        ("AAA", money(rng, 1_200)),
    ];
    let bonds = money(rng, 6_000);
    let mut rows: Vec<(&str, &str, &str)> = taxable
        .iter()
        .map(|(symbol, value)| (*symbol, "Equity", value.as_str()))
        .collect();
    rows.push(("BONDS", "Bond", &bonds));
    value["projection"]["holdings"] = household(&rows, &accounts);
    sixty(&mut value);
    let order = |rng: &mut Rng| -> Vec<&str> {
        let mut chosen: Vec<&str> = names
            .iter()
            .take(accounts.as_array().unwrap().len())
            .copied()
            .filter(|_| rng.between(0, 2) > 0)
            .collect();
        if chosen.len() > 1 && rng.between(0, 1) == 0 {
            chosen.reverse();
        }
        chosen
    };
    value["rebalancing_rule"]["sheltered"] =
        json!({"buy_stock_order": order(rng), "sell_stock_order": order(rng)});
    value["sheltered"] = accounts;
    if rng.between(0, 1) == 0 {
        let key = pick(rng, &["EAST", "WORLD", "AAA", "BONDS", "NOTES"]);
        let listed = pick(rng, &["EAST", "WORLD", "BONDS", "NOTES"]);
        value["rebalancing_rule"]["replacements"][key] = json!([listed]);
    }
    if rng.between(0, 9) == 0 {
        let day = (as_of - chrono::Duration::days(rng.between(0, 40) as i64)).to_string();
        value["recent_losses"] = json!({pick(rng, &["EAST", "NOTES", "AAA"]): [day]});
    }
    value
}

/// The row of each account a plan changes: its place, its trades in cents of its
/// stock and bond funds, and the cash it invests.
fn rows_of(plan: &ShelteredPlan) -> Vec<(usize, [i64; 2], u64)> {
    let trades = plan.trades().unwrap().into_iter().enumerate();
    trades
        .map(|(at, [stock, bonds, cash])| (at, [stock, bonds], u64::try_from(-cash).unwrap()))
        .filter(|(_, row, _)| *row != [0, 0])
        .collect()
}

/// The cents of stock the accounts' cash bought, and what they then exchanged.
fn invested_in_stock(plan: &ShelteredPlan) -> u64 {
    plan.shelter.stock - plan.stock
}

fn exchanged_by(plan: &ShelteredPlan) -> u64 {
    plan.shelter.exchanged.iter().sum()
}

#[test]
fn the_sheltered_plan_invests_the_cash_and_fills_the_band_shift_down_its_order() {
    use portfolio::units::cents;
    let mut rng = Rng(61);
    let (mut planned, mut moved, mut short_of_bound, mut remainders) = (0, 0, 0, 0);
    let (mut barred_plans, mut invested, mut to_stock, mut split) = (0, 0, 0, 0);
    let (mut band_moved, mut named_cash) = (0, 0);
    for case in 0..6_000 {
        let value = sheltered_book(&mut rng);
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        if validate(&request).is_err() {
            continue;
        }
        let whole_plan = sheltered_plan(&request).unwrap();
        // The same figures, made here: the exchangeable accounts in the
        // request's order, in cents, and the band's shift on the household.
        let order = &request.rebalancing_rule.sheltered;
        let exchangeable: Vec<usize> = (0..request.sheltered.len())
            .filter(|at| {
                let name = &request.sheltered[*at].name;
                order.buy_stock_order.contains(name) || order.sell_stock_order.contains(name)
            })
            .collect();
        // A review first invests every account's cash, in the request's
        // order, toward the target: its stock fund for the least cents that
        // bring the household's stock, with what the accounts before it bought,
        // to the target or above, as far as its cash goes, and the rest its
        // bond fund.
        let (mut household, mut stock) = (Decimal::ZERO, Decimal::ZERO);
        for holding in &request.projection.holdings {
            household += holding.value_usd.amount();
            if holding.asset_class == AssetClass::Equity {
                stock += holding.value_usd.amount();
            }
        }
        let (household, stock) = (cents(household).unwrap(), cents(stock).unwrap());
        let target =
            u128::from(portfolio::units::exact_units(request.rebalancing_rule.target, 6).unwrap());
        let mut stock_bought = 0;
        let mut parts = vec![[0u64; 2]; request.sheltered.len()];
        for (account, part) in request.sheltered.iter().zip(&mut parts) {
            let cash = cents(account.cash_usd).unwrap();
            if !request.review || cash == 0 {
                continue;
            }
            let wanted = u128::from(household) * target;
            let have = u128::from(stock + stock_bought) * 1_000_000;
            let under = if wanted > have {
                (wanted - have).div_ceil(1_000_000) as u64
            } else {
                0
            };
            *part = [cash.min(under), cash - cash.min(under)];
            stock_bought += part[0];
            invested += 1;
            to_stock += usize::from(part[0] > 0);
            split += usize::from(part[0] > 0 && part[0] < cash);
            named_cash += usize::from(
                order.buy_stock_order.contains(&account.name)
                    || order.sell_stock_order.contains(&account.name),
            );
        }
        assert_eq!(invested_in_stock(&whole_plan), stock_bought, "case {case}");
        // Then the exchangeable accounts, as those purchases left them, give
        // what the band asks down the order.
        let accounts: Vec<[u64; 2]> = exchangeable
            .iter()
            .map(|at| {
                let a = &request.sheltered[*at];
                [
                    cents(a.stock.value_usd).unwrap() + parts[*at][0],
                    cents(a.bond.value_usd).unwrap() + parts[*at][1],
                ]
            })
            .collect();
        // The band reads the household's stock with what they bought.
        let (sell, buy) = request
            .rebalancing_rule
            .band
            .trade(household, stock + stock_bought)
            .unwrap();
        band_moved += usize::from(
            stock_bought > 0
                && request.rebalancing_rule.band.trade(household, stock) != Some((sell, buy)),
        );
        let shift = buy as i64 - sell as i64;
        let place = |names: &[String]| -> Vec<usize> {
            names
                .iter()
                .map(|name| {
                    exchangeable
                        .iter()
                        .position(|at| request.sheltered[*at].name == *name)
                        .unwrap()
                })
                .collect()
        };
        let (buys, sells) = (
            place(&order.buy_stock_order),
            place(&order.sell_stock_order),
        );
        let active = if shift > 0 { &buys } else { &sells };
        let mut rows = vec![[0i64; 2]; exchangeable.len()];
        let mut left = if request.review { shift } else { 0 };
        for j in active {
            let gives = left.clamp(-(accounts[*j][0] as i64), accounts[*j][1] as i64);
            rows[*j] = [gives, -gives];
            left -= gives;
        }
        let exchanges: Vec<(usize, [i64; 2])> = exchangeable
            .iter()
            .zip(&rows)
            .filter(|(_, row)| **row != [0, 0])
            .map(|(at, row)| (*at, *row))
            .collect();
        // Each account's row is its purchases with cash and its exchange.
        let expected: Vec<(usize, [i64; 2], u64)> = (0..request.sheltered.len())
            .map(|at| {
                let exchange = exchanges
                    .iter()
                    .find(|(place, _)| *place == at)
                    .map_or([0, 0], |(_, row)| *row);
                let [s, b] = parts[at];
                (at, [s as i64 + exchange[0], b as i64 + exchange[1]], s + b)
            })
            .filter(|(_, row, _)| *row != [0, 0])
            .collect();
        assert_eq!(rows_of(&whole_plan), expected, "case {case}: {value}");
        if !request.review || exchangeable.is_empty() {
            assert!(
                exchanges.is_empty() && exchanged_by(&whole_plan) == 0,
                "case {case}"
            );
            continue;
        }
        planned += 1;
        // The proved laws, read off the plan: with no cash, each row is an
        // exchange, no exchange passes what the account holds or goes against
        // the shift, and an account gets any only when every one before it is
        // filled.
        let bound = |j: usize| -> i64 {
            let a = &accounts[j];
            if shift > 0 {
                a[1] as i64
            } else {
                -(a[0] as i64)
            }
        };
        let mut total = 0;
        for (j, row) in rows.iter().enumerate() {
            let a = &accounts[j];
            let e = row[0];
            assert_eq!(row[0] + row[1], 0, "case {case}: {value}");
            assert!(-(a[0] as i64) <= e && e <= a[1] as i64, "case {case}");
            assert!(e == 0 || (e > 0) == (shift > 0), "case {case}: {value}");
            assert!(e == 0 || active.contains(&j), "case {case}: {value}");
            total += e;
        }
        for (position, j) in active.iter().enumerate() {
            if rows[*j][0] != 0 {
                for earlier in &active[..position] {
                    assert_eq!(rows[*earlier][0], bound(*earlier), "case {case}: {value}");
                }
            }
        }
        let rest = shift - total;
        assert_eq!(
            exchanged_by(&whole_plan),
            total.unsigned_abs(),
            "case {case}"
        );
        assert!(
            rest == 0 || (rest > 0) == (shift > 0),
            "case {case}: {value}"
        );
        assert!(rest.abs() <= shift.abs(), "case {case}: {value}");
        if rest != 0 {
            remainders += 1;
            for j in active {
                assert_eq!(rows[*j][0], bound(*j), "case {case}: {value}");
            }
        }
        moved += usize::from(total != 0);
        short_of_bound += usize::from(rest == 0 && total != 0);
        // The basket reports the plan, and leaves the remainder to the taxable
        // band. A basket that bars a fund reports the plan without the
        // accounts that would buy it, and none of its exchanges buys one.
        if let Ok(basket) = propose(serde_json::from_value(value.clone()).unwrap()) {
            let (gated_plan, _, _) = gated(&request).unwrap().unwrap();
            let plan = if basket.barred.is_empty() {
                assert_eq!(
                    rows_of(&gated_plan),
                    rows_of(&whole_plan),
                    "case {case}: {value}"
                );
                whole_plan
            } else {
                barred_plans += 1;
                for e in &basket.exchanges {
                    let account = request
                        .sheltered
                        .iter()
                        .find(|a| a.account == e.account)
                        .unwrap();
                    for (fund, usd) in [(&account.stock, e.stock_usd), (&account.bond, e.bond_usd)]
                    {
                        assert!(
                            usd <= Decimal::ZERO
                                || basket.barred.iter().all(|b| b.symbol != fund.symbol),
                            "case {case}: {value}"
                        );
                    }
                }
                gated_plan
            };
            let rows = rows_of(&plan);
            let total: i64 = rows.iter().map(|(_, row, _)| row[0]).sum();
            let reported: Vec<(usize, Decimal, Decimal, Decimal)> = rows
                .iter()
                .map(|(at, row, cash)| {
                    (
                        request.sheltered[*at].account,
                        signed(row[0]),
                        signed(row[1]),
                        -from_cents(*cash),
                    )
                })
                .collect();
            let listed: Vec<_> = basket
                .exchanges
                .iter()
                .map(|e| (e.account, e.stock_usd, e.bond_usd, e.cash_usd))
                .collect();
            assert_eq!(listed, reported, "case {case}: {value}");
            assert_eq!(basket.measures.sheltered_usd, signed(total), "case {case}");
            // The band reads the stock the plan's purchases with cash bought.
            let (sell, buy) = request
                .rebalancing_rule
                .band
                .trade(household, stock + invested_in_stock(&plan))
                .unwrap();
            assert_eq!(
                basket.measures.band_usd,
                from_cents(sell + buy),
                "case {case}"
            );
            if rest == 0 && basket.barred.is_empty() {
                assert!(
                    basket.sells.iter().all(|s| s.reason != Reason::Band),
                    "case {case}: {value}"
                );
            }
        }
    }
    let seen = format!(
        "{planned} planned, {moved} moved stock, {short_of_bound} met the shift, {remainders} left a remainder, \
         {barred_plans} planned again, {invested} accounts invested their cash, {named_cash} of \
         them named, {to_stock} in stock, {split} in both funds, {band_moved} moving the band"
    );
    println!("{seen}");
    assert!(
        planned > 2_000
            && moved > 1_000
            && short_of_bound > 300
            && remainders > 300
            && barred_plans > 20
            && invested > 300
            && named_cash > 300
            && to_stock > 50
            && split > 20
            && band_moved > 10,
        "{seen}"
    );
}

/// The household above its band with one EAST lot at a loss on offer in the
/// taxable account, beside WORLD at a gain. Stock is 8,500 of 12,300; the band
/// sells 751, of which the TFSA's 700 of WORLD, when it is in the order, pay
/// for 700 of NOTES. The RRSP is never in an order and holds no cash, so a
/// review buys nothing in it.
fn loss_beside(sell: &[&str], replacements: Value, rrsp_bought_notes: Option<&str>) -> Value {
    rrsp_beside(sell, replacements, rrsp_bought_notes, ("1500", "0"))
}

/// [`loss_beside`] with the RRSP's NOTES and cash.
fn rrsp_beside(
    sell: &[&str],
    replacements: Value,
    rrsp_bought_notes: Option<&str>,
    (notes, cash): (&str, &str),
) -> Value {
    let mut rrsp = account(3, "RRSP", ("EAST", "2000"), ("NOTES", notes), cash);
    rrsp["last_bought"]["bond"] = json!(rrsp_bought_notes);
    let mut value = sheltered(
        &[
            ("WORLD", "Equity", "4500"),
            ("EAST", "Equity", "1300"),
            ("BONDS", "Bond", "1000"),
        ],
        json!([
            lot(0, "EAST", "26", "50", "1600"),
            lot(1, "WORLD", "90", "50", "4000")
        ]),
        json!([
            rrsp,
            account(8, "TFSA", ("WORLD", "700"), ("NOTES", "1300"), "0")
        ]),
        &[],
        sell,
    );
    value["rebalancing_rule"]["replacements"] = replacements;
    value
}

fn sells_lot(value: Value, at: usize) -> bool {
    run(value).sells.iter().any(|sale| sale.lot == at)
}

#[test]
fn a_taxable_loss_beside_a_related_sheltered_purchase_or_recent_one_is_held_back() {
    let related = || json!({"EAST": ["NOTES"]});
    // The EAST lot is the cheapest excess: with nothing related it is sold.
    assert!(sells_lot(loss_beside(&["TFSA"], json!({}), None), 0));
    // The TFSA buys NOTES in this plan, which EAST lists: the loss is held
    // back, and the band's last 51 come from WORLD.
    let basket = run(loss_beside(&["TFSA"], related(), None));
    assert_eq!(sold(&basket), [(1, d("2"), Reason::Band)]);
    assert_eq!(
        exchanged(&basket),
        [(8, "TFSA", d("-700"), d("700"), Decimal::ZERO)]
    );
    // With no order nothing is bought in a sheltered account, and it is sold.
    assert!(sells_lot(loss_beside(&[], related(), None), 0));
    // An account that is only counted bought NOTES ten days before the order:
    // held back. Forty-one days before is outside the window.
    assert!(!sells_lot(
        loss_beside(&[], related(), Some("2026-06-20")),
        0
    ));
    assert!(sells_lot(
        loss_beside(&[], related(), Some("2026-05-20")),
        0
    ));
    // The relation is read from the loss's listing only.
    assert!(sells_lot(
        loss_beside(&["TFSA"], json!({"NOTES": ["EAST"]}), None),
        0
    ));
}

#[test]
fn a_sheltered_purchase_after_a_related_recent_loss_is_barred_and_its_account_takes_no_part() {
    // A loss on EAST, which lists NOTES, was realized twelve days before the order.
    let lost = |sell: &[&str]| {
        let mut value = loss_beside(sell, json!({"EAST": ["NOTES"]}), None);
        value["recent_losses"] = json!({"EAST": ["2026-06-18"]});
        value
    };
    // The TFSA would sell 700 of WORLD for NOTES. Barred, it exchanges nothing
    // and the taxable account sells the band's whole 751, as with no order.
    let basket = run(lost(&["TFSA"]));
    assert_eq!(barred(&basket), [("NOTES", "2026-07-19".into())]);
    assert!(basket.exchanges.is_empty());
    assert_eq!(basket.measures.sheltered_usd, Decimal::ZERO);
    let mut alone = lost(&[]);
    alone["recent_losses"] = json!({});
    assert_eq!(sold(&basket), sold(&run(alone)));
    // On that day it may be bought, and the TFSA exchanges.
    let mut value = lost(&["TFSA"]);
    value["as_of"] = json!("2026-07-19");
    let basket = run(value);
    assert!(basket.barred.is_empty());
    assert_eq!(basket.exchanges.len(), 1);
    // With no sheltered purchase there is nothing to bar.
    assert!(run(lost(&[])).barred.is_empty());
    // A fund that may not be bought at all still stops the rule in a
    // sheltered account.
    let mut value = loss_beside(&["TFSA"], json!({}), None);
    value["non_tradable"] = json!(["NOTES"]);
    assert_eq!(
        refusal(value),
        Some("NOTES in TFSA cannot be bought: it is not tradable".into())
    );
}

#[test]
fn an_account_whose_purchase_is_barred_leaves_the_shift_to_the_next_in_the_order() {
    // Below the band with the TFSA first: it holds WORLD, which is barred, so
    // the RRSP's 500 of cash and 770 of its bonds buy the whole 1,270 of EAST,
    // as with the RRSP first.
    let mut value = below(&["TFSA", "RRSP"]);
    value["recent_losses"] = json!({"WORLD": ["2026-06-20"]});
    let basket = run(value);
    assert_eq!(barred(&basket), [("WORLD", "2026-07-21".into())]);
    assert_eq!(
        exchanged(&basket),
        [(3, "RRSP", d("1270"), d("-770"), d("-500"))]
    );
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    // Above the band with NOTES barred neither account may buy it, not even
    // with its cash: neither exchanges, and the taxable account sells the
    // band's 1,255 for BONDS.
    let mut value = above("5000", "1500", "500", &["TFSA", "RRSP"]);
    value["recent_losses"] = json!({"NOTES": ["2026-06-20"]});
    let basket = run(value);
    assert_eq!(barred(&basket), [("NOTES", "2026-07-21".into())]);
    assert!(basket.exchanges.is_empty());
    assert_eq!(sold(&basket), [(0, d("26"), Reason::Band)]);
    assert_eq!(bought(&basket)[0].0, "BONDS");
}

#[test]
fn no_basket_the_rule_returns_fails_the_two_proved_checks_with_its_sheltered_purchases() {
    let mut rng = Rng(67);
    let (mut baskets, mut exchanging, mut bought_sheltered) = (0, 0, 0);
    let (mut held, mut refused_in_account, mut barred_baskets) = (0, 0, 0);
    for case in 0..6_000 {
        let value = sheltered_book(&mut rng);
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        if validate(&request).is_ok() {
            let plan = sheltered_plan(&request).unwrap();
            let with = screen_of(&request, &plan)
                .held_back(&request, request.lots.iter(), true)
                .unwrap()
                .len();
            let mut none = sheltered_plan(&request).unwrap();
            none.shelter.after = none.accounts.clone();
            let without = screen_of(&request, &none)
                .held_back(&request, request.lots.iter(), true)
                .unwrap()
                .len();
            held += usize::from(with > without);
        }
        match propose(serde_json::from_value(value.clone()).unwrap()) {
            Ok(basket) => {
                baskets += 1;
                barred_baskets += usize::from(!basket.barred.is_empty());
                exchanging += usize::from(!basket.exchanges.is_empty());
                bought_sheltered += usize::from(
                    basket
                        .exchanges
                        .iter()
                        .any(|e| e.stock_usd > Decimal::ZERO || e.bond_usd > Decimal::ZERO),
                );
                assert_eq!(
                    proved_checks(&request, &basket),
                    ((0, 0), (0, 0)),
                    "case {case}: {value}"
                );
            }
            Err(error) if error.contains(" in ") && error.contains("cannot be bought") => {
                refused_in_account += 1
            }
            Err(_) => {}
        }
    }
    println!(
        "{baskets} baskets, {exchanging} exchanging, {bought_sheltered} buying in a sheltered account, \
         {held} with a lot held back for a sheltered purchase, {refused_in_account} refused in an account, \
         {barred_baskets} with a fund barred"
    );
    assert!(
        baskets > 2_500 && exchanging > 1_000 && bought_sheltered > 1_000,
        "{baskets} baskets, {exchanging} exchanging, {bought_sheltered} buying in a sheltered account"
    );
    assert!(
        held > 50 && refused_in_account > 0 && barred_baskets > 20,
        "{held} with a lot held back for a sheltered purchase, {refused_in_account} refused in an account, \
         {barred_baskets} with a fund barred"
    );
}

#[test]
fn malformed_sheltered_accounts_and_orders_are_refused() {
    let good = || above("5000", "1500", "500", &["TFSA", "RRSP"]);
    let refused = |change: &dyn Fn(&mut Value)| {
        let mut value = good();
        change(&mut value);
        serde_json::from_value::<Request>(value)
            .map_err(|e| e.to_string())
            .and_then(propose)
            .err()
    };
    assert_eq!(refused(&|_| {}), None);
    let uncovered = "a sheltered holding is not among the household's holdings: each fund must be \
                     held at least at its value, as stock or not as it is, and the cash as cash";
    // More of a fund than the household holds, a fund it does not hold, a
    // stock fund it holds as bonds, or cash beyond the household's.
    let changes: [&dyn Fn(&mut Value); 4] = [
        &|v| v["sheltered"][0]["stock"]["value_usd"] = json!("2000.01"),
        &|v| v["sheltered"][1]["bond"]["symbol"] = json!("GILTS"),
        &|v| v["sheltered"][1]["stock"]["symbol"] = json!("BONDS"),
        &|v| v["sheltered"][0]["cash_usd"] = json!("500.01"),
    ];
    for change in changes {
        assert_eq!(refused(change).as_deref(), Some(uncovered));
    }
    // An order naming an account the request does not state.
    let unknown = "a sheltered order names an account the request does not state";
    assert_eq!(
        refused(&|v| v["rebalancing_rule"]["sheltered"]["buy_stock_order"] = json!(["LIRA"]))
            .as_deref(),
        Some(unknown)
    );
    // An account in both orders is fine; one named twice in an order is not.
    assert_eq!(
        refused(
            &|v| v["rebalancing_rule"]["sheltered"]["buy_stock_order"] = json!(["RRSP", "TFSA"])
        ),
        None
    );
    assert_eq!(
        refused(
            &|v| v["rebalancing_rule"]["sheltered"]["sell_stock_order"] = json!(["TFSA", "TFSA"])
        )
        .as_deref(),
        Some("a sheltered order names an account twice or an unnamed one")
    );
    // Accounts are named once each; figures are not negative; purchases are
    // on record up to the order's day; and both days are stated, if null.
    assert!(refused(&|v| v["sheltered"][1]["name"] = json!("RRSP")).is_some());
    assert!(refused(&|v| v["sheltered"][1]["account"] = json!(3)).is_some());
    assert!(refused(&|v| v["sheltered"][1]["bond"]["value_usd"] = json!("-1")).is_some());
    assert!(
        refused(&|v| v["sheltered"][0]["last_bought"]["stock"] = json!("2026-07-01")).is_some()
    );
    assert_eq!(
        refused(&|v| v["sheltered"][0]["last_bought"]["stock"] = json!("2026-06-30")),
        None
    );
    let missing = refused(&|v| {
        v["sheltered"][0]["last_bought"]
            .as_object_mut()
            .unwrap()
            .remove("bond");
    })
    .unwrap();
    assert!(missing.contains("bond"), "{missing}");
    let missing = refused(&|v| {
        v.as_object_mut().unwrap().remove("sheltered");
    })
    .unwrap();
    assert!(missing.contains("sheltered"), "{missing}");
}

#[test]
fn a_run_idle_says_cannot_trade_gets_no_sale_purchase_or_exchange() {
    let mut rng = Rng(97);
    let (mut idle_runs, mut cash_runs) = (0, 0);
    for case in 0..8_000 {
        let mut value = if case % 2 == 0 {
            cash_book(&mut rng)
        } else {
            sheltered_book(&mut rng)
        };
        if case % 2 == 1 {
            value["review"] = json!(rng.between(0, 1) == 0);
            value["rebalancing_rule"]["invest_cash"] = json!(rng.between(0, 1) == 0);
        }
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        let is_idle = idle(
            &request.rebalancing_rule,
            request.cash_usd,
            request.cash_needed_usd,
            request
                .sheltered
                .iter()
                .map(|account| account.cash_usd)
                .sum(),
            request.review,
        );
        cash_runs += usize::from(!request.review);
        if !is_idle {
            continue;
        }
        idle_runs += 1;
        let basket = propose(request);
        assert!(
            basket.as_ref().is_ok_and(|basket| basket.sells.is_empty()
                && basket.buys.is_empty()
                && basket.exchanges.is_empty()),
            "case {case}: {basket:?}: {value}"
        );
    }
    println!("{idle_runs} idle of {cash_runs} runs that are not reviews");
    assert!(idle_runs > 500, "{idle_runs} idle of {cash_runs}");
}

/// A household under the sixty-percent policy, inside its band: in the
/// taxable account WORLD 4,000 and BONDS 2,500, one bond lot of 20 shares at
/// 25 on offer, and 100 of cash; an RRSP of WORLD 900, NOTES 400 and 150 of
/// cash, whose withdrawals are withheld at 30 percent; and a TFSA of WORLD
/// 600, NOTES 200 and 50 of cash, whose withdrawals are not taxed. There is no
/// reserve; the household needs `needed`, and its cash order is `order`.
fn ordered(needed: &str, order: &[&str]) -> Value {
    let mut accounts = json!([
        account(3, "RRSP", ("WORLD", "900"), ("NOTES", "400"), "150"),
        account(5, "TFSA", ("WORLD", "600"), ("NOTES", "200"), "50")
    ]);
    accounts[0]["withholding_rate"] = json!("0.3");
    let mut value = sheltered(
        &[("WORLD", "Equity", "4000"), ("BONDS", "Bond", "2500")],
        json!([bond(0, "20", "480")]),
        accounts,
        &["RRSP", "TFSA"],
        &["RRSP", "TFSA"],
    );
    value["cash_usd"] = json!("100");
    value["cash_needed_usd"] = json!(needed);
    value["review"] = json!(false);
    value["rebalancing_rule"]["cash_order"] = json!(order);
    value
}

fn withdrawn(basket: &Basket) -> Vec<(&str, Decimal, Decimal, Decimal)> {
    basket
        .withdrawals
        .iter()
        .map(|w| (w.name.as_str(), w.gross_usd, w.withheld_usd, w.net_usd))
        .collect()
}

#[test]
fn a_cash_order_of_the_taxable_account_alone_raises_from_its_lots_alone() {
    // 100 of cash against 1,000 needed: the bond lot raises 500 and 400 is
    // still short. The sheltered accounts give nothing.
    let basket = run(ordered("1000", &["taxable"]));
    assert_eq!(sold(&basket), [(0, d("20"), Reason::Cash)]);
    assert_eq!(cash(&basket), (d("500"), d("400")));
    assert!(basket.withdrawals.is_empty() && basket.exchanges.is_empty());
}

#[test]
fn an_account_after_the_taxable_one_gives_what_its_lots_leave_short() {
    // The RRSP's turn: 400 still needed, withheld at 30 percent, is a gross of
    // 571.43, of which 171.43 is withheld. It gives its 150 of cash, sells its
    // 400 of NOTES and 21.43 of WORLD. The TFSA after it is not reached.
    let basket = run(ordered("1000", &["taxable", "RRSP", "TFSA"]));
    assert_eq!(sold(&basket), [(0, d("20"), Reason::Cash)]);
    assert_eq!(
        withdrawn(&basket),
        [("RRSP", d("571.43"), d("171.43"), d("400"))]
    );
    assert_eq!(
        exchanged(&basket),
        [(3, "RRSP", d("-21.43"), d("-400"), d("421.43"))]
    );
    assert_eq!(cash(&basket), (d("900"), Decimal::ZERO));
    // The stock the RRSP sold leaves the household's stock; it buys nothing.
    assert_eq!(basket.measures.stock_after_usd, d("5478.57"));
    assert!(basket.buys.is_empty());
}

#[test]
fn an_account_before_the_taxable_one_gives_first_for_all_that_is_short() {
    // The RRSP gives the whole 900: a gross of 1,285.71, 385.71 withheld. The
    // taxable account then has the cash to keep and sells nothing.
    let basket = run(ordered("1000", &["RRSP", "taxable", "TFSA"]));
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(
        withdrawn(&basket),
        [("RRSP", d("1285.71"), d("385.71"), d("900"))]
    );
    assert_eq!(
        exchanged(&basket),
        [(3, "RRSP", d("-735.71"), d("-400"), d("1135.71"))]
    );
    assert_eq!(cash(&basket), (d("900"), Decimal::ZERO));
    // When the first account cannot give it all, the taxable account's turn
    // raises the rest, and the account after it what is still missing. Of the
    // 1,500 short, the TFSA gives all it holds, 850, and withholds nothing;
    // the bond lot raises 500; the RRSP gives the last 150.
    let basket = run(ordered("1600", &["TFSA", "taxable", "RRSP"]));
    assert_eq!(sold(&basket), [(0, d("20"), Reason::Cash)]);
    assert_eq!(
        withdrawn(&basket),
        [
            ("TFSA", d("850"), Decimal::ZERO, d("850")),
            ("RRSP", d("214.28"), d("64.28"), d("150"))
        ]
    );
    assert_eq!(cash(&basket), (d("1500"), Decimal::ZERO));
}

#[test]
fn an_untaxed_account_withholds_nothing_and_no_account_gives_more_than_it_holds() {
    // The TFSA withholds nothing: its row says so. It gives its 50 of cash,
    // sells its 200 of NOTES and 150 of WORLD.
    let basket = run(ordered("1000", &["taxable", "TFSA"]));
    assert_eq!(
        withdrawn(&basket),
        [("TFSA", d("400"), Decimal::ZERO, d("400"))]
    );
    assert_eq!(
        exchanged(&basket),
        [(5, "TFSA", d("-150"), d("-200"), d("350"))]
    );
    // 3,000 needed: the TFSA gives all it holds, 850; the RRSP is not named,
    // so it gives nothing; 1,550 is still short.
    let basket = run(ordered("3000", &["TFSA", "taxable"]));
    assert_eq!(
        withdrawn(&basket),
        [("TFSA", d("850"), Decimal::ZERO, d("850"))]
    );
    assert_eq!(cash(&basket), (d("1350"), d("1550")));
    // With both, the RRSP gives all its 1,450 and keeps 435 of it.
    let basket = run(ordered("3000", &["TFSA", "taxable", "RRSP"]));
    assert_eq!(
        withdrawn(&basket),
        [
            ("TFSA", d("850"), Decimal::ZERO, d("850")),
            ("RRSP", d("1450"), d("435"), d("1015"))
        ]
    );
    assert_eq!(cash(&basket), (d("2365"), d("535")));
    // An account opening with the cash to keep draws nothing.
    let basket = run(ordered("100", &["RRSP", "taxable", "TFSA"]));
    assert!(basket.withdrawals.is_empty() && basket.sells.is_empty());
}

#[test]
fn in_a_review_the_raise_acts_on_what_the_exchanges_leave() {
    // Inside the band the sheltered step sweeps each account's cash into its
    // NOTES; the RRSP's turn then sells NOTES (now 550) and WORLD, and its row
    // carries both: 150 of cash into NOTES, then 550 of NOTES and 21.43 of
    // WORLD sold into its cash. Nothing is exchanged again after it.
    let mut value = ordered("1000", &["taxable", "RRSP"]);
    value["review"] = json!(true);
    let basket = run(value.clone());
    assert_eq!(
        withdrawn(&basket),
        [("RRSP", d("571.43"), d("171.43"), d("400"))]
    );
    assert_eq!(
        exchanged(&basket),
        [
            (3, "RRSP", d("-21.43"), d("-400"), d("421.43")),
            (5, "TFSA", Decimal::ZERO, d("50"), d("-50"))
        ]
    );
    assert_eq!(cash(&basket), (d("900"), Decimal::ZERO));
    let request: Request = serde_json::from_value(value).unwrap();
    assert_eq!(proved_checks(&request, &basket), ((0, 0), (0, 0)));
}

#[test]
fn a_sheltered_sale_for_cash_is_no_wash_sale_loss_and_buys_nothing() {
    // The RRSP last bought NOTES five days ago and holds it at a loss to no
    // one's knowledge: its sale is in dollars, not a lot, and the gate does
    // not see it. A loss realized on NOTES refuses nothing the run buys.
    let mut value = ordered("1000", &["taxable", "RRSP"]);
    value["sheltered"][0]["last_bought"]["bond"] = json!("2026-06-25");
    value["recent_losses"] = json!({"NOTES": ["2026-06-20"]});
    let basket = run(value);
    assert_eq!(withdrawn(&basket).len(), 1);
    assert!(basket.buys.is_empty());
}

#[test]
fn the_cash_order_and_the_withholding_rates_are_stated_and_checked() {
    let refused = |change: &dyn Fn(&mut Value)| {
        let mut value = ordered("1000", &["taxable", "RRSP"]);
        change(&mut value);
        match serde_json::from_value::<Request>(value) {
            Err(error) => Some(error.to_string()),
            Ok(request) => propose(request).err(),
        }
    };
    assert_eq!(refused(&|_| {}), None);
    let order = "the cash order must name \"taxable\" and each account once, none unnamed";
    for wrong in [
        json!(["RRSP"]),
        json!(["taxable", "taxable"]),
        json!(["taxable", ""]),
        json!(["taxable", "RRSP", "RRSP"]),
        json!([]),
    ] {
        assert_eq!(
            refused(&|v| v["rebalancing_rule"]["cash_order"] = wrong.clone()).as_deref(),
            Some(order),
            "{wrong}"
        );
    }
    assert_eq!(
        refused(&|v| v["rebalancing_rule"]["cash_order"] = json!(["taxable", "LIRA"])).as_deref(),
        Some("the cash order names an account the request does not state")
    );
    assert!(
        refused(&|v| {
            v["rebalancing_rule"]
                .as_object_mut()
                .unwrap()
                .remove("cash_order");
        })
        .unwrap()
        .contains("missing field `cash_order`")
    );
    // A sheltered account may not take the taxable account's name.
    assert!(
        refused(&|v| v["sheltered"][1]["name"] = json!("taxable"))
            .unwrap()
            .contains("named \"taxable\"")
    );
    // A rate is stated for every account, from 0 to 0.99 in trillionths.
    assert!(
        refused(&|v| {
            v["sheltered"][1]
                .as_object_mut()
                .unwrap()
                .remove("withholding_rate");
        })
        .unwrap()
        .contains("missing field `withholding_rate`")
    );
    let rate = "a sheltered account's withholding rate is not from 0 to 0.99 in whole \
                trillionths";
    for wrong in ["1", "-0.05", "0.3000000000001", "0.990000000001", "1.5"] {
        assert_eq!(
            refused(&|v| v["sheltered"][1]["withholding_rate"] = json!(wrong)).as_deref(),
            Some(rate),
            "{wrong}"
        );
    }
    assert_eq!(
        refused(&|v| v["sheltered"][1]["withholding_rate"] = json!("0.99")),
        None
    );
}

#[test]
fn a_withholding_rate_is_read_in_the_proved_postings_unit() {
    assert_eq!(10u128.pow(RATE_PLACES), books::postings::RATE);
}

#[test]
fn each_symbols_look_through_is_its_own_projection_on_the_whole_book() {
    // Funds with their own entries, funds sharing an entry, stocks held
    // directly, and a symbol the book does not know, at stock shares of none,
    // some and all: each symbol's weights, and the target's, are those of a
    // dollar of it projected on the whole book.
    let value = request(json!([]), json!([]));
    let mut projection: ProjectionRequest =
        serde_json::from_value(value["projection"].clone()).unwrap();
    for (symbol, weights) in [
        ("TWIN", json!({"co:c": "1"})),
        ("POOL1", json!({"co:a": "0.25", "co:d": "0.5"})),
        ("POOL2", json!({"co:a": "0.25", "co:d": "0.5"})),
        ("POOL3", json!({"co:a": "0.25", "co:d": "0.5"})),
    ] {
        projection.book.funds.insert(
            Symbol::new(symbol),
            serde_json::from_value(weights).unwrap(),
        );
    }
    projection
        .book
        .direct
        .insert(Symbol::new("BBB"), "co:e".into());
    let symbols: BTreeSet<Symbol> = [
        "WORLD", "EAST", "TWIN", "POOL1", "POOL2", "POOL3", "AAA", "BBB", "ZZZ",
    ]
    .into_iter()
    .map(Symbol::new)
    .collect();
    for equity in ["0", "0.35", "1"] {
        let mut projection = projection.clone();
        projection.allocation.equity = AllocationWeight::new(d(equity)).unwrap();
        projection.allocation.bond = AllocationWeight::new(Decimal::ONE - d(equity)).unwrap();
        let found = look(&projection, &symbols).unwrap();
        let mut unit = projection.clone();
        let scale = if equity == "0" {
            Decimal::ONE
        } else {
            d(equity)
        };
        if equity == "0" {
            unit.allocation.equity = AllocationWeight::new(Decimal::ONE).unwrap();
            unit.allocation.bond = AllocationWeight::zero();
        }
        for (count, symbol) in symbols.iter().enumerate() {
            unit.holdings = vec![MarkedHolding {
                symbol: symbol.clone(),
                asset_class: AssetClass::Equity,
                value_usd: Currency::new(Decimal::ONE),
            }];
            let one = project(&unit).unwrap();
            let name = |at: usize| found.names[at].clone();
            let weights: Vec<(String, Decimal)> = found.by_symbol[symbol]
                .iter()
                .map(|(at, w)| (name(*at), *w))
                .collect();
            let expected: Vec<(String, Decimal)> = one
                .companies
                .iter()
                .filter(|(_, row)| row.actual_usd.amount() != Decimal::ZERO)
                .map(|(company, row)| (company.clone(), row.actual_usd.amount()))
                .collect();
            assert_eq!(weights, expected, "{symbol:?} at {equity}");
            if count == 0 {
                let target: Vec<(String, Decimal)> =
                    found.target.iter().map(|(at, w)| (name(*at), *w)).collect();
                let expected: Vec<(String, Decimal)> = one
                    .companies
                    .iter()
                    .filter(|(_, row)| row.target_usd.amount() != Decimal::ZERO)
                    .map(|(company, row)| (company.clone(), row.target_usd.amount() / scale))
                    .collect();
                assert_eq!(target, expected, "target at {equity}");
            }
        }
    }
    // A book the whole projection refuses is refused, whatever the symbols.
    let mut bad = projection.clone();
    bad.book.funds.insert(
        Symbol::new("AAA"),
        BTreeMap::from([("co:a".into(), AllocationWeight::new(Decimal::ONE).unwrap())]),
    );
    assert!(look(&bad, &BTreeSet::from([Symbol::new("WORLD")])).is_err());
}

/// An invented household of 200 to 250 directly held stocks and six funds in
/// about 2,300 lots, most of the stocks worth from a fifth of an order to three,
/// in lots of a fiftieth to a third of one: above its band, inside it or below.
fn many_stocks(rng: &mut Rng, case: usize) -> Value {
    const COMPANIES: usize = 300;
    let raw: Vec<u64> = (0..COMPANIES as u64)
        .map(|i| 1_000_000 / (i + 12) + rng.between(500, 4_000))
        .collect();
    let mut fund = |from: usize, to: usize, tilted: bool| {
        let weights: Vec<u64> = (from..to)
            .map(|i| raw[i] * if tilted { rng.between(5, 15) } else { 10 })
            .collect();
        let all = Decimal::from(weights.iter().sum::<u64>());
        let mut left = Decimal::ONE;
        let mut found = serde_json::Map::new();
        for (at, weight) in weights.iter().enumerate().rev() {
            let part = if at == 0 {
                left
            } else {
                (Decimal::from(*weight) / all).round_dp(9)
            };
            left -= part;
            found.insert(format!("co:{:03}", from + at), json!(part.to_string()));
        }
        Value::Object(found)
    };
    let funds = json!({
        "WORLD": fund(0, 300, false), "USA": fund(0, 180, true), "EAST": fund(180, 300, false),
        "BIGS": fund(0, 60, true), "TILT": fund(37, 262, true), "MIDS": fund(100, 200, true),
    });
    let order = Decimal::from(rng.between(2_000, 7_000));
    let (mut held, mut lots) = (vec![], vec![]);
    // `worth` thousandths of an order, in lots of `sizes` thousandths of one.
    let mut add = |rng: &mut Rng, name: &str, worth: Decimal, sizes: (u64, u64)| {
        let price = Decimal::new(rng.between(1_500, 30_000) as i64, 2);
        let bond = name == "BONDS";
        let mut sum = Decimal::ZERO;
        while sum < worth {
            let part = order * Decimal::new(rng.between(sizes.0, sizes.1) as i64, 3);
            let quantity = (part.min(worth - sum) / price).round_dp(3);
            if quantity.is_zero() {
                break;
            }
            let value = quantity * price;
            let cost = (value * Decimal::new(rng.between(300, 1_100) as i64, 3)).round_dp(2);
            let [quantity, mark, cost] = [quantity, price, cost].map(|v| v.to_string());
            let mut row = lot(lots.len(), name, &quantity, &mark, &cost);
            row["bond"] = json!(bond);
            lots.push(row);
            sum += value;
        }
        let class = if bond { "Bond" } else { "Equity" };
        held.push(json!({"symbol": name, "asset_class": class, "value_usd": sum.to_string()}));
        sum
    };
    let mut places: Vec<usize> = (0..COMPANIES).collect();
    let mut direct = serde_json::Map::new();
    let mut stock = Decimal::ZERO;
    for _ in 0..rng.between(200, 250) {
        let company = places.swap_remove(rng.between(0, places.len() as u64 - 1) as usize);
        let name = format!("S{company:03}");
        direct.insert(name.clone(), json!(format!("co:{company:03}")));
        let most = rng.between(300, 3_000);
        let worth = order * Decimal::new(rng.between(200, most) as i64, 3);
        stock += add(rng, &name, worth, (20, 300));
    }
    for name in ["WORLD", "USA", "EAST", "BIGS", "TILT", "MIDS"] {
        let worth = order * Decimal::from(rng.between(15, 80));
        stock += add(rng, name, worth, (150, 1_500));
    }
    let share = match case % 4 {
        0 | 1 => rng.between(822, 880),
        2 => rng.between(782, 818),
        _ => rng.between(700, 778),
    };
    let bonds = stock * Decimal::from(1_000 - share) / Decimal::from(share);
    add(rng, "BONDS", bonds, (300, 3_000));
    let mut value = request(json!(held), json!(lots));
    value["projection"]["book"] = json!({"funds": funds, "direct": direct});
    value["max_company_drift_weight"] =
        json!(Decimal::new(rng.between(11, 40) as i64, 3).to_string());
    let rule = &mut value["rebalancing_rule"];
    rule["max_gain_per_excess"] = json!(Decimal::new(rng.between(2, 40) as i64, 2).to_string());
    rule["min_order_usd"] = json!(order.to_string());
    rule["invest_cash"] = json!(true);
    value["cash_usd"] = json!(rng.between(0, 6_000).to_string());
    let needed = [0, 0, rng.between(0, 30_000)][case % 3];
    value["cash_needed_usd"] = json!(needed.to_string());
    value
}

#[test]
fn an_order_of_stock_is_small_only_for_the_cap_for_cash_or_as_the_bands_last() {
    let mut rng = Rng(9_191);
    let (mut orders, mut band) = (0, 0);
    for case in 0..24 {
        let request: Request = serde_json::from_value(many_stocks(&mut rng, case)).unwrap();
        let least = request.rebalancing_rule.min_order_usd;
        let basket = propose(request).unwrap();
        let mut sold: BTreeMap<&str, (Decimal, bool)> = BTreeMap::new();
        for sale in basket.sells.iter().filter(|sale| sale.symbol != "BONDS") {
            let order = sold.entry(&sale.symbol).or_default();
            order.0 += sale.value_usd;
            order.1 |= matches!(sale.reason, Reason::CompanyLimit | Reason::Cash);
            band += usize::from(sale.reason == Reason::Band);
        }
        let small = sold.values().filter(|(usd, may)| *usd < least && !may);
        assert!(small.count() <= 1, "case {case}: {sold:?}");
        orders += sold.len();
    }
    assert!(
        orders > 100 && band > 100,
        "{orders} orders, {band} sales for the band"
    );
}

#[test]
fn no_invented_household_is_too_large_or_out_of_order_for_the_proved_rule() {
    // The specification proves what `books::decide` answers, but only reports
    // that a figure was too large: here none is.
    let mut rng = Rng(2_309);
    let mut baskets = 0;
    for case in 0..3_000 {
        let value = match case % 50 {
            0 => many_stocks(&mut rng, case / 50),
            n if n % 3 == 0 => screened(&mut rng),
            n if n % 3 == 1 => cash_book(&mut rng),
            _ => sheltered_book(&mut rng),
        };
        match answer(serde_json::from_value(value.clone()).unwrap()) {
            Ok(Answer::Basket(_)) => baskets += 1,
            Ok(Answer::NoTrade(_)) => {}
            Err(error) => assert!(
                !error.contains(RANGE) && !error.contains("out of order"),
                "case {case}: {error}: {value}"
            ),
        }
    }
    assert!(baskets > 2_000, "{baskets} baskets");
}
