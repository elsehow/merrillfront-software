use super::*;
use books::broker_cash as cash;
use serde_json::{Value, json};

fn d(text: &str) -> Decimal {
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
           "holding_started": "2020-01-02", "acquired": "2020-01-02", "canadian_loss": false})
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
    // 100.004 is booked as 100.00 and protected as 100.01: no trade, no refusal.
    // The reserve is the cash itself: a lower cash is raised to the reserve.
    let mut value = request(
        holdings(&[("WORLD", "Equity", "8000"), ("BONDS", "Bond", "2000")]),
        json!([lot(0, "WORLD", "160", "50", "6000")]),
    );
    value["cash_usd"] = json!("100.004");
    value["rebalancing_rule"]["min_cash_reserve"] = json!("100.004");
    let basket = run(value);
    assert!(basket.sells.is_empty() && basket.buys.is_empty());
    assert_eq!(basket.measures.estimated_fees_usd, Decimal::ZERO);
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
fn a_direct_stock_is_sold_as_one_piece_up_to_its_excess() {
    // Company a: 1,000 direct plus 3,500 through WORLD against a target of 4,000.
    let basket = run(request(
        holdings(&[
            ("WORLD", "Equity", "7000"),
            ("AAA", "Equity", "1000"),
            ("BONDS", "Bond", "2000"),
        ]),
        json!([
            lot(0, "AAA", "5", "100", "450"),
            lot(1, "AAA", "5", "100", "500")
        ]),
    ));
    // Half of each dollar sold is excess, because the benchmark bought back is
    // half company a. The lot at cost goes; the other is not needed.
    assert_eq!(sold(&basket), [(1, d("5"), Reason::Excess)]);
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
    let basket = run(value);
    // Each dollar moved into WORLD adds 30 cents of b: 27 shares of EAST, the
    // cheaper lot, bring b to 990 below. That leaves a 1,350 above, and seven
    // shares of AAA bring it to the limit of 1,000.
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
            ("AAA", "Equity", "3000"),
            ("BONDS", "Bond", "2000"),
        ]),
        json!([lot(0, "AAA", "30", "100", "3000")]),
    );
    value["max_company_drift_weight"] = json!("0.10");
    // Ten shares bring company a to the limit; ten more remove the excess that is left, at no gain.
    assert_eq!(sold(&run(value)), [(0, d("20"), Reason::CompanyLimit)]);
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
        json!([bond(0, "1400"), bond(1, "1500")]),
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
fn shares_are_whole_and_never_more_than_the_lot_holds() {
    let basket = run(request(
        holdings(&[
            ("WORLD", "Equity", "4000"),
            ("EAST", "Equity", "5000"),
            ("BONDS", "Bond", "1000"),
        ]),
        json!([
            lot(0, "EAST", "30.75", "100", "3075"),
            lot(1, "EAST", "0.5", "100", "50")
        ]),
    ));
    assert_eq!(sold(&basket), [(0, d("30"), Reason::Band)]);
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
    // A setting with no behaviour yet cannot be switched on.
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
        json!([lot(0, "BONDS", "75", "40", "3000")]),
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
    use crate::order_terms::order_limit;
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
        let wanted = to_cents(order_limit(mark, buffer)).unwrap();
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
        let out = plan.commissions + spread + opening.protected();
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

#[test]
fn a_recent_loss_refuses_a_fund_and_names_the_day_it_frees() {
    let because = "a loss on it, or on a security that lists it as a replacement, \
                   was realized in the last 30 days";
    // The order is on 2026-06-30. A loss on 2026-06-10 is 20 days old; the fund
    // may be bought from the 31st day after it.
    let mut value = east("4000");
    value["recent_losses"] = json!({"WORLD": ["2026-05-01", "2026-06-10"]});
    assert_eq!(
        refusal(value.clone()),
        Some(format!(
            "WORLD cannot be bought before 2026-07-11: {because}"
        ))
    );
    // On the day before the one named it is still refused, and on that day it is not.
    value["as_of"] = json!("2026-07-10");
    assert_eq!(
        refusal(value.clone()),
        Some(format!(
            "WORLD cannot be bought before 2026-07-11: {because}"
        ))
    );
    value["as_of"] = json!("2026-07-11");
    assert_eq!(refusal(value), None);
    // A loss today refuses the bond fund for 31 days; one dated tomorrow is not yet a loss.
    let mut value = east("4000");
    value["recent_losses"] = json!({"BONDS": ["2026-06-30"]});
    assert_eq!(
        refusal(value.clone()),
        Some(format!(
            "BONDS cannot be bought before 2026-07-31: {because}"
        ))
    );
    value["recent_losses"] = json!({"BONDS": ["2026-07-01"]});
    assert_eq!(refusal(value), None);
    // A fund that may not be bought has no day.
    let mut value = east("4000");
    value["non_tradable"] = json!(["BONDS"]);
    assert_eq!(
        refusal(value),
        Some("BONDS cannot be bought: it is not tradable".into())
    );
}

#[test]
fn a_recent_loss_refuses_the_funds_its_security_lists_and_not_the_other_way() {
    let because = "a loss on it, or on a security that lists it as a replacement, \
                   was realized in the last 30 days";
    let with = |replacements: Value| {
        let mut value = east("4000");
        value["recent_losses"] = json!({"OTHER": ["2026-06-20"]});
        value["rebalancing_rule"]["replacements"] = replacements;
        refusal(value)
    };
    assert_eq!(with(json!({})), None);
    assert_eq!(
        with(json!({"OTHER": ["BONDS"]})),
        Some(format!(
            "BONDS cannot be bought before 2026-07-21: {because}"
        ))
    );
    assert_eq!(
        with(json!({"OTHER": ["EAST", "WORLD"]})),
        Some(format!(
            "WORLD cannot be bought before 2026-07-21: {because}"
        ))
    );
    // The pair is read from the lost security's listing, not from the fund's.
    assert_eq!(with(json!({"BONDS": ["OTHER"], "WORLD": ["OTHER"]})), None);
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
        value["lots"][0]["canadian_loss"] = json!(canadian_loss);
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
    value["lots"][0]["canadian_loss"] = json!(true);
    assert!(sells(value.clone()));
    value["bond_buy"]["pool"] = json!("P");
    assert!(!sells(value));
}

#[test]
fn a_basket_whose_booked_sale_is_a_barred_loss_is_not_returned() {
    // The lot is at its cost at the marks, so it is not held back; the
    // commission makes its sale a loss of a dollar, ten days after a purchase
    // of the same security.
    let mut value = east("5000");
    value["rebalancing_rule"]["fees"]["min_commission"] = json!("1");
    assert_eq!(refusal(value.clone()), None);
    value["other_acquisitions"] =
        json!([{"symbol": "EAST", "pool": null, "acquired": "2026-06-20"}]);
    assert_eq!(
        refusal(value.clone()),
        Some(
            "no basket: the sale of EAST lot 0 is at a loss after its commission, and a lot of \
             it, of a security it lists as a replacement or of its Canadian pool was acquired \
             within 31 days of the order"
                .into()
        )
    );
    // Beside a purchase the basket makes.
    value["other_acquisitions"] = json!([]);
    value["rebalancing_rule"]["replacements"] = json!({"EAST": ["BONDS"]});
    assert_eq!(
        refusal(value.clone()),
        Some(
            "no basket: the sale of EAST lot 0 is at a loss after its commission, and the \
             basket buys it, a security it lists as a replacement or its Canadian pool"
                .into()
        )
    );
    // With no commission the sale is at its cost, and the basket stands.
    value["rebalancing_rule"]["fees"]["min_commission"] = json!("0");
    assert_eq!(refusal(value), None);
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
    let mut lots = vec![];
    for at in 0..rng.between(2, 8) as usize {
        let symbol = pick(rng, &symbols);
        let quantity = Decimal::from(rng.between(3, 40));
        let price = rng.decimal(60, 4).max(d("5"));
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
        row["canadian_loss"] = json!(rng.between(0, 3) == 0);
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
/// request and the basket: all the lots, whenever acquired, and nothing of
/// the gate's own conversions.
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
                canadian: lot.canadian_loss,
                ca_negative: lot.canadian_loss,
                ca_proceeds: 0,
                ca_cost0: 0,
                ca_cost1: 0,
                ca_cost2: 0,
            }
        })
        .collect();
    let buys: Vec<Bought> = basket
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
    let barred: Vec<usize> = request.non_tradable.iter().map(|s| security(s)).collect();
    let bought: Vec<usize> = buys.iter().map(|buy| buy.security).collect();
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
    let (mut held, mut fund_refused, mut basket_refused) = (0, 0, 0);
    for case in 0..4_000 {
        let value = screened(&mut rng);
        let request: Request = serde_json::from_value(value.clone()).unwrap();
        held += usize::from(!Screen::new(&request).held_back(&request).is_empty());
        match propose(serde_json::from_value(value.clone()).unwrap()) {
            Ok(basket) => {
                baskets += 1;
                sales += basket.sells.len();
                purchases += basket.buys.len();
                assert_eq!(
                    proved_checks(&request, &basket),
                    ((0, 0), (0, 0)),
                    "case {case}: {value}"
                );
            }
            Err(error) if error.contains("cannot be bought") => fund_refused += 1,
            Err(error) if error.starts_with("no basket") => basket_refused += 1,
            Err(_) => {}
        }
    }
    assert!(
        baskets > 2_000 && sales > 2_000 && purchases > 2_000,
        "{baskets} baskets, {sales} sales, {purchases} purchases"
    );
    assert!(
        held > 300 && fund_refused > 50 && basket_refused > 10,
        "{held} with a lot held back, {fund_refused} funds refused, {basket_refused} baskets refused"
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
    let lots = || json!([bond(0, "60", "1500"), lot(1, "WORLD", "160", "50", "8000")]);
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
        json!([lot(0, "WORLD", "160", "50", "8000")]),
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
            bond(1, "60", "1500"),
            lot(2, "WORLD", "160", "50", "8000")
        ])
    };
    // 900 short of 1,900. The bond lot at cost goes before the one with a gain,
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

#[test]
fn a_raise_covers_the_fees_of_its_own_sales() {
    let mut value = steady(
        "100",
        "1800",
        json!([bond(0, "60", "1400"), bond(1, "60", "1500")]),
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
            bond(0, "20", "500"),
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
fn what_the_offered_lots_cannot_raise_is_reported_and_not_refused() {
    let basket = run(steady("100", "1800", json!([bond(0, "20.5", "512.5")])));
    assert_eq!(sold(&basket), [(0, d("20"), Reason::Cash)]);
    assert_eq!(cash(&basket), (d("500"), d("400")));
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
    value["lots"] = json!([lot(0, "EAST", "50", "100", "2500"), bond(1, "40", "1000")]);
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
    let two = || json!([bond(0, "60", "1400"), bond(1, "60", "1500")]);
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
            json!([bond(0, "40", "1000"), lot(1, "EAST", "30", "100", "3000")]),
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
        value["lots"][1]["basis_usd"] = json!((d(bonds) * d("25")).to_string());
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
    // A loss realized on a fund ten days ago, or a fund that is not tradable,
    // refuses a review and does not refuse the cash run.
    for (fact, symbols, refusal) in [
        (
            "recent_losses",
            json!({"WORLD": ["2026-06-20"]}),
            "WORLD cannot be bought before 2026-07-21",
        ),
        (
            "non_tradable",
            json!(["WORLD"]),
            "WORLD cannot be bought: it is not tradable",
        ),
    ] {
        let mut value = short(true);
        value[fact] = symbols;
        let error = propose(serde_json::from_value(value.clone()).unwrap()).unwrap_err();
        assert!(error.starts_with(refusal), "{error}");
        value["review"] = json!(false);
        assert_eq!(sold(&run(value)), [(0, d("36"), Reason::Cash)]);
    }
    // Spare cash the section says to invest is a purchase: the run is refused
    // again, and with invest_cash off it is not.
    let mut spare = steady("0", "0", json!([]));
    spare["review"] = json!(false);
    spare["recent_losses"] = json!({"BONDS": ["2026-06-20"]});
    assert!(run(spare.clone()).buys.is_empty());
    spare["rebalancing_rule"]["invest_cash"] = json!(true);
    let error = propose(serde_json::from_value(spare).unwrap()).unwrap_err();
    assert!(
        error.starts_with("BONDS cannot be bought before 2026-07-21"),
        "{error}"
    );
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
            json!([bond(0, "60", "1400"), bond(1, "60", "1500")]),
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
        // Spare cash is spent only when the section says so.
        let to_funds = measures.cash_to_stock_usd + measures.cash_to_bond_usd;
        if section.invest_cash && spare {
            assert_eq!(to_funds, request.cash_usd - keep, "case {case}: {value}");
        } else {
            assert_eq!(to_funds, Decimal::ZERO, "case {case}: {value}");
        }
        // What is still short is short of lots: every whole share the rule
        // could sell has been sold.
        if measures.cash_short_usd > Decimal::ZERO {
            let mut rest: Request = serde_json::from_value(value.clone()).unwrap();
            let kept_back = Screen::new(&rest).held_back(&rest);
            rest.lots.retain(|lot| !kept_back.contains(&lot.lot));
            let (wait, _) = waiting(&rest).unwrap();
            for lot in rest.lots.iter().filter(|lot| !wait.contains(&lot.lot)) {
                let shares: Decimal = basket
                    .sells
                    .iter()
                    .filter(|sale| sale.lot == lot.lot)
                    .map(|sale| sale.shares)
                    .sum();
                assert_eq!(shares, lot.quantity.floor(), "case {case}: {value}");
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
