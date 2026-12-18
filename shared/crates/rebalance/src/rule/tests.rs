use super::*;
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
        "band": {"lower_trigger": "0.78", "lower_destination": "0.79",
                 "upper_destination": "0.81", "upper_trigger": "0.82"},
        "max_gain_per_excess": "0.25",
        "min_excess_share": "0.10",
        "trading_cost": "0.001",
        "min_order_usd": "0",
        "stock_buy": {"symbol": "WORLD", "mark": "50"},
        "bond_buy": {"symbol": "BONDS", "mark": "25"},
        "fees": {"commission_per_share": "0", "min_commission": "0", "spread_rate": "0", "limit_buffer": "0.02"},
        "spare_cash_usd": "1000"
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
           "holding_started": "2020-01-02"})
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
        value["min_order_usd"] = json!(minimum);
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
    value["spare_cash_usd"] = json!("0");
    value["fees"] = json!({"commission_per_share": "0.01", "min_commission": "1", "spread_rate": "0.001", "limit_buffer": "0.02"});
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
    assert!(refuse(&|v| v["band"]["upper_destination"] = json!("0.9")));
    assert!(refuse(&|v| v["min_excess_share"] = json!("0")));
    assert!(refuse(&|v| v["stock_buy"]["mark"] = json!("0")));
    assert!(refuse(&|v| v["stock_buy"]["symbol"] = json!("NOWHERE")));
    assert!(refuse(
        &|v| v["lots"] = json!([lot(0, "WORLD", "0", "50", "0")])
    ));
    assert!(refuse(&|v| v["unknown"] = json!(1)));
}
