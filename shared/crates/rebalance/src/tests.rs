//! What the proofs of `books::answer` and the books do not reach: reading a request, what is
//! refused, the facts the rule is given, and the answer turned back into orders and booked.
//! Every request goes through the program's own door, `crate::run`.
use crate::gate::{Beside, day};
use books::basket::{Bought, HeldLot, Related};
use rust_decimal::Decimal;
use serde_json::{Value, json};

fn d(text: &str) -> Decimal {
    text.parse().unwrap()
}

/// A figure of a reply.
fn n(value: &Value) -> Decimal {
    d(value.as_str().unwrap())
}

/// An invented world: the benchmark WORLD holds companies a, b and c at 50, 30 and 20 percent;
/// EAST holds only c; AAA is company a held directly. The policy is 80 percent stock, traded
/// below 78 percent to 79 and above 82 to 81. `held` are the household's stock and bonds.
fn request(held: &[(&str, &str)], lots: &[Value]) -> Value {
    let bond = |symbol: &str| ["BONDS", "NOTES"].contains(&symbol);
    let holdings: Vec<Value> = (held.iter())
        .map(|(symbol, value)| {
            let class = if bond(symbol) { "Bond" } else { "Equity" };
            json!({"symbol": symbol, "asset_class": class, "value_usd": value})
        })
        .collect();
    let covered = json!({"published_equity_weight": "1", "unweighted_equity_rows": 0,
                         "zero_weight_equity_rows": 0, "reported_categories": {}});
    let fund = |mark: &str| json!({"mark": mark, "asset_class": "US", "exposure": {"US": "1"}});
    let mut lots = lots.to_vec();
    for (at, lot) in lots.iter_mut().enumerate() {
        lot["lot_id"] = json!(format!("invented-{at}"));
    }
    json!({
        "schema_version": 1, "as_of": "2026-06-30",
        "cash_usd": "1000", "valued_cash_usd": "1000", "settled_cash_usd": null,
        "cash_needed_usd": "0", "review": true, "lots": lots,
        "rebalancing_rule": {
            "schema_version": 1, "target": "0.8",
            "band": {"lower_trigger": "0.78", "lower_destination": "0.79",
                     "upper_destination": "0.81", "upper_trigger": "0.82"},
            "review_months": [6, 12], "min_cash_reserve": "0",
            "stock_fund": "WORLD", "bond_fund": "BONDS",
            "fees": {"commission_per_share": "0", "min_commission": "0",
                     "spread_rate": "0", "limit_buffer": "0.02"},
            "max_gain_per_excess": "0.25", "min_excess_share": "0.10",
            "trading_cost": "0.001", "min_order_usd": "0", "invest_cash": false,
            "sheltered": {"buy_stock_order": [], "sell_stock_order": []},
            "cash_order": ["taxable"], "replacements": {}
        },
        "stock_buy": fund("50"), "bond_buy": fund("25"),
        "realized_trades": [], "non_tradable": [], "sheltered": [],
        "composition": {
            "projection": {
                "schema_version": 2, "composition_id": "a".repeat(64),
                "book": {"funds": {"WORLD": {"co:a": "0.5", "co:b": "0.3", "co:c": "0.2"},
                                   "EAST": {"co:c": "1"}},
                         "direct": {"AAA": "co:a"},
                         "fund_coverage": {"WORLD": covered, "EAST": covered}},
                "target_fund": "WORLD",
                "allocation": {"equity": "0.8", "bond": "0.2", "reit": "0", "cash": "0"},
                "holdings": holdings
            },
            "instruments": {"WORLD": "Equity", "EAST": "Equity", "AAA": "Equity",
                            "BONDS": "Bond", "NOTES": "Bond"},
            "max_company_drift_weight": "1"
        },
        "tax": null
    })
}

fn lot(symbol: &str, quantity: &str, price: &str, basis: &str) -> Value {
    json!({"symbol": symbol, "lot_id": null, "quantity": quantity, "price_usd": price,
           "basis_usd": basis, "acquired": "2020-01-02", "holding_started": "2020-01-02",
           "exposure": {"US": "1"}})
}

/// `value` with the `changes`, each at a path of keys.
fn with(mut value: Value, changes: &[(&str, Value)]) -> Value {
    for (path, new) in changes {
        *value.pointer_mut(path).expect(path) = new.clone();
    }
    value
}

fn wire(operation: &str, request: &Value) -> Result<Value, String> {
    crate::run(&serde_json::to_vec(&json!({"operation": operation, "request": request})).unwrap())
}

fn run(request: &Value) -> Value {
    wire("propose", request).unwrap()
}

fn rows(reply: &Value, pointer: &str, keys: &[&str]) -> Value {
    let rows = reply.pointer(pointer).unwrap().as_array().unwrap();
    let row = |row: &Value| keys.iter().map(|key| row[key].clone()).collect::<Value>();
    rows.iter().map(row).collect()
}

/// The lots sold, each with its shares and the step that sold it.
fn sold(reply: &Value) -> Value {
    rows(reply, "/basket/sells", &["lot", "shares", "reason"])
}

fn bought(reply: &Value) -> Value {
    rows(reply, "/basket/buys", &["symbol", "shares"])
}

fn barred(reply: &Value) -> Value {
    rows(reply, "/basket/barred", &["symbol", "buyable_on"])
}

/// Stock is 90 percent of 10,000, so 900 is to go to bonds; company c is 4,000 above its target,
/// all of it in EAST.
fn above(lots: &[Value]) -> Value {
    request(
        &[("WORLD", "4000"), ("EAST", "5000"), ("BONDS", "1000")],
        lots,
    )
}

/// On target, with 1,000 of cash and `needed` to be on hand, in a run that is not a review.
fn needing(needed: &str, lots: &[Value]) -> Value {
    with(
        request(&[("WORLD", "8000"), ("BONDS", "2000")], lots),
        &[
            ("/cash_needed_usd", json!(needed)),
            ("/review", json!(false)),
        ],
    )
}

const REPLACEMENTS: &str = "/rebalancing_rule/replacements";
const INVEST: &str = "/rebalancing_rule/invest_cash";
const FEES: &str = "/rebalancing_rule/fees";

#[test]
fn an_answer_becomes_orders_and_measures_and_the_receipt_books_them() {
    let east = [
        lot("EAST", "30", "100", "2900"),
        lot("EAST", "20", "100", "2000"),
    ];
    let reply = run(&above(&east));
    // The lot at cost goes first and whole, because its excess is cheap; then the other.
    assert_eq!(
        sold(&reply),
        json!([[1, "20", "band"], [0, "30", "excess"]])
    );
    assert_eq!(
        reply["basket"]["buys"],
        json!([{"symbol": "BONDS", "shares": "36", "mark": "25", "limit": "25.50",
                "mark_value_usd": "900.00", "limit_value_usd": "918.00",
                "commission_usd": "0.00", "spread_usd": "0.00"},
               {"symbol": "WORLD", "shares": "82", "mark": "50", "limit": "51.00",
                "mark_value_usd": "4100.00", "limit_value_usd": "4182.00",
                "commission_usd": "0.00", "spread_usd": "0.00"}])
    );
    let measures = &reply["basket"]["measures"];
    for (measure, figure) in [
        ("household_usd", "10000"),
        ("stock_before_usd", "9000"),
        ("stock_after_usd", "8100"),
        ("band_usd", "900"),
        ("band_shortfall_usd", "0"),
        ("drift_before_usd", "4000"),
        ("drift_after_usd", "0"),
        ("sold_usd", "5000"),
        ("gains_usd", "100"),
    ] {
        assert_eq!(n(&measures[measure]), d(figure), "{measure}");
    }
    let keys: Vec<&String> = reply.as_object().unwrap().keys().collect();
    assert_eq!(keys, ["basket", "realized", "receipt"]);
    let receipt = &reply["receipt"];
    assert_eq!(receipt["violations"], json!([]));
    assert_eq!(
        rows(&reply, "/receipt/sells", &["source_index", "quantity"]),
        json!([[1, "20"], [0, "30"]])
    );
    assert_eq!(
        rows(&reply, "/receipt/purchases", &["symbol", "quantity"]),
        json!([["BONDS", 36], ["WORLD", 82]])
    );
}

#[test]
fn bonds_buy_the_benchmark_fund_and_stock_is_measured_after_its_whole_shares() {
    // 900 of stock is wanted. Bonds of 40 a share sell for 920, two shares of the fund buy 800.
    let below = request(
        &[("WORLD", "7000"), ("BONDS", "3000")],
        &[lot("BONDS", "75", "40", "2925")],
    );
    let reply = run(&with(below, &[("/stock_buy/mark", json!("400"))]));
    assert_eq!(sold(&reply), json!([[0, "23", "band"]]));
    assert_eq!(bought(&reply), json!([["WORLD", "2"]]));
    let measures = &reply["basket"]["measures"];
    assert_eq!(n(&measures["stock_after_usd"]), d("7800"));
    assert_eq!(n(&measures["band_shortfall_usd"]), d("100"));
}

#[test]
fn the_settings_reach_the_company_steps_and_what_they_leave_is_named() {
    let limit = "/composition/max_company_drift_weight";
    // Company a is 1,500 above its target, in a stock with an 80 percent gain. The limit is a
    // tenth of the household, and each dollar sold removes 50 cents: ten shares.
    let held = [("WORLD", "5000"), ("AAA", "3000"), ("BONDS", "2000")];
    let value = request(&held, &[lot("AAA", "30", "100", "600")]);
    assert_eq!(sold(&run(&value)), json!([]));
    let reply = run(&with(value, &[(limit, json!("0.10"))]));
    assert_eq!(sold(&reply), json!([[0, "10", "company_limit"]]));
    let left = &reply["basket"]["measures"]["largest_excess_after"];
    assert_eq!(
        (&left["company"], n(&left["usd"])),
        (&json!("co:a"), d("1000"))
    );
    // Sold by the band and then for the limit, a lot is one row, with the band's reason.
    let held = [("WORLD", "5000"), ("AAA", "4000"), ("BONDS", "1000")];
    let value = request(&held, &[lot("AAA", "40", "100", "1000")]);
    let reply = run(&with(value, &[(limit, json!("0.10"))]));
    assert_eq!(sold(&reply), json!([[0, "21", "band"]]));
    // A stock held directly is sold for its excess until its own company is on target.
    let held = [
        ("WORLD", "4000"),
        ("AAA", "2500"),
        ("EAST", "2000"),
        ("BONDS", "2125"),
    ];
    let reply = run(&request(&held, &[lot("AAA", "25", "100", "2500")]));
    assert_eq!(sold(&reply), json!([[0, "5", "excess"]]));
    // An order of less than the least is left out and named.
    let held = [("WORLD", "6000"), ("EAST", "2000"), ("BONDS", "2000")];
    let value = request(&held, &[lot("EAST", "20", "100", "2000")]);
    let small = with(value, &[("/rebalancing_rule/min_order_usd", json!("2500"))]);
    let reply = run(&small);
    assert_eq!(sold(&reply), json!([]));
    assert_eq!(reply["basket"]["below_minimum"], json!(["EAST"]));
    // A company no lot can bring back is named; the receipt notes it, and the basket stands.
    let reply = run(&with(above(&[]), &[(limit, json!("0.05"))]));
    let outside = &reply["basket"]["outside_company_limit"];
    assert_eq!(*outside, json!(["co:a", "co:b", "co:c"]));
    let note = "Outside the company limit: co:a (too little), co:b (too little), co:c (too much)";
    assert_eq!(reply["receipt"]["notes"], json!([note]));
    assert_eq!(reply["receipt"]["violations"], json!([]));
}

/// Each security is looked through by itself, beside the benchmark, in a book that names them all.
#[test]
fn an_estimated_identity_of_another_security_does_not_stop_the_rule() {
    let asked = |estimated: Value| {
        let mut request = above(&[lot("EAST", "50", "100", "4000")]);
        request["composition"]["projection"]["book"]["estimated_identity_symbols"] = estimated;
        wire("propose", &request)
    };
    let plain = asked(json!([])).unwrap();
    assert_eq!(sold(&plain), json!([[0, "9", "band"]]));
    // AAA is in the book and nowhere else in the request.
    for estimated in [json!(["AAA"]), json!(["AAA", "EAST", "WORLD"])] {
        assert_eq!(asked(estimated).unwrap()["basket"], plain["basket"]);
    }
    let absent = asked(json!(["ELSEWHERE"])).unwrap_err();
    assert!(absent.contains("estimate for absent security"), "{absent}");
}

#[test]
fn a_stock_waits_for_the_long_term_rate_and_a_fund_does_not() {
    // One holding of 1,000 beside 7,000 of the benchmark, in two lots.
    let held = |symbol: &str, basis: &str, recent: &str| {
        let lots = [
            lot(symbol, "5", "100", "500"),
            lot(symbol, "5", "100", basis),
        ];
        let value = request(
            &[("WORLD", "7000"), (symbol, "1000"), ("BONDS", "2000")],
            &lots,
        );
        let reply = run(&with(value, &[("/lots/1/holding_started", json!(recent))]));
        (sold(&reply), reply["basket"]["held_back"].clone())
    };
    // The stock is held back whole while its last gain lot turns long-term this year.
    let until = json!([{"symbol": "AAA", "long_term_on": "2026-07-02"}]);
    assert_eq!(held("AAA", "500", "2025-07-01"), (json!([]), until));
    let last_day = json!([{"symbol": "AAA", "long_term_on": "2026-07-01"}]);
    assert_eq!(held("AAA", "500", "2025-06-30"), (json!([]), last_day));
    // When that lot turns long-term next year only the long-term lot is sold.
    let first = json!([[0, "5", "excess"]]);
    assert_eq!(held("AAA", "500", "2026-01-15"), (first, json!([])));
    // A lot at a loss does not wait, nor does a fund.
    let both = json!([[0, "5", "excess"], [1, "5", "excess"]]);
    assert_eq!(held("AAA", "510", "2026-06-01"), (both.clone(), json!([])));
    assert_eq!(held("EAST", "500", "2026-06-01"), (both, json!([])));
}

#[test]
fn a_sale_on_the_anniversary_is_short_term_in_the_receipt() {
    for (started, long_term) in [("2025-06-30", false), ("2025-06-29", true)] {
        let value = above(&[lot("EAST", "50", "100", "5000")]);
        let reply = run(&with(value, &[("/lots/0/holding_started", json!(started))]));
        let sales = rows(&reply, "/receipt/sells", &["long_term"]);
        assert_eq!(sales, json!([[long_term]]), "{started}");
    }
}

#[test]
fn figures_are_read_to_the_cent_and_the_cash_to_keep_up_to_it() {
    // 100.004 is booked as 100.00, which a reserve of 100 asks for.
    let world = [lot("WORLD", "160", "50", "6000")];
    let short = |reserve: &str| {
        let reserve = ("/rebalancing_rule/min_cash_reserve", json!(reserve));
        run(&with(
            needing("0", &world),
            &[("/cash_usd", json!("100.004")), reserve],
        ))
    };
    assert_eq!(sold(&short("100")), json!([]));
    assert_eq!(sold(&short("100.004")), json!([[0, "1", "cash"]]));
    // 8,200.004 of 10,000.004 is at the trigger, and 8,200.006 of 10,000.006 a cent past it.
    for (stock, asked) in [("8200.004", "0"), ("8200.006", "100.01")] {
        let reply = run(&request(&[("WORLD", stock), ("BONDS", "1800")], &[]));
        assert_eq!(n(&reply["basket"]["measures"]["band_usd"]), d(asked));
    }
}

#[test]
fn parts_of_a_share_are_sold_with_the_whole_position_only() {
    let mut lots = vec![
        lot("EAST", "30.750000001", "100", "3075"),
        lot("EAST", "0.5", "100", "50"),
    ];
    let reply = run(&above(&lots));
    assert_eq!(
        sold(&reply),
        json!([[0, "30.750000001", "band"], [1, "0.5", "excess"]])
    );
    let left = ["remaining_quantity", "released_basis_usd"];
    assert_eq!(
        rows(&reply, "/receipt/sells", &left),
        json!([["0", "3075"], ["0", "50"]])
    );
    // A lot that is not offered, here for its price of nothing, keeps the position.
    lots.push(lot("EAST", "1", "0", "1"));
    let refused = wire("propose", &above(&lots)).map(|reply| sold(&reply));
    assert_eq!(refused, Ok(json!([[0, "30", "band"]])));
}

#[test]
fn a_walk_reads_the_dates_the_references_and_every_decimal_of_a_lot() {
    // Each lot is worth 250 and lies 50 from its cost, but the last, which lies closer.
    let row = |basis: &str, day: &str| {
        let since = [("/acquired", json!(day)), ("/holding_started", json!(day))];
        with(lot("BONDS", "10", "25", basis), &since)
    };
    let lots = [
        row("200", "2026-01-05"),
        row("200", "2022-03-01"),
        row("300", "2021-03-01"),
        row("200", "2022-03-01"),
        row("260", "2026-01-05"),
    ];
    // Long-term first, then the oldest, then by reference.
    let order = rows(&run(&needing("2250", &lots)), "/basket/sells", &["lot"]);
    assert_eq!(order, json!([[4], [2], [1], [3], [0]]));
    // A price converted at a rate of 28 digits, and shares to the ninth decimal.
    let price = "24.690123456789012345678901234";
    let fine = |basis: &str| lot("BONDS", "10.123456789", price, basis);
    let lots = [fine("200.1234567890123456789012345"), fine("249.9")];
    let reply = run(&needing("1100", &lots));
    assert_eq!(sold(&reply), json!([[1, "5", "cash"]]));
    let worth = &reply["basket"]["sells"][0]["value_usd"];
    assert_eq!(n(worth), d("5") * d(price));
}

#[test]
fn what_ran_out_is_said_and_a_lot_worth_nothing_does_not_stop_the_rule() {
    // The walks reach a lot under one share last, and exit its security. Both then run out.
    let lots = [
        lot("WORLD", "5", "50", "250"),
        lot("EAST", "0.4", "100", "40"),
        lot("WORLD", "2", "50", "150"),
        lot("BONDS", "0.3", "25", "7.5"),
    ];
    let reply = run(&needing("1900", &lots));
    let cash = "cash";
    assert_eq!(
        sold(&reply),
        json!([
            [3, "0.3", cash],
            [0, "5", cash],
            [2, "2", cash],
            [1, "0.4", cash]
        ])
    );
    let ran_out = |reply: &Value| reply["basket"]["exhausted"].clone();
    assert_eq!(ran_out(&reply), json!({"stock": true, "bonds": true}));
    // Bonds are short of what is needed, and stock covers the rest.
    let lots = [
        lot("BONDS", "4", "25", "100"),
        lot("WORLD", "9", "50", "400"),
    ];
    let reply = run(&needing("1200", &lots));
    assert_eq!(ran_out(&reply), json!({"stock": false, "bonds": true}));
    // A price that rounds to nothing.
    let lots = [
        lot("WORLD", "60", "0.000000000000001", "20"),
        lot("BONDS", "3", "25", "60"),
    ];
    assert_eq!(sold(&run(&needing("5000", &lots))), json!([[1, "3", cash]]));
}

#[test]
fn a_recent_loss_bars_a_fund_until_a_day_that_is_named() {
    let one = |symbol: &str, day: &str, result: &str, listed: Value| {
        let trade = json!([{"symbol": symbol, "date": day, "result_usd": result}]);
        let value = above(&[lot("EAST", "50", "100", "2500")]);
        let facts = [("/realized_trades", trade), (REPLACEMENTS, listed)];
        let reply = run(&with(value, &facts));
        // The band's 900 buys the bond fund, or stays cash.
        let bonds = barred(&reply)[0][0] != "BONDS";
        let expected = if bonds {
            json!([["BONDS", "36"]])
        } else {
            json!([])
        };
        assert_eq!(bought(&reply), expected);
        barred(&reply)
    };
    for (symbol, day, result, named) in [
        (
            "WORLD",
            "2026-06-10",
            "-1",
            json!([["WORLD", "2026-07-11"]]),
        ),
        (
            "WORLD",
            "2026-05-31",
            "-0.01",
            json!([["WORLD", "2026-07-01"]]),
        ),
        ("WORLD", "2026-05-30", "-1", json!([])),
        ("WORLD", "2026-06-10", "0", json!([])),
        (
            "BONDS",
            "2026-06-30",
            "-1",
            json!([["BONDS", "2026-07-31"]]),
        ),
        ("BONDS", "2026-07-01", "-1", json!([])),
        ("OTHER", "2026-06-10", "-1", json!([])),
    ] {
        assert_eq!(one(symbol, day, result, json!({})), named, "{symbol} {day}");
    }
    // A loss counts on what its security lists, and not the other way.
    let lost = |listed| one("OTHER", "2026-06-20", "-1", listed);
    let named = json!([["WORLD", "2026-07-21"]]);
    assert_eq!(lost(json!({"OTHER": ["EAST", "WORLD"]})), named);
    assert_eq!(lost(json!({"WORLD": ["OTHER"]})), json!([]));
}

#[test]
fn a_run_that_can_buy_nothing_is_not_held_to_purchases_it_will_not_make() {
    // 900 is missing, and the one bond lot is at a loss of 10. A review can buy the bond fund, so
    // the lot is held back. A run that only raises cash buys nothing, and sells it.
    let short = needing("1900", &[lot("BONDS", "60", "25", "1510")]);
    let review = |value: &Value| with(value.clone(), &[("/review", json!(true))]);
    let sale = json!([[0, "36", "cash"]]);
    assert_eq!(sold(&run(&short)), sale);
    assert_eq!(sold(&run(&review(&short))), json!([]));
    // A barred fund is named, and one that may not be bought stops the run, only when it buys.
    let trade = json!([{"symbol": "WORLD", "date": "2026-06-20", "result_usd": "-1"}]);
    let lost = with(short.clone(), &[("/realized_trades", trade)]);
    assert_eq!(barred(&run(&lost)), json!([]));
    assert_eq!(
        barred(&run(&review(&lost))),
        json!([["WORLD", "2026-07-21"]])
    );
    let stopped = with(short, &[("/non_tradable", json!(["WORLD"]))]);
    assert_eq!(sold(&run(&stopped)), sale);
    let refused = wire("propose", &review(&stopped)).unwrap_err();
    assert_eq!(refused, "WORLD cannot be bought: it is not tradable");
    // Spare cash that is to be invested is a purchase.
    let trade = json!([{"symbol": "BONDS", "date": "2026-06-20", "result_usd": "-1"}]);
    let spare = with(needing("0", &[]), &[("/realized_trades", trade)]);
    assert_eq!(barred(&run(&spare)), json!([]));
    let spare = run(&with(spare, &[(INVEST, json!(true))]));
    assert_eq!(barred(&spare), json!([["BONDS", "2026-07-21"]]));
    assert_eq!(bought(&spare), json!([]));
}

/// What a request states in Canadian dollars: each lot's pool and its three costs.
fn tax(basis: &[(&str, [&str; 3])]) -> Value {
    let native: serde_json::Map<String, Value> = (basis.iter().enumerate())
        .map(|(at, (pool, costs))| (at.to_string(), json!({"pool": pool, "costs_cad": costs})))
        .collect();
    json!({"owner_index": 0, "owner_evidenced": true, "low": null, "high": null,
           "reference": {"year": 2026, "usd_per_cad": "0.8", "joint": false,
                         "people": [{"born": "1980-01-01", "us": [], "canada": [],
                                     "canada_losses": "42"}],
                         "us_losses": ["1000", "2600"]},
           "native_basis": native, "buy_pools": {}, "provenance": "invented"})
}

#[test]
fn a_loss_is_held_back_beside_what_was_acquired_near_or_may_be_bought() {
    // A lot of EAST at a loss after one of `symbol`, not offered, of `day`.
    let held = |symbol: &str, day: &str, listed: Value| {
        let near = with(lot(symbol, "1", "0", "1"), &[("/acquired", json!(day))]);
        let value = above(&[near, lot("EAST", "50", "100", "6000")]);
        sold(&run(&with(value, &[(REPLACEMENTS, listed)]))) == json!([])
    };
    let none = || json!({});
    for (symbol, day, listed, back) in [
        // From 31 days before the order.
        ("EAST", "2026-05-29", none(), false),
        ("EAST", "2026-05-30", none(), true),
        ("EAST", "2026-06-30", none(), true),
        // Another security counts only when the lot's own lists it.
        ("AAA", "2026-06-20", none(), false),
        ("AAA", "2026-06-20", json!({"EAST": ["AAA"]}), true),
        ("AAA", "2026-06-20", json!({"AAA": ["EAST"]}), false),
        // So does a fund the rule buys.
        ("AAA", "2020-01-02", json!({"EAST": ["BONDS"]}), true),
        ("AAA", "2020-01-02", json!({"BONDS": ["EAST"]}), false),
    ] {
        assert_eq!(
            held(symbol, day, listed.clone()),
            back,
            "{symbol} {day} {listed}"
        );
    }
    // A loss in Canadian dollars alone, at any of the three costs, is held back beside its pool:
    // an acquisition's or a purchase's. A share is worth 125 CAD.
    let pooled = |costs: [&str; 3], other: &str, buys: Value| {
        let near = with(
            lot("AAA", "1", "0", "1"),
            &[("/acquired", json!("2026-06-20"))],
        );
        let mut value = above(&[near, lot("EAST", "50", "100", "2500")]);
        value["tax"] = tax(&[(other, ["1", "1", "1"]), ("P", costs)]);
        value["tax"]["buy_pools"] = buys;
        let reply = run(&value);
        assert_eq!(reply["receipt"]["violations"], json!([]));
        sold(&reply) == json!([])
    };
    let (gain, loss) = ("6000", "6500");
    assert!(!pooled([gain; 3], "P", none()));
    for costs in [[loss, gain, gain], [gain, loss, gain], [gain, gain, loss]] {
        assert!(pooled(costs, "P", none()), "{costs:?}");
        assert!(!pooled(costs, "Q", none()), "{costs:?}");
        assert!(pooled(costs, "Q", json!({"BONDS": "P"})), "{costs:?}");
    }
}

#[test]
fn a_lot_is_judged_on_what_its_canadian_pool_cost_as_the_books_release_it() {
    // Two lots of 45 shares are one pool, worth 125 CAD a share; more of EAST was bought near.
    let judged = |costs: [&str; 2]| {
        let half = lot("EAST", "45", "100", "4000");
        let near = with(
            lot("AAA", "1", "0", "1"),
            &[("/acquired", json!("2026-06-20"))],
        );
        let mut value = needing("1500", &[half.clone(), half, near]);
        value["lots"][1]["basis_usd"] = json!("4001");
        value["composition"]["projection"]["holdings"][0]["symbol"] = json!("EAST");
        value["tax"] = tax(&[
            ("EAST", [costs[0]; 3]),
            ("EAST", [costs[1]; 3]),
            ("EAST", ["1"; 3]),
        ]);
        let reply = run(&value);
        assert_eq!(rows(&reply, "/receipt/violations", &["kind"]), json!([]));
        !sold(&reply).as_array().unwrap().is_empty()
    };
    // The first lot cost less than it is worth, and the pool more; then the other way.
    assert!(!judged(["4500", "9000"]));
    assert!(judged(["5800", "4500"]));
    // A share brings 10,000 US cents. Less the margin of 7 that covers 12,491 Canadian, and
    // two fewer in a pool of three lots: 11,364.99 dollars for its 91 shares.
    assert!(judged(["4500", "6863.99"]));
    assert!(!judged(["4500", "6864.00"]));
}

/// A household of 60 percent stock, traded below 55 percent to 57 and above 66 to 63, with an
/// RRSP of EAST 2,000, NOTES 1,000 and 500 of cash, and a TFSA of WORLD 1,500 and NOTES 500.
/// Stock is 8,500 of 11,500, and the band sells 1,255.
fn sheltered(sell_stock_order: &[&str]) -> Value {
    let account = |at: usize, name: &str, stock: [&str; 2], notes: &str, cash: &str| {
        json!({"account": at, "name": name, "cash_usd": cash, "withholding_rate": "0",
               "stock": {"symbol": stock[0], "value_usd": stock[1]},
               "bond": {"symbol": "NOTES", "value_usd": notes},
               "last_bought": {"stock": null, "bond": null}})
    };
    let held = [
        ("WORLD", "6500"),
        ("EAST", "2000"),
        ("BONDS", "1000"),
        ("NOTES", "1500"),
    ];
    let value = request(&held, &[lot("WORLD", "100", "50", "4000")]);
    let mut value = with(
        value,
        &[
            ("/rebalancing_rule/target", json!("0.6")),
            (
                "/rebalancing_rule/band",
                json!({"lower_trigger": "0.55", "lower_destination": "0.57",
                       "upper_destination": "0.63", "upper_trigger": "0.66"}),
            ),
            (
                "/composition/projection/allocation",
                json!({"equity": "0.6", "bond": "0.4", "reit": "0", "cash": "0"}),
            ),
            (
                "/rebalancing_rule/sheltered/sell_stock_order",
                json!(sell_stock_order),
            ),
            (
                "/sheltered",
                json!([
                    account(3, "RRSP", ["EAST", "2000"], "1000", "500"),
                    account(8, "TFSA", ["WORLD", "1500"], "500", "0")
                ]),
            ),
        ],
    );
    let cash = json!({"symbol": "USD", "asset_class": "Cash", "value_usd": "500"});
    let holdings = &mut value["composition"]["projection"]["holdings"];
    holdings.as_array_mut().unwrap().push(cash);
    value
}

fn exchanged(reply: &Value) -> Value {
    let keys = ["account", "name", "stock_usd", "bond_usd", "cash_usd"];
    rows(reply, "/basket/exchanges", &keys)
}

#[test]
fn sheltered_exchanges_are_listed_and_move_the_company_figures() {
    // The RRSP's EAST is sold, and its cash and the proceeds buy NOTES. Company c was 1,600 above
    // its target; it falls by the 1,255 sold and rises by its fifth of the 1,255 less in stock.
    let reply = run(&sheltered(&["RRSP", "TFSA"]));
    assert_eq!(
        exchanged(&reply),
        json!([[3, "RRSP", "-1255", "1755", "-500"]])
    );
    assert_eq!((sold(&reply), bought(&reply)), (json!([]), json!([])));
    let measures = &reply["basket"]["measures"];
    assert_eq!(n(&measures["sheltered_usd"]), d("-1255"));
    assert_eq!(n(&measures["stock_after_usd"]), d("7245"));
    assert_eq!(n(&measures["drift_after_usd"]), d("596"));
    let review = &reply["receipt"]["composition"]["fixed_target_drift_usd"];
    assert_eq!(
        n(&review["co:c"]),
        d("2000") + d("1300") - d("1255") - d("1380")
    );
    // With the TFSA first, the RRSP only invests its cash.
    let reply = run(&sheltered(&["TFSA", "RRSP"]));
    assert_eq!(
        exchanged(&reply),
        json!([
            [3, "RRSP", "0", "500", "-500"],
            [8, "TFSA", "-1255", "1255", "0"]
        ])
    );
}

#[test]
fn a_barred_sheltered_fund_is_named_and_a_sheltered_purchase_bars_a_loss() {
    // NOTES is barred. The RRSP would buy it with its cash, and the TFSA by exchange.
    let trade = json!([{"symbol": "NOTES", "date": "2026-06-20", "result_usd": "-40"}]);
    let lost = |value: Value| with(value, &[("/realized_trades", trade.clone())]);
    let named = json!([["NOTES", "2026-07-21"]]);
    let no_cash = ("/sheltered/0/cash_usd", json!("0"));
    for value in [
        sheltered(&[]),
        with(sheltered(&["TFSA"]), std::slice::from_ref(&no_cash)),
    ] {
        let reply = run(&lost(value));
        assert_eq!(barred(&reply), named);
        assert_eq!(exchanged(&reply), json!([]));
        assert_eq!(bought(&reply)[0][0], "BONDS");
    }
    // An account that would buy nothing bars nothing.
    let idle = with(sheltered(&[]), std::slice::from_ref(&no_cash));
    assert_eq!(barred(&run(&lost(idle.clone()))), json!([]));
    let stopped = with(sheltered(&[]), &[("/non_tradable", json!(["NOTES"]))]);
    let refused = "NOTES in RRSP cannot be bought: it is not tradable";
    assert_eq!(wire("propose", &stopped).unwrap_err(), refused);
    // WORLD, here at a loss, lists NOTES: its sale waits when the RRSP buys NOTES, or lately did.
    let related = [
        (REPLACEMENTS, json!({"WORLD": ["NOTES"]})),
        ("/lots/0/basis_usd", json!("6000")),
        ("/rebalancing_rule/stock_fund", json!("EAST")),
        ("/composition/projection/target_fund", json!("EAST")),
    ];
    let sells = |value: &Value| sold(&run(&with(value.clone(), &related))) != json!([]);
    assert!(sells(&idle));
    assert!(!sells(&sheltered(&[])));
    for (day, sold) in [("2026-06-20", false), ("2026-05-20", true)] {
        let last = ("/sheltered/0/last_bought/bond", json!(day));
        assert_eq!(sells(&with(idle.clone(), &[last])), sold, "{day}");
    }
}

#[test]
fn withdrawals_follow_the_cash_order_and_reach_the_receipt() {
    // 5,600 is short. The TFSA gives the 2,000 it holds and withholds nothing; the one lot offered
    // raises 1,000; the RRSP, withheld at 30 percent, gives the last 2,450 of its 3,500 gross,
    // and 150 stays missing.
    let changes = [
        ("/cash_needed_usd", json!("6600")),
        ("/review", json!(false)),
        ("/lots/0/quantity", json!("20")),
        ("/sheltered/0/withholding_rate", json!("0.3")),
        (
            "/rebalancing_rule/cash_order",
            json!(["TFSA", "taxable", "RRSP"]),
        ),
    ];
    let reply = run(&with(sheltered(&[]), &changes));
    assert_eq!(sold(&reply), json!([[0, "20", "cash"]]));
    let listed = json!([
        ["TFSA", "2000", "0", "2000"],
        ["RRSP", "3500", "1050", "2450"]
    ]);
    let keys = ["name", "gross_usd", "withheld_usd", "net_usd"];
    assert_eq!(rows(&reply, "/basket/withdrawals", &keys), listed);
    assert_eq!(rows(&reply, "/receipt/withdrawals", &keys), listed);
    assert_eq!(
        exchanged(&reply),
        json!([
            [3, "RRSP", "-2000", "-1000", "3000"],
            [8, "TFSA", "-1500", "-500", "2000"]
        ])
    );
    let measures = &reply["basket"]["measures"];
    assert_eq!(n(&measures["cash_raised_usd"]), d("5450"));
    assert_eq!(n(&measures["cash_short_usd"]), d("150"));
    assert_eq!(n(&measures["stock_after_usd"]), d("4000"));
}

#[test]
fn the_rule_offers_every_lot_it_may_sell_and_no_other() {
    let row = |symbol: &str, basis: &str| lot(symbol, "3", "100", basis);
    let mut value = needing(
        "90000",
        &[
            row("EAST", "300"),
            // 1, 2: twins; 3: told apart from them by its cost; 4, 5: by their references.
            row("EAST", "301"),
            row("EAST", "301"),
            row("EAST", "302"),
            row("EAST", "303"),
            row("EAST", "303"),
            // 6: not tradable; 7: no price; 8: no class; 9: a bond.
            row("AAA", "300"),
            lot("WORLD", "3", "0", "300"),
            row("UNCLASSED", "300"),
            row("BONDS", "300"),
        ],
    );
    value["composition"]["projection"]["holdings"][0]["symbol"] = json!("EAST");
    value["non_tradable"] = json!(["AAA"]);
    for at in [1, 2] {
        value["lots"][at]["lot_id"] = json!("split");
        value["lots"][at]["originating_reference"] = json!(true);
    }
    let reply = run(&value);
    let mut offered: Vec<u64> = (rows(&reply, "/basket/sells", &["lot"]).as_array().unwrap())
        .iter()
        .map(|row| row[0].as_u64().unwrap())
        .collect();
    offered.sort_unstable();
    assert_eq!(offered, [0, 3, 4, 5, 9]);
    assert_eq!(reply["receipt"]["violations"], json!([]));
    // One reference on two lots that were not split from one order.
    value["lots"][2]["originating_reference"] = json!(false);
    value["lots"][1]["originating_reference"] = json!(false);
    let kinds = rows(&run(&value), "/receipt/violations", &["kind"]);
    assert_eq!(kinds, json!([["lot_identity"]]));
}

/// The band sells 9 shares of EAST, at a loss of 20 a share, for 18 of the bond fund.
fn at_a_loss() -> Value {
    let mut value = above(&[lot("EAST", "50", "100", "6000")]);
    value["rebalancing_rule"]["fees"] = json!({"commission_per_share": "0.01",
        "min_commission": "1", "spread_rate": "0.01", "limit_buffer": "0.02"});
    value["bond_buy"]["mark"] = json!("48");
    value["tax"] = tax(&[("EAST", ["7500", "5000", "10000"])]);
    value
}

#[test]
fn the_books_release_cost_convert_and_price_the_year() {
    let mut value = at_a_loss();
    value["valued_cash_usd"] = json!("1200");
    let reply = run(&value);
    assert_eq!(sold(&reply), json!([[0, "9", "band"]]));
    assert_eq!(n(&reply["realized"]["losses_usd"]), d("180"));
    let receipt = &reply["receipt"];
    assert_eq!(
        (&receipt["status"], &receipt["violations"]),
        (&json!("limited"), &json!([]))
    );
    let is = |row: &Value, figures: &[(&str, &str)]| {
        for (pointer, figure) in figures {
            assert_eq!(
                n(row.pointer(pointer).expect(pointer)),
                d(figure),
                "{pointer}"
            );
        }
    };
    // 899 after the commission is 1,123.75 Canadian, and 9 of the 50 shares are released.
    is(
        &receipt["sells"][0],
        &[
            ("/gross_proceeds_usd", "900"),
            ("/commission_usd", "1"),
            ("/released_basis_usd", "1080"),
            ("/remaining_basis_usd", "4920"),
            ("/remaining_quantity", "41"),
            ("/tax_gain_usd", "-181"),
            ("/released_basis_cad/0", "1350"),
            ("/ca_gain_cad/0", "-226.25"),
            ("/ca_gain_cad/1", "223.75"),
            ("/ca_gain_cad/2", "-676.25"),
        ],
    );
    is(
        &receipt["purchases"][0],
        &[("/basis_usd", "865"), ("/basis_cad", "1081.25")],
    );
    // 18 shares are 864 at the mark and 881.28 at the limit; the spreads are 9.00 and 8.64.
    is(
        &receipt["booking"],
        &[
            ("/gross_proceeds_usd", "900"),
            ("/bought_at_marks_usd", "864"),
            ("/bought_at_limits_usd", "881.28"),
            ("/commissions_usd", "2"),
            ("/spread_allowance_usd", "17.64"),
            ("/transaction_cost", "19.64"),
            ("/closing_usd_at_marks", "1016.36"),
            ("/closing_usd_at_limits", "999.08"),
            ("/closing_cad_pools/EAST/shares", "41"),
            ("/closing_cad_pools/EAST/basis_cad/2", "8200"),
            ("/closing_cad_pools/BONDS/basis_cad/0", "1081.25"),
        ],
    );
    is(
        &reply["basket"]["measures"],
        &[("/estimated_fees_usd", "19.64")],
    );
    is(
        receipt,
        &[
            ("/opening_allocation/US", "5000"),
            ("/opening_allocation/Cash", "1200"),
            ("/allocation/US", "4964"),
            ("/allocation/Cash", "1216.36"),
            ("/tax/sale_gain_lt_usd", "-181"),
            ("/tax/reference/sale_gain_cad", "-226.25"),
            ("/tax/reference/sourcing/foreign_loss_usd", "3781"),
        ],
    );
    let year = |when: &str| &receipt["tax"]["reference"][when]["canada"][0]["losses"];
    assert!(n(year("after")) > n(year("before")));
    // The rate is read to twelve decimals, and a conversion is to the nearest cent.
    let at = |rate: &str| {
        let rate = ("/tax/reference/usd_per_cad", json!(rate));
        run(&with(at_a_loss(), &[rate]))["receipt"].clone()
    };
    let (read, stated) = (at("0.731234567891"), at("0.7312345678912345678"));
    is(&read["purchases"][0], &[("/basis_cad", "1182.93")]);
    assert_eq!(
        (&read["sells"], &read["booking"]),
        (&stated["sells"], &stated["booking"])
    );
}

#[test]
fn a_return_needs_every_canadian_cost_and_an_owner_is_not_asserted() {
    let mut value = at_a_loss();
    value["tax"]["owner_evidenced"] = json!(false);
    let receipt = &run(&value)["receipt"];
    assert_eq!(receipt["sells"][0]["owner_index"], Value::Null);
    assert_eq!(receipt["purchases"][0]["owner_index"], Value::Null);
    assert_eq!(receipt["tax"]["tax_owner_index"], 0);
    let says = |receipt: &Value, words: &str| {
        let said = receipt["unsupported"].as_array().unwrap();
        said.iter().any(|s| s.as_str().unwrap().contains(words))
    };
    assert!(says(receipt, "legal tax attribution"));
    value["tax"]["native_basis"] = json!({});
    let receipt = &run(&value)["receipt"];
    assert_eq!(
        (&receipt["status"], &receipt["tax"]),
        (&json!("limited"), &Value::Null)
    );
    assert!(says(receipt, "CAD basis coverage is incomplete"));
}

/// Whether a loss is refused when the rule's basket for `value` is booked beside another list.
fn refused_beside(value: &Value, change: &dyn Fn(&mut Beside)) -> bool {
    let request = serde_json::from_value(value.clone()).unwrap();
    let (basket, mut rows) = crate::rule::propose(&request).unwrap();
    change(&mut rows.beside);
    let receipt = crate::verify::finalize(&request, &basket, &rows).unwrap();
    receipt.violations.iter().any(|v| v.kind == "wash_sale")
}

#[test]
fn the_receipt_refuses_a_booked_loss_in_either_country_beside_its_list() {
    let value = at_a_loss();
    assert!(!refused_beside(&value, &|_| ()));
    let pair = |b: &Beside| Related {
        a: b.lots[0].security,
        b: b.buys[0].security,
    };
    assert!(refused_beside(&value, &|b| b.related.push(pair(b))));
    let near = |b: &mut Beside| {
        let day = day("2026-06-10".parse().unwrap());
        b.lots.push(HeldLot { day, ..b.lots[0] });
    };
    assert!(refused_beside(&value, &near));
    // With a gain in US dollars, a loss at one Canadian cost is refused beside its pool.
    let pooled = |costs: [&str; 3]| {
        let mut value = at_a_loss();
        value["lots"][0]["basis_usd"] = json!("2500");
        value["tax"] = tax(&[("EAST", costs)]);
        refused_beside(&value, &|b| {
            let pool = b.lots[0].pool;
            b.buys = vec![Bought { pool, ..b.buys[0] }];
        })
    };
    let (gain, loss) = ("5000", "7500");
    assert!(!pooled([gain; 3]));
    for costs in [[loss, gain, gain], [gain, loss, gain], [gain, gain, loss]] {
        assert!(pooled(costs), "{costs:?}");
    }
}

#[test]
fn cash_proof_is_about_the_verifier_code() {
    use sha2::{Digest, Sha256};
    // The translation manifest is checked by portfolio. Pin the caller too.
    let hashes = include_str!("../../../spec/Merrillfront/Core/Extracted/Books.sha256.toml");
    let source = include_bytes!("../../../spec/rust/src/broker_cash.rs");
    assert!(hashes.contains(&format!(
        "\"src/broker_cash.rs\" = \"{:x}\"",
        Sha256::digest(source)
    )));
    let ledger = include_str!("verify/ledger.rs");
    let rule = include_str!("rule.rs");
    let rows = include_str!("cash_rows.rs");
    assert!(rows.contains("cash::assemble_sales(&by_position)"));
    // The books post the rows the rule counted: the sales', and the proved answer's bills.
    assert!(rule.contains("let sale_book = sale_rows("));
    assert!(rule.contains("let bills = &purchases.bills;"));
    assert!(rule.contains("booked.push(bought);"));
    assert!(ledger.contains("&rows.sales.rows,"));
    assert!(ledger.contains("..bought.row"));
    assert!(ledger.contains("cash::execute(&mut books, owner, &plan.calls)"));
    assert!(!ledger.contains("books.sell("));
}

/// A small deterministic generator (SplitMix64).
struct Rng(u64);

impl Rng {
    /// A value in `low..=high`.
    fn between(&mut self, low: u64, high: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        low + (z ^ (z >> 31)) % (high - low + 1)
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.between(0, from.len() as u64 - 1) as usize]
    }

    fn cents(&mut self, most: u64) -> Decimal {
        Decimal::new(self.between(0, most * 100) as i64, 2)
    }
}

/// An invented account: lots at gains, at losses and at cost, acquired long ago or near the
/// order, in whole shares or not, with Canadian pools, relations, fees and cash of any size.
fn invented(rng: &mut Rng) -> Value {
    let symbols = ["AAA", "EAST", "WORLD", "BONDS"];
    let prices = symbols.map(|_| Decimal::new(rng.between(10_000, 2_000_000) as i64, 4));
    let (mut lots, mut basis) = (vec![], vec![]);
    for _ in 0..rng.between(2, 7) {
        let at = rng.between(0, 3) as usize;
        let shares = ["1", "0.637", "1", "1.000000001"];
        let quantity = Decimal::from(rng.between(1, 50)) * d(rng.pick(&shares));
        let worth = quantity * prices[at];
        let factor = d(rng.pick(&["0.7", "0.999", "1", "1.001", "1.3"]));
        let cost = (worth * factor).round_dp(2).to_string();
        let mut row = lot(
            symbols[at],
            &quantity.to_string(),
            &prices[at].to_string(),
            &cost,
        );
        if rng.between(0, 1) == 0 {
            row["acquired"] = json!(format!("2026-06-{:02}", rng.between(1, 30)));
        }
        lots.push(row);
        let mut cad = || {
            let factor = d(rng.pick(&["0.8", "0.999", "1.001", "1.3"]));
            (worth / d("0.8") * factor).round_dp(2).to_string()
        };
        let costs = [cad(), cad(), cad()];
        basis.push((rng.pick(&[symbols[at], "PA", "PB"]), costs));
    }
    let mut value = above(&lots);
    let basis: Vec<(&str, [&str; 3])> = (basis.iter())
        .map(|(pool, costs)| (*pool, [&costs[0][..], &costs[1][..], &costs[2][..]]))
        .collect();
    if rng.between(0, 4) > 0 {
        value["tax"] = tax(&basis);
        value["tax"]["buy_pools"] = json!({"WORLD": rng.pick(&["PA", "WORLD"])});
    }
    let needed = if rng.between(0, 2) == 0 {
        Decimal::ZERO
    } else {
        rng.cents(6_000)
    };
    let rule = &mut value["rebalancing_rule"];
    rule["replacements"] = json!({rng.pick(&symbols): [rng.pick(&symbols)]});
    rule["min_cash_reserve"] = json!(rng.pick(&["0", "100", "1000"]));
    rule["invest_cash"] = json!(rng.between(0, 1) == 1);
    rule["fees"] = json!({"commission_per_share": "0.0035", "spread_rate": "0.0003",
                          "min_commission": rng.pick(&["0", "1.25"]), "limit_buffer": "0.0025"});
    value["cash_needed_usd"] = json!(needed.to_string());
    value["review"] = json!(rng.between(0, 2) > 0);
    value["cash_usd"] = json!(rng.cents(3_000).to_string());
    value["stock_buy"]["mark"] = json!("41.1237");
    value["bond_buy"]["mark"] = json!("31.5695");
    value
}

#[test]
fn the_books_accept_every_basket_and_close_with_the_cash_the_rule_says() {
    // The rule counts an order's cents whole, and the books lot by lot; and it judges a loss on
    // what the books may release, which they then do.
    let mut rng = Rng(53);
    let (mut raised, mut still_short, mut bought, mut sold) = (0, 0, 0, 0);
    for case in 0..4_000 {
        let value = invented(&mut rng);
        let reply = wire("propose", &value).unwrap_or_else(|e| panic!("case {case}: {e}: {value}"));
        let booking = &reply["receipt"]["booking"];
        for refusal in reply["receipt"]["violations"].as_array().unwrap() {
            // The household's holdings are not the invented lots'.
            assert_eq!(
                refusal["kind"], "company_band",
                "case {case}: {refusal}: {value}"
            );
        }
        let cash = n(&value["cash_usd"]);
        let keep = n(&value["rebalancing_rule"]["min_cash_reserve"]) + n(&value["cash_needed_usd"]);
        let measures = &reply["basket"]["measures"];
        let closing = n(&booking["closing_usd_at_limits"]);
        let short = n(&measures["cash_short_usd"]);
        assert_eq!(
            short,
            (keep - closing).max(Decimal::ZERO),
            "case {case}: {value}"
        );
        let rises = if cash < keep {
            closing - cash
        } else {
            Decimal::ZERO
        };
        assert_eq!(
            n(&measures["cash_raised_usd"]),
            rises,
            "case {case}: {value}"
        );
        assert_eq!(
            n(&booking["commissions_usd"]) + n(&booking["spread_allowance_usd"]),
            n(&measures["estimated_fees_usd"]),
            "case {case}: {value}"
        );
        raised += usize::from(rises > Decimal::ZERO && short.is_zero());
        still_short += usize::from(!short.is_zero());
        bought += usize::from(reply["basket"]["buys"] != json!([]));
        sold += usize::from(reply["basket"]["sells"] != json!([]));
    }
    let seen = [raised, still_short, bought, sold];
    assert!(seen.iter().all(|seen| *seen > 400), "{seen:?}");
}

#[test]
fn a_household_of_two_hundred_million_is_not_too_large() {
    // The specification only reports that a figure was too large.
    let held = [
        ("WORLD", "80000000"),
        ("EAST", "100000000"),
        ("BONDS", "20000000"),
    ];
    let lots = [
        lot("EAST", "600000", "100", "58000000"),
        lot("EAST", "400000", "100", "40000000"),
    ];
    let limit = ("/composition/max_company_drift_weight", json!("0.01"));
    let reply = run(&with(request(&held, &lots), &[limit]));
    assert_eq!(
        sold(&reply),
        json!([[1, "400000", "band"], [0, "600000", "excess"]])
    );
}

#[test]
fn a_section_is_answered_with_its_digest_and_a_basket_carries_it() {
    let base = request(&[("WORLD", "8000"), ("BONDS", "2000")], &[]);
    let digest = |value: &Value| {
        let reply = wire("rebalancing_rule", &value["rebalancing_rule"]).unwrap();
        assert_eq!(reply["rebalancing_rule"]["stock_fund"], "WORLD");
        reply["rebalancing_rule_sha256"].clone()
    };
    assert_eq!(digest(&base).as_str().unwrap().len(), 64);
    assert_eq!(
        run(&base)["basket"]["rebalancing_rule_sha256"],
        digest(&base)
    );
    // The same numbers written differently hash alike; another number does not.
    let at = |path, figure| with(base.clone(), &[(path, json!(figure))]);
    assert_eq!(
        digest(&at("/rebalancing_rule/target", "0.800")),
        digest(&base)
    );
    assert_ne!(
        digest(&at("/rebalancing_rule/trading_cost", "0.002")),
        digest(&base)
    );
}

#[test]
fn what_is_not_in_order_is_refused_with_its_reason() {
    let good = sheltered(&["TFSA", "RRSP"]);
    run(&good);
    let refused = |value: Value| wire("propose", &value).err().unwrap_or_default();
    // Each row is a path, what is put there and how its refusal begins.
    let rows = r#"
/schema_version | 2 | unsupported schema
/review | null | invalid type: null
/cash_usd | "-1" | the cash is negative
/cash_usd | "1000000000000000000000" | USD/CAD value exceeds the cent book
/cash_needed_usd | "-0.01" | the cash needed is negative
/stock_buy/mark | "0" | a purchase needs a positive mark
/lots/0/quantity | "0" | a lot is unnamed, empty, unpriced
/lots/0/quantity | "2.0000000001" | invalid source lot 0
/lots/0/acquired | "2026-07-01" | invalid source lot 0
/lots/0/exposure | {"US": "0.9"} | invalid source lot 0
/lots/0/price_usd | "1000000000000000000000000000" | the worth or the cost of lot 0
/composition/max_company_drift_weight | "0" | the company limit is out of range
/rebalancing_rule/target | "0.61" | the mandate's target stock share differs
/rebalancing_rule/stock_fund | "EAST" | the mandate's benchmark fund differs
/rebalancing_rule/bond_fund | "WORLD" | the stock and bond purchases are the same
/rebalancing_rule/band/upper_destination | "0.9" | the band's triggers and
/rebalancing_rule/band/lower_trigger | "0.5500001" | a band bound is not a whole number of millionths
/rebalancing_rule/min_excess_share | "0" | a rule setting is out of range
/rebalancing_rule/fees/spread_rate | "1.1" | a rule setting is out of range
/rebalancing_rule/review_months | [12, 6] | review_months must be months 1 to 12
/rebalancing_rule/sheltered/buy_stock_order | ["LIRA"] | a sheltered order names an account the request does not state
/rebalancing_rule/sheltered/sell_stock_order | ["TFSA", "TFSA"] | a sheltered order names an account twice
/rebalancing_rule/sheltered/sell_stock_order | [""] | a sheltered order names an account twice or an unnamed one
/rebalancing_rule/cash_order | ["RRSP"] | the cash order must name "taxable" and each account once
/rebalancing_rule/cash_order | ["taxable", "taxable"] | the cash order must name "taxable" and each account once
/rebalancing_rule/cash_order | ["taxable", "LIRA"] | the cash order names an
/composition/projection/holdings | [] | a sheltered holding is not among the household's holdings
/sheltered/0/stock/value_usd | "2000.01" | a sheltered holding is not among the household's holdings
/sheltered/1/bond/symbol | "GILTS" | a sheltered holding is not among the household's holdings
/sheltered/1/stock/symbol | "BONDS" | a sheltered holding is not among the household's holdings
/sheltered/0/cash_usd | "500.01" | a sheltered holding is not among the household's holdings
/sheltered/1/bond/value_usd | "-1" | a sheltered account's funds are unnamed or the same, or a figure is negative
/sheltered/1/name | "RRSP" | a sheltered account is unnamed or named "taxable"
/sheltered/1/name | "taxable" | a sheltered account is unnamed or named "taxable"
/sheltered/1/account | 3 | a sheltered account is unnamed or named "taxable"
/sheltered/0/last_bought/stock | "2026-07-01" | a sheltered purchase is dated
/sheltered/1/withholding_rate | "1" | a sheltered account's withholding rate is not from 0 to 0.99
/sheltered/1/withholding_rate | "0.3000000000001" | a sheltered account's withholding rate is not from 0 to 0.99"#;
    for row in rows.trim().lines() {
        let [path, wrong, reason] = row.splitn(3, " | ").collect::<Vec<_>>()[..] else {
            panic!("{row}")
        };
        let wrong = serde_json::from_str(wrong).unwrap();
        let error = refused(with(good.clone(), &[(path, wrong)]));
        assert!(error.starts_with(reason), "{row}: {error}");
    }
    // What is not stated is not assumed, and what is not known is not ignored.
    for (at, field) in [
        ("", "cash_needed_usd"),
        ("", "review"),
        ("", "sheltered"),
        ("/rebalancing_rule", "cash_order"),
        ("/rebalancing_rule", "trading_cost"),
        ("/sheltered/0", "withholding_rate"),
        ("/sheltered/0/last_bought", "bond"),
    ] {
        let mut value = good.clone();
        let object = value.pointer_mut(at).unwrap().as_object_mut().unwrap();
        object.remove(field).unwrap();
        let error = refused(value);
        assert!(
            error.contains(&format!("missing field `{field}`")),
            "{error}"
        );
        let mut value = good.clone();
        value.pointer_mut(at).unwrap()["unknown"] = json!(1);
        let error = refused(value);
        assert!(error.contains("unknown field `unknown`"), "{error}");
    }
    // Spare cash is invested toward a target in whole millionths; else no such target is needed.
    let odd = json!({"equity": "0.6000001", "bond": "0.3999999", "reit": "0", "cash": "0"});
    let odd = [
        ("/rebalancing_rule/target", json!("0.6000001")),
        ("/composition/projection/allocation", odd),
        ("/sheltered", json!([])),
        ("/rebalancing_rule/sheltered/sell_stock_order", json!([])),
    ];
    let odd = with(good, &odd);
    run(&odd);
    let error = refused(with(odd, &[(INVEST, json!(true))]));
    assert!(error.starts_with("invest_cash needs a target"), "{error}");
    // A fund's exposure is read when it is bought.
    let bare = [("/bond_buy/exposure", json!({}))];
    assert_eq!(refused(with(at_a_loss(), &bare)), "invalid fund exposure");
    // The lots of a security have one price, however it is written.
    let bonds = |price: &str| {
        needing(
            "1900",
            &["25", price].map(|p| lot("BONDS", "60", p, "1400")),
        )
    };
    run(&bonds("25.00"));
    let prices = "the lots of BONDS have two prices, 25 and 25.01: state one price a security";
    assert_eq!(refused(bonds("25.01")), prices);
    // A household with nothing, and one whose sales cannot pay their fees.
    assert_eq!(refused(request(&[], &[])), "the household holds nothing");
    let dear = above(&[lot("EAST", "50", "100", "4000")]);
    let dear = with(dear, &[(&format!("{FEES}/min_commission"), json!("6000"))]);
    assert!(refused(dear).starts_with("the sales' fees and the cash to keep exceed"));
}

#[test]
fn securities_are_classed_by_their_symbols() {
    let classify = |request| wire("classify_securities", &request);
    let classes = json!({"SHY": "Bond", "VT": "Equity", "GLD": "Equity"});
    let named = json!({"symbols": ["VT", "SHY", "GLD"]});
    assert_eq!(classify(named), Ok(classes));
    assert!(classify(json!({"symbols": []})).is_err());
    assert!(classify(json!({"symbols": ["VT"], "x": 1})).is_err());
}
