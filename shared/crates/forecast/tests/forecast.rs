//! The forecast program on invented households.

use forecast::input::{Map, Request};
use forecast::{reads, run, throw};
use serde_json::{Value, json};

fn example() -> Value {
    serde_json::from_str(include_str!("example.json")).unwrap()
}

fn answer(request: &Value) -> Value {
    serde_json::to_value(run(request.to_string().as_bytes(), 8).unwrap()).unwrap()
}

fn refusal(request: &Value) -> String {
    run(request.to_string().as_bytes(), 1)
        .err()
        .expect("a refusal")
}

/// The example with some places replaced, as its only case.
fn with(changes: &[(&str, Value)]) -> Value {
    let mut request = example();
    request["cases"] = json!({ "only": {} });
    for (at, value) in changes {
        *request.pointer_mut(at).expect(at) = value.clone();
    }
    request
}

/// The first life of the only case.
fn only(request: &Value) -> Value {
    answer(request)["cases"]["only"]["lives"][0].clone()
}

/// So many of `of` with a chance of `p` each, within five standard deviations.
fn about(so_many: usize, of: f64, p: f64) -> bool {
    (so_many as f64 - of * p).abs() < 5. * (of * p * (1. - p)).sqrt()
}

// The statements of `Program/Forecast.lean`, on the program's own throws.

#[test]
fn every_month_of_history_comes_equally_often_at_every_point_in_a_life() {
    let (months, block, of) = (84, 60, 42_000);
    for month in [24_324, 24_340, 24_383, 24_384, 25_115] {
        let mut seen = vec![0; months];
        (0..of).for_each(|life| seen[reads(life, months, block, month)] += 1);
        assert!(
            seen.iter()
                .all(|n| about(*n, of as f64, 1. / months as f64)),
            "{month}: {seen:?}"
        );
    }
}

#[test]
fn a_block_is_history_in_its_order_and_ends_in_any_month_by_the_same_chance() {
    let (months, block, of) = (84, 60, 42_000);
    let follows = |life, month| {
        reads(life, months, block, month) == (reads(life, months, block, month - 1) + 1) % months
    };
    // A new block may start where the last would have read on.
    let on = 1. - (1. / 60.) * (83. / 84.);
    for length in [1, 12, 60, 120] {
        let whole = |life: &u64| (24_325..24_325 + length).all(|m| follows(*life, m));
        let seen = (0..of).filter(whole).count();
        let chance = f64::powi(on, length as i32);
        assert!(about(seen, of as f64, chance), "{length}: {seen}");
    }
}

#[test]
fn a_chance_comes_true_as_often_as_it_says() {
    let below =
        (0..100_000).filter(|life| throw(*life, "ann false", 24_325, 1_000_000_000) < 3_000_000);
    assert!(about(below.count(), 100_000., 0.003));
    let request = with(&[
        ("/lives/count", json!(20_000)),
        ("/months", json!(1)),
        ("/wealth_at", json!([])),
        (
            "/world/switches/3/on/from",
            json!({ "2027-01": 250_000_000 }),
        ),
    ]);
    let answer = answer(&request);
    let disabled = |l: &&Value| l["switched"].to_string().contains("disabled");
    assert!(about(
        answer["cases"]["only"]["lives"]
            .as_array()
            .unwrap()
            .iter()
            .filter(disabled)
            .count(),
        20_000.,
        0.25
    ));
}

#[test]
fn a_life_has_the_same_luck_whatever_the_policy_and_whoever_asks() {
    let request = example();
    let all = answer(&request);
    let deaths = |case: &str| -> Vec<Vec<Value>> {
        let dead = |l: &Value| {
            let all = l["switched"].as_array().unwrap().iter();
            all.filter(|s| ["ann", "bob"].contains(&s[1].as_str().unwrap()))
                .cloned()
                .collect()
        };
        all["cases"][case]["lives"]
            .as_array()
            .unwrap()
            .iter()
            .map(dead)
            .collect()
    };
    assert_ne!(
        all["cases"]["as believed"]["lives"],
        all["cases"]["works until $2.5M"]["lives"]
    );
    assert_eq!(deaths("as believed"), deaths("works until $2.5M"));
    // A life is the same life in another range, and on another number of threads.
    let some = answer(&{
        let mut r = request.clone();
        r["lives"] = json!({ "first": 9, "count": 5 });
        r
    });
    let case = "ten-year blocks";
    assert_eq!(
        some["cases"][case]["lives"],
        json!(all["cases"][case]["lives"].as_array().unwrap()[9..14])
    );
    let one = serde_json::to_value(run(request.to_string().as_bytes(), 1).unwrap()).unwrap();
    assert_eq!(one, all);
}

// What the answer says, where nothing is left to luck.

/// Nobody dies, no price moves, nothing comes in, and all there is is
/// `dollars` in the bank. Everything costs a cent, and trading nothing. The
/// policy keeps nothing besides stocks.
fn still(dollars: u64) -> Value {
    let mut request = with(&[
        ("/lives/count", json!(1)),
        ("/months", json!(24)),
        ("/world/switches", json!([])),
        ("/world/money", json!([])),
        ("/policy/spending", json!([])),
        ("/policy/decides", json!([])),
        (
            "/policy/rule/keeps",
            json!({ "cash": [], "bonds": amount("usd", 0) }),
        ),
        ("/wealth_at", json!(["2027-01", "2027-07", "2029-01"])),
        (
            "/household/history/0/events",
            json!([{ "what": "other", "changes": [["bank", "usd", dollars * 100]] }]),
        ),
    ]);
    for column in request["world"]["history"]
        .as_object_mut()
        .unwrap()
        .values_mut()
    {
        *column = json!([0]);
    }
    for asset in request["world"]["assets"]
        .as_object_mut()
        .unwrap()
        .values_mut()
    {
        asset["pays"] = Value::Null;
    }
    for price in request["household"]["history"][1]["prices"]
        .as_object_mut()
        .unwrap()
        .values_mut()
    {
        *price = json!(1_000_000_000);
    }
    request
}

/// So many dollars of either country.
fn amount(money: &str, dollars: u64) -> Value {
    json!({ "money": money, "monthly": { "from": { "2027-01": dollars * 100 } } })
}

fn line(what: &str, dollars: u64, when: Value) -> Value {
    json!({ "what": what, "amount": amount("usd", dollars), "when": when })
}

fn switch(state: &str, to: bool, which: &str, dollars: u64) -> Value {
    json!({ "state": state, "to": to, "when": {}, "on": { which: amount("usd", dollars) } })
}

#[test]
fn the_first_line_is_paid_first_and_the_months_short_are_named() {
    let mut request = still(10_000);
    request["policy"]["spending"] = json!([
        line("living", 3_000, json!({})),
        line("travel", 1_000, json!({}))
    ]);
    request["months"] = json!(4);
    request["wealth_at"] = json!(["2027-01", "2027-03", "2027-05"]);
    let life = only(&request);
    let line = |asked: u64, got: u64, short: &[&str]| json!({ "asked": asked, "got": got, "short": short });
    assert_eq!(
        life["spending"]["living"],
        line(1_200_000, 800_000, &["2027-03", "2027-04"])
    );
    assert_eq!(
        life["spending"]["travel"],
        line(400_000, 200_000, &["2027-03", "2027-04"])
    );
    assert_eq!(life["wealth"], json!([1_000_000, 200_000, 0]));
    assert_eq!(
        (&life["end"], &life["switched"]),
        (&Value::Null, &json!([]))
    );
}

#[test]
fn a_household_changes_course_by_its_own_wealth_that_very_month() {
    let mut request = still(10_000);
    request["policy"]["spending"] = json!([line("living", 1_000, json!({ "tight": false }))]);
    request["policy"]["decides"] = json!([switch("tight", true, "below", 7_000)]);
    let life = only(&request);
    assert_eq!(life["switched"], json!([["2027-05", "tight", true]]));
    assert_eq!(life["wealth"], json!([1_000_000, 600_000, 600_000]));
}

#[test]
fn the_policy_ends_a_month_with_what_it_keeps_and_the_rest_in_stocks() {
    let mut request = still(10_000);
    // A Canadian dollar is US$0.50. In a month stocks gain a quarter, and
    // what living costs in Canada doubles.
    request["household"]["history"][1]["prices"]["cad"] = json!(500_000_000);
    request["household"]["history"][1]["prices"]["canadian_prices"] = json!(500_000_000);
    request["world"]["history"]["stocks"] = json!([250_000_000]);
    request["world"]["history"]["canadian_prices"] = json!([1_000_000_000]);
    request["policy"]["spending"] = json!([line("living", 1_000, json!({}))]);
    request["policy"]["rule"]["keeps"] = json!({
        "cash": [amount("cad", 2_000), amount("usd", 500)], "bonds": amount("cad", 3_000)
    });
    request["months"] = json!(2);
    request["wealth_at"] = json!(["2027-02", "2027-03"]);
    let case = &answer(&request)["cases"]["only"];
    // Of US$10,000, C$2,000 and US$500 are left after the US$1,000 of living,
    // US$1,500 is in bonds, and US$6,000 in stocks.
    let trades = [
        bank(json!("other"), &[("usd", -100_000), ("cad", 200_000)]),
        bank(json!("buy"), &[("usd", -600_000), ("stock fund", 600_000)]),
        bank(json!("buy"), &[("usd", -150_000), ("bond fund", 150_000)]),
    ];
    assert_eq!(case["today"]["trades"], json!(trades));
    // The next month it keeps C$4,000 and sells US$2,000 of its US$7,500 of
    // stocks for that and for living.
    let wealth = [900_000 + 150_000, 1_050_000 - 100_000 + 137_500];
    assert_eq!(case["lives"][0]["wealth"], json!(wealth));
}

#[test]
fn without_blocks_every_life_reads_the_months_as_they_stand() {
    let mut request = still(10_000);
    for column in request["world"]["history"]
        .as_object_mut()
        .unwrap()
        .values_mut()
    {
        *column = json!([0, 0, 0]);
    }
    request["world"]["history"]["stocks"] = json!([100_000_000, -500_000_000, 1_000_000_000]);
    request["world"]["block_months"] = Value::Null;
    request["lives"]["count"] = json!(9);
    request["months"] = json!(3);
    request["wealth_at"] = json!(["2027-02", "2027-03", "2027-04"]);
    let lives = answer(&request)["cases"]["only"]["lives"].clone();
    for life in lives.as_array().unwrap() {
        assert_eq!(life["wealth"], json!([1_100_000, 550_000, 1_100_000]));
    }
    request["months"] = json!(4);
    assert!(refusal(&request).contains("4 months to live, and 3 to read"));
}

#[test]
fn a_roth_ira_gives_untaxed_once_its_owner_is_59_and_a_half() {
    let mut request = still(1_000);
    request["household"]["accounts"]["401k"]["kind"] = json!("roth");
    request["household"]["people"]["bob"]["born"] = json!("1967-10-02");
    request["household"]["history"][0]["events"][0]["changes"] =
        json!([["bank", "usd", 100_000], ["401k", "usd", 1_000_000]]);
    request["policy"]["spending"] = json!([line("living", 1_000, json!({}))]);
    request["months"] = json!(12);
    request["wealth_at"] = json!([]);
    let life = only(&request);
    let short = ["2027-02", "2027-03", "2027-04"];
    let living = json!({ "asked": 1_200_000, "got": 900_000, "short": short });
    assert_eq!(life["spending"]["living"], living);
    assert_eq!(life["taxes"], json!([0, 0]));
    let wages = example()["world"]["money"][0].clone();
    request["world"]["money"] = json!([wages]);
    request["world"]["money"][0]["amounts"] = json!({ "401k": wages["amounts"]["bank"] });
    assert!(refusal(&request).contains("no RRSP"));
}

#[test]
fn a_schedule_can_count_from_a_change() {
    let mut request = still(10_000);
    // Something begins in June. It costs $500 for two months, and then $100.
    request["world"]["switches"] = json!([{
        "state": "giving", "to": true, "when": {}, "on": { "from": { "2027-01": 0, "2027-06": 1_000_000_000 } }
    }]);
    let mut gift = line("gift", 0, json!({ "giving": true }));
    gift["amount"]["monthly"] = json!({ "since": ["giving", { "0": 50_000, "2": 10_000 }] });
    request["policy"]["spending"] = json!([gift]);
    let life = only(&request);
    // Two months at $500, and August 2027 to December 2028 at $100.
    assert_eq!(
        life["spending"]["gift"]["got"],
        json!(2 * 50_000 + 17 * 10_000)
    );
    assert_eq!(life["switched"], json!([["2027-06", "giving", true]]));
}

#[test]
fn a_pension_grows_with_the_months_worked() {
    let mut request = still(10_000);
    request["world"]["money"] = json!([{
        "what": { "received": ["cpp", "ann"] }, "per_month_of": "ann works",
        "amounts": { "bank": { "money": "usd", "monthly": { "from": { "2027-01": 0, "2027-06": 700 } } } },
        "when": { "ann": true }
    }]);
    // The world ends the work in April, after February and March.
    request["world"]["switches"] = json!([{
        "state": "ann works", "to": false, "when": {}, "on": { "from": { "2027-01": 0, "2027-04": 1_000_000_000 } }
    }]);
    // June and July, for two months of work.
    let life = only(&request);
    assert_eq!(life["wealth"][1], json!(1_000_000 + 2 * 2 * 700));
}

#[test]
fn at_the_last_death_all_is_sold_and_paid_out() {
    let mut request = still(10_000);
    let certain = |who: &str, from: &str| json!({ "state": who, "to": false, "when": {}, "on": { "from": { "2027-01": 0, from: 1_000_000_000 } } });
    request["world"]["switches"] = json!([certain("ann", "2027-04"), certain("bob", "2027-09")]);
    let life = only(&request);
    assert_eq!(
        life["switched"],
        json!([["2027-04", "ann", false], ["2027-09", "bob", false]])
    );
    let end = json!({ "month": "2027-09", "accounts": { "401k": 0, "bank": 1_000_000, "plan": 0 }, "after_tax": 1_000_000 });
    assert_eq!(life["end"], end);
    assert_eq!(life["wealth"], json!([1_000_000, 1_000_000, null]));
    assert_eq!(life["taxes"], json!([0, 0]));
}

#[test]
fn prices_move_by_history_and_everything_is_told_in_todays_money() {
    let mut request = still(1_000);
    let bought = |what: &str| json!({ "what": { "had": { "us": 1, "canada": 1 } }, "changes": [["401k", what, 100_000_000]] });
    let events = request["household"]["history"][0]["events"]
        .as_array_mut()
        .unwrap();
    events.extend([bought("stock fund"), bought("bond fund")]);
    // Months are all alike. The bond fund is in Canadian dollars.
    request["world"]["history"] = json!({
        "stocks": [10_000_000], "bonds": [20_000_000], "cad": [-30_000_000],
        "us_prices": [5_000_000], "canadian_prices": [0], "paid": [4_000_000]
    });
    request["world"]["assets"]["bond fund"]["money"] = json!("cad");
    request["world"]["assets"]["stock fund"]["pays"] =
        json!({ "item": { "interest": { "us_payer": true } }, "column": "paid" });
    request["policy"]["spending"] = json!([line("living", 1_000, json!({}))]);
    request["months"] = json!(1);
    request["wealth_at"] = json!(["2027-01", "2027-02"]);
    let life = only(&request);
    let next = (100e6 * 1.01 + 100e6 * 1.02 * 0.97) / 1.005;
    assert_eq!(life["wealth"][0], json!(200_100_000));
    assert!(
        (life["wealth"][1].as_f64().unwrap() - next).abs() < 2.,
        "{next} {life}"
    );
    assert_eq!(life["spending"]["living"]["got"], json!(100_000));
}

// What the policy does today.

fn bank(what: Value, changes: &[(&str, i64)]) -> Value {
    let change = |(asset, n): &(&str, i64)| json!(["bank", asset, n]);
    json!({ "what": what, "changes": changes.iter().map(change).collect::<Vec<_>>() })
}

/// Ann earned a million dollars and spent it. She has $1,000, and 200 shares at
/// $50: 100 that cost $40 each and then 100 that cost $48.
fn two_lots() -> Value {
    let mut request = still(1_000);
    let had = |cost: u64| json!({ "had": { "us": cost, "canada": cost } });
    let wages = json!({ "received": ["wages", "ann"] });
    request["household"]["history"][0]["events"] = json!([
        bank(had(400_000), &[("stock fund", 100)]),
        bank(had(480_000), &[("stock fund", 100)]),
    ]);
    request["household"]["history"][1]["prices"]["stock fund"] = json!(5_000_000_000_000_u64);
    request["household"]["history"][1]["events"] = json!([
        bank(wages, &[("usd", 100_000_000)]),
        bank(json!("other"), &[("usd", -99_900_000)]),
    ]);
    request["policy"]["spending"] = json!([line("living", 7_000, json!({}))]);
    request
}

#[test]
fn today_sells_the_shares_nearest_their_cost_and_says_what_that_adds_to_tax() {
    let mut request = two_lots();
    request["lives"]["count"] = json!(0);
    let case = &answer(&request)["cases"]["only"];
    assert_eq!(case["lives"], json!([]));
    // $6,000 is 120 shares: the 100 that cost $48, and 20 of the others.
    let trades = [
        bank(
            json!({ "sell": 1 }),
            &[("stock fund", -100), ("usd", 500_000)],
        ),
        bank(
            json!({ "sell": 0 }),
            &[("stock fund", -20), ("usd", 100_000)],
        ),
    ];
    assert_eq!(case["today"]["trades"], json!(trades));
    let living = json!({ "what": { "spending": "living" }, "money": "usd", "asked": 700_000, "got": 700_000, "short": 0 });
    assert_eq!(case["today"]["bills"], json!([living]));
    let tax = |when: &str, c: usize| case["today"]["tax"][when][c].as_i64().unwrap();
    let more = |c: usize| tax("after", c) - tax("before", c);
    // The US gain is 100 * $2 + 20 * $10. Canada's tax is credited against all
    // but the 3.8% of § 1411. In Canada every share cost $44, and half of
    // 120 * $6 is taxed at 53.5%.
    let by_hand = [40_000 * 38 / 1000, 36_000 * 535 / 1000];
    assert!(more(0).abs_diff(by_hand[0]) <= 1 && more(1).abs_diff(by_hand[1]) <= 1);
}

/// The stock fund pays Ann dividends each month: 0.3% of its price, on average.
fn paying(request: &mut Value) -> Value {
    let history = request["world"]["history"].as_object_mut().unwrap();
    history.values_mut().for_each(|c| *c = json!([0, 0]));
    history["stocks"] = json!([50_000_000, -10_000_000]);
    history["stocks paid"] = json!([2_000_000, 4_000_000]);
    let dividends = json!({ "dividends": { "us_payer": true, "qualified": true } });
    request["world"]["assets"]["stock fund"]["pays"] =
        json!({ "item": dividends, "column": "stocks paid" });
    json!({ "received": [dividends, "ann"] })
}

/// A sale costs nothing in a year with no pay. With the pay and the payouts that
/// the world expects by December, it costs what it does once they have come.
#[test]
fn todays_tax_is_of_the_year_as_it_is_expected_to_go_on() {
    let mut request = two_lots();
    request["lives"]["count"] = json!(0);
    request["wealth_at"] = json!([]);
    request["household"]["history"][1]["events"] =
        json!([bank(json!("other"), &[("usd", 100_000)])]);
    let tax = |request: &Value| answer(request)["cases"]["only"]["today"]["tax"].clone();
    assert_eq!(tax(&request), json!({ "before": [0, 0], "after": [0, 0] }));

    // $100,000 comes each month. What may happen by chance is not expected.
    let wages = json!({ "received": ["wages", "ann"] });
    let monthly =
        json!({ "bank": { "money": "usd", "monthly": { "from": { "2027-01": 10_000_000 } } } });
    request["world"]["money"] = json!([
        { "what": wages, "amounts": monthly, "when": { "ann": true }, "per_month_of": null }
    ]);
    request["world"]["switches"] = json!([
        { "state": "ann", "to": false, "when": {}, "on": { "from": { "2027-01": 1_000_000_000 } } }
    ]);
    let year = tax(&request);
    // As in the test above, whose year has a million dollars of pay, but for
    // rounding.
    let costs_the_same = |tax: &Value| {
        let of = |when: &str, c: usize| tax[when][c].as_i64().unwrap();
        let more = |c: usize| of("after", c) - of("before", c);
        let by_hand = [40_000 * 38 / 1000, 36_000 * 535 / 1000];
        more(0).abs_diff(by_hand[0]) <= 2 && more(1).abs_diff(by_hand[1]) <= 2
    };
    assert!(costs_the_same(&year));

    // In December nothing more is expected, and the pay is in the history.
    let december = |request: &Value, paid: &[Value]| {
        let mut request = request.clone();
        let history = request["household"]["history"].as_array_mut().unwrap();
        for month in 2..=12 {
            let mut row = history[1].clone();
            row["month"] = json!(format!("2027-{month:02}"));
            row["events"] = json!(paid);
            history.push(row);
        }
        request
    };
    let mut paid = vec![
        bank(wages, &[("usd", 10_000_000)]),
        bank(json!("other"), &[("usd", -10_000_000)]),
    ];
    assert_eq!(tax(&december(&request, &paid)), year);

    // Each of the 200 shares, at $50, also pays. The sale costs no less for the
    // dividends that the shares sold would have paid.
    let dividends = paying(&mut request);
    paid.push(bank(dividends, &[("usd", 3_000)]));
    paid.push(bank(json!("other"), &[("usd", -3_000)]));
    let more = tax(&request);
    assert_eq!(tax(&december(&request, &paid)), more);
    assert!(costs_the_same(&more) && more["before"] != year["before"]);
}

#[test]
fn buying_what_pays_more_than_cash_adds_nothing_to_todays_tax() {
    let mut request = still(1_000_000);
    request["lives"]["count"] = json!(0);
    paying(&mut request);
    let today = &answer(&request)["cases"]["only"]["today"];
    assert_eq!(today["trades"][0]["what"], json!("buy"));
    assert_eq!(today["tax"]["after"], today["tax"]["before"]);
}

/// The policy may sell something once, before its rule decides. The tax without
/// today's trades is without that sale, and the lives begin with it made.
#[test]
fn what_a_policy_does_first_is_done_today_and_its_tax_is_told() {
    let mut request = two_lots();
    request["policy"]["spending"] = json!([]);
    let sale = bank(
        json!({ "sell": 1 }),
        &[("stock fund", -100), ("usd", 500_000)],
    );
    request["cases"] = json!({ "only": { "/policy/first": [sale] }, "without": {} });
    let cases = &answer(&request)["cases"];
    let (first, without) = (&cases["only"], &cases["without"]);
    let tax = |when: &str, c: usize| first["today"]["tax"][when][c].as_i64().unwrap();
    let more = |c: usize| tax("after", c) - tax("before", c);
    // The gain is 100 * $2 to the US and 100 * $6 to Canada, taxed as in the tests
    // above, but for rounding.
    let by_hand = [20_000 * 38 / 1000, 30_000 * 535 / 1000];
    assert!(more(0).abs_diff(by_hand[0]) <= 2 && more(1).abs_diff(by_hand[1]) <= 2);
    assert_eq!(
        without["today"]["tax"]["before"],
        first["today"]["tax"]["before"]
    );

    // Told in the history instead, it leaves the rule and the lives the same.
    let history = &mut request["household"]["history"][1]["events"];
    history.as_array_mut().unwrap().push(sale);
    request["cases"] = json!({ "only": {} });
    let told = &answer(&request)["cases"]["only"];
    assert_ne!(first["today"]["trades"], json!([]));
    assert_ne!(first["today"]["trades"], without["today"]["trades"]);
    assert_eq!(first["today"]["trades"], told["today"]["trades"]);
    assert_eq!(
        first["today"]["tax"]["after"],
        told["today"]["tax"]["after"]
    );
    assert_eq!(first["lives"], told["lives"]);
}

#[test]
fn today_says_what_is_short_and_has_no_tax_before_the_first_tax_year() {
    let mut request = still(1_000);
    request["policy"]["spending"] = json!([line("living", 3_000, json!({}))]);
    let today = &answer(&request)["cases"]["only"]["today"];
    assert_eq!(today["trades"], json!([]));
    assert_eq!(today["bills"][0]["short"], json!(200_000));
    assert_eq!(today["tax"], json!({ "before": [0, 0], "after": [0, 0] }));
    request["wealth_at"] = json!([]);
    let early = request.to_string().replace("2027-01", "2026-12");
    let early = answer(&serde_json::from_str(&early).unwrap());
    assert_eq!(early["cases"]["only"]["today"]["tax"], Value::Null);
}

/// Its trades bring the cash its bills need. And the life that is lived from
/// the month after, with what `today` says written into the history, goes on as
/// the whole one does.
#[test]
fn today_is_the_first_month_of_a_life() {
    let mut request = two_lots();
    let certain = |who: &str| json!({ "state": who, "to": false, "when": {}, "on": { "from": { "2027-01": 0, "2028-07": 1_000_000_000 } } });
    request["world"]["switches"] = json!([certain("ann"), certain("bob")]);
    request["policy"]["spending"][0]["amount"]["money"] = json!("cad");
    request["wealth_at"] = json!(["2028-06"]);
    let history = request["household"]["history"].as_array_mut().unwrap();
    let plan = json!({ "what": { "had": { "us": 1, "canada": 1 } }, "changes": [["401k", "stock fund", 20_000]] });
    history[0]["events"].as_array_mut().unwrap().push(plan);
    // In April 2028 both countries' returns for 2027 are due.
    let mut april = history[1].clone();
    april["month"] = json!("2028-04");
    april["prices"]["cad"] = json!(730_000_000);
    april["events"] = json!([]);
    history.push(april.clone());
    let whole = answer(&request)["cases"]["only"].clone();
    let (today, whole) = (&whole["today"], &whole["lives"][0]);

    let mut events = today["trades"].as_array().unwrap().clone();
    let changes = |e: &Value| e["changes"].as_array().unwrap().clone();
    let mut cash = Map::from([("usd".to_string(), 100_000), ("cad".to_string(), 0)]);
    for change in events.iter().flat_map(changes).filter(|c| c[0] == "bank") {
        let asset = change[1].as_str().unwrap().to_string();
        *cash.entry(asset).or_default() += change[2].as_i64().unwrap();
    }
    let bills = today["bills"].as_array().unwrap();
    let [tax, living] = &bills[..] else {
        panic!("{today:#}")
    };
    assert_eq!(tax["what"], json!({ "tax": ["canada", 2027] }));
    assert_eq!((&tax["short"], &living["short"]), (&json!(0), &json!(0)));
    let [tax, living] = [tax, living].map(|b| b["got"].as_i64().unwrap());
    assert_eq!((cash["usd"], cash["cad"]), (0, tax + living));

    events.push(bank(json!({ "tax": ["canada", 2027] }), &[("cad", -tax)]));
    events.push(bank(json!("other"), &[("cad", -living)]));
    april["month"] = json!("2028-05");
    let history = request["household"]["history"].as_array_mut().unwrap();
    history[2]["events"] = json!(events);
    history.push(april);
    let rest = only(&request);
    assert_eq!(
        (&rest["wealth"], &rest["end"]),
        (&whole["wealth"], &whole["end"])
    );
    assert!(rest["end"]["after_tax"].as_i64() > Some(0));
    let of = |life: &Value, at: &str| life.pointer(at).unwrap().as_i64().unwrap();
    let first = |at: &str| of(whole, at) - of(&rest, at);
    assert_eq!(first("/spending/living/got"), living);
    assert_eq!((first("/taxes/0"), first("/taxes/1")), (0, tax * 73 / 100));
}

// What it refuses.

/// Every record's fields. The keys of the others are the caller's names.
fn fields(v: &Value, at: String, all: &mut Vec<String>) {
    const NAMED: [&str; 11] = [
        "history", "assets", "from", "when", "people", "accounts", "states", "prices", "cases",
        "since/1", "amounts",
    ];
    match v {
        Value::Object(map) => {
            let named = NAMED.iter().any(|n| at.ends_with(&format!("/{n}")));
            for (key, inner) in map {
                let here = format!("{at}/{key}");
                if !named {
                    all.push(here.clone());
                }
                fields(inner, here, all);
            }
        }
        Value::Array(list) => {
            (list.iter().enumerate())
                .for_each(|(i, inner)| fields(inner, format!("{at}/{i}"), all));
        }
        _ => {}
    }
}

#[test]
fn every_field_is_asked_for_and_no_other_is_taken() {
    let request = with(&[("/cases", json!({}))]);
    let mut all = Vec::new();
    fields(&request, String::new(), &mut all);
    assert!(all.len() > 200, "{}", all.len());
    for at in all {
        let (record, field) = at.rsplit_once('/').unwrap();
        let without = |other: Option<&str>| {
            let mut request = request.clone();
            let record = request
                .pointer_mut(record)
                .unwrap()
                .as_object_mut()
                .unwrap();
            let value = record.remove(field).unwrap();
            if let Some(other) = other {
                record.insert(field.into(), value.clone());
                record.insert(other.into(), value);
            }
            serde_json::from_value::<Request>(request).is_err()
        };
        assert!(without(None), "{at} may be missing");
        assert!(without(Some("whatever")), "{at} may have company");
    }
}

#[test]
fn what_makes_no_sense_is_refused() {
    let refused = |at: &str, value: Value, why: &str| {
        let reason = refusal(&with(&[(at, value)]));
        assert!(reason.contains(why), "{at}: {reason}");
    };
    refused("/wealth_at", json!(["2093-02"]), "not lived");
    refused("/world/history/bonds", json!([0]), "months");
    refused(
        "/world/history/bonds/0",
        json!(-1_000_000_000),
        "loses everything",
    );
    refused("/world/block_months", json!(0), "blocks");
    let pays = json!({ "item": "cpp", "column": "interest" });
    refused("/world/assets/us_prices/pays", pays, "what it cannot");
    refused(
        "/world/history/interest/3",
        json!(1_000_000_000),
        "what it cannot",
    );
    refused(
        "/world/assets/usd/pays/column",
        json!("cad"),
        "what it cannot",
    );
    refused("/world/assets/usd/follows", json!("cad"), "a dollar");
    refused(
        "/world/assets/stock fund/follows",
        json!("stock"),
        "nothing here is called \"stock\"",
    );
    refused(
        "/world/switches/0/on/from",
        json!({ "2027-02": 1 }),
        "first month",
    );
    refused(
        "/world/switches/0/on/from",
        json!({ "2027-01": 1_000_000_001 }),
        "chance",
    );
    refused(
        "/world/switches/0/on/from",
        json!({ "2027-1": 1 }),
        "not a month",
    );
    refused(
        "/world/money/0/when",
        json!({ "ann works": true }),
        "\"ann\" is true",
    );
    let some = json!({ "money": "usd", "monthly": { "from": { "2027-01": 1 } } });
    refused(
        "/world/money/1/amounts",
        json!({ "bank": some, "401k": some }),
        "from two accounts",
    );
    refused("/policy/decides/0/state", json!("bob"), "who lives");
    refused("/policy/rule/accounts", json!(["bank"]), "every account");
    refused(
        "/policy/rule/keeps/cash",
        json!([amount("cad", 1), amount("cad", 2)]),
        "the same money",
    );
    refused(
        "/household/accounts/bank/owners",
        json!(["ann", "bob"]),
        "not supported",
    );
    refused(
        "/household/states",
        json!({ "ann": true }),
        "a person's name",
    );
    refused("/household/people/ann/spouse", Value::Null, "not married");
    refused("/household/history/1/prices", Value::Null, "without prices");
    refused("/household/first_tax_year", json!(2025), "not known");
    refused("/household/first_tax_year", json!(2028), "not known");
    refused(
        "/household/history/0/events/0/what",
        json!("buy"),
        "without prices",
    );
    refused(
        "/household/history/0/events/1/what",
        json!("other"),
        "neither bought nor sold",
    );
}

#[test]
fn a_case_changes_what_is_there_in_the_world_or_the_policy() {
    let refused = |at: &str, value: Value, why: &str| {
        let mut request = example();
        request["cases"] = json!({ "only": { at: value } });
        let reason = refusal(&request);
        assert!(reason.contains(why), "{at}: {reason}");
    };
    refused(
        "/household/first_tax_year",
        json!(2026),
        "not in the world or the policy",
    );
    refused("/lives/count", json!(1), "not in the world or the policy");
    refused("/world/blocks", json!(1), "nothing is at");
    refused("/world/block_months", json!("long"), "invalid type");
    let mut request = example();
    request["cases"] = json!({});
    assert!(refusal(&request).contains("no case"));
}
