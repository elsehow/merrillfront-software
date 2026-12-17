use serde_json::{Value, json};

use super::*;

fn request() -> Value {
    json!({
        "etf": [], "stock": [], "trims": [], "consolidations": [], "buys": [], "opens": [],
        "cash": "0", "min_reserve": "0", "fees": null,
        "schedule": {"minimum": "0.35", "per_share": "0.0035", "spread_rate": "0.0001"}
    })
}

fn propose(request: Value) -> Value {
    crate::run(
        &serde_json::to_vec(&json!({
            "operation": "propose_continuous", "request": request
        }))
        .unwrap(),
    )
    .unwrap()
}

fn lot(idx: i64, symbol: &str, value: &str, pnl: &str, qty: &str) -> Value {
    json!({"lot_idx": idx, "symbol": symbol, "market_value": value, "pnl": pnl, "quantity": qty})
}

fn choice(lot: Value, selected: &str) -> Value {
    json!({"lot": lot, "selected": selected})
}

fn assert_money(value: &Value, expected: &str) {
    assert_eq!(
        value.as_str().unwrap().parse::<Decimal>().unwrap(),
        expected.parse::<Decimal>().unwrap(),
    );
}

#[test]
fn selects_full_lots_and_gaining_consolidations_in_menu_order() {
    let mut r = request();
    let first = lot(5, "ZZZ", "1000", "-100", "100");
    let other = lot(42, "AAA", "12345", "-678", "23.5");
    let harvest = lot(10, "STOCK", "500", "-50", "20");
    r["etf"] = json!([
        choice(first.clone(), "0.50001"),
        choice(lot(7, "IGNORED", "10000", "-500", "100"), "0.5"),
        choice(other.clone(), "1")
    ]);
    r["stock"] = json!([choice(harvest.clone(), "1")]);
    r["consolidations"] = json!([
        {"symbol":"STOCK", "selected":"0.51",
         "gains":[lot(11, "STOCK", "200", "25", "2")], "unitemized":["0", 0]},
        {"symbol":"IGNORED", "selected":"0.3", "gains":[], "unitemized":["5000", 5]},
    ]);
    r["opens"] = json!(["1", "0.5", "0.3", "0.50001"]);
    let proposal = propose(r);
    assert_eq!(proposal["etf_sells"], json!([first, other]));
    assert_eq!(proposal["stock_harvests"], json!([harvest]));
    assert_eq!(proposal["consolidations"], json!(["STOCK"]));
    assert_eq!(proposal["opened"], 2);
    assert_money(&proposal["gains"], "25");
    assert_money(&proposal["losses"], "828");
    assert_money(&proposal["unrounded_fees"], "2.8045");
    assert_money(&proposal["fees"], "2.80");
}

#[test]
fn funds_from_share_rounded_trims_and_estimates_fees_from_solver_fractions() {
    let mut r = request();
    r["trims"] = json!([
        choice(lot(1, "WHOLE", "10000", "1000", "100"), "0.0399999999"),
        choice(lot(2, "FRACTION", "1050", "-105", "10.5"), "0.32123456"),
        choice(lot(3, "ALL", "500", "75", "10.12345678"), "0.9999999"),
        choice(lot(4, "SMALL", "1000", "-100", "10"), "0.005"),
        choice(lot(5, "ZERO", "500", "-10", "5"), "-0.1"),
    ]);
    r["buys"] = json!([{"symbol":"FUND", "class":"US", "amount":"2000"}]);
    let proposal = propose(r);
    let sells = proposal["etf_rebal_sells"].as_array().unwrap();
    assert_eq!(sells.len(), 4);
    for (sell, (shares, value, pnl)) in sells.iter().zip([
        ("4", "400", "40"),
        ("3.372962", "337.2962", "-33.72962"),
        ("10.12345678", "500", "75"),
        ("0.05", "5", "-0.5"),
    ]) {
        assert_money(&sell["quantity"], shares);
        let value_delta = (sell["market_value"]
            .as_str()
            .unwrap()
            .parse::<Decimal>()
            .unwrap()
            - value.parse::<Decimal>().unwrap())
        .abs();
        // Division precedes scaling and can leave a residual below a cent.
        assert!(value_delta < Decimal::new(1, 23), "{sell}");
        assert_money(
            &json!(
                sell["pnl"]
                    .as_str()
                    .unwrap()
                    .parse::<Decimal>()
                    .unwrap()
                    .round_dp(5)
                    .to_string()
            ),
            pnl,
        );
    }
    assert_money(&proposal["gains"], "115");
    assert_money(&proposal["losses"], "34.23");
    // Score fees from the solver fractions, including unrounded shares and
    // including the purchase's estimated fees before its funding trim.
    assert_money(&proposal["unrounded_fees"], "0.940161684665");
    assert_money(&proposal["fees"], "0.94");
    assert_money(&proposal["buys"][0][1], "1241.35");
}

#[test]
fn preserves_split_symbols_and_protects_bonds_when_budget_is_short() {
    let mut r = request();
    r["cash"] = json!("230");
    r["min_reserve"] = json!("20");
    r["fees"] = json!("0.004");
    r["buys"] = json!([
        {"symbol":"BOND", "class":"Bonds", "amount":"100"},
        {"symbol":"ZZZ", "class":"US", "amount":"100"},
        {"symbol":"AAA", "class":"US", "amount":"100"},
        {"symbol":"DUST", "class":"Intl", "amount":"1"},
    ]);
    let proposal = propose(r);
    assert_eq!(
        proposal["buy_symbols"],
        json!([["Bonds", "BOND"], ["US", "ZZZ"]])
    );
    assert_eq!(proposal["buy_splits"], json!([["US", "ZZZ", "AAA"]]));
    let buys = proposal["buys"].as_array().unwrap();
    assert_eq!(buys.len(), 2);
    assert_money(&buys[0][1], "100");
    assert_money(&buys[1][1], "109.99");
    let symbols = proposal["symbol_buys"].as_array().unwrap();
    assert_eq!(
        symbols
            .iter()
            .map(|buy| buy[0].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["BOND", "ZZZ", "AAA"]
    );
    assert_money(&symbols[1][1], "54.995");
    assert_money(&symbols[2][1], "54.995");
}

#[test]
fn matches_python_buy_rounding_and_keeps_largest_symbol_for_class_display() {
    let mut r = request();
    r["cash"] = json!("100");
    r["fees"] = json!("0");
    r["buys"] = json!([
        {"symbol":"ONE", "class":"US", "amount":"1.335"},
        {"symbol":"TWO", "class":"US", "amount":"2.675"},
        {"symbol":"THREE", "class":"Bonds", "amount":"2.625"},
    ]);
    let proposal = propose(r);
    assert_money(&proposal["buys"][0][1], "4.00");
    assert_money(&proposal["buys"][1][1], "2.62");
    assert_eq!(
        proposal["buy_symbols"],
        json!([["US", "TWO"], ["Bonds", "THREE"]])
    );
}

#[test]
fn estimates_unitemized_exit_fees_and_keeps_zero_proposal_empty() {
    let mut r = request();
    let empty = propose(r.clone());
    assert_eq!(empty["buys"], json!([]));
    assert_eq!(empty["etf_sells"], json!([]));
    assert_eq!(empty["stock_harvests"], json!([]));
    assert_eq!(empty["consolidations"], json!([]));
    for field in ["gains", "losses", "fees"] {
        assert_money(&empty[field], "0");
    }
    r["consolidations"] = json!([
        {"symbol":"STOCK", "selected":"1", "gains":[], "unitemized":["5000", 5]}
    ]);
    let proposal = propose(r);
    assert_eq!(proposal["consolidations"], json!(["STOCK"]));
    assert_money(&proposal["fees"], "2.25");
    assert_money(&proposal["gains"], "0");
}

#[test]
fn keeps_the_loss_sign_for_wash_screening_at_the_decimal_limit() {
    let mut r = request();
    r["etf"] = json!([choice(
        lot(1, "FULL", "100", "-0.000000000000000000000000000001", "10"),
        "1"
    )]);
    r["trims"] = json!([choice(
        lot(2, "PARTIAL", "100", "-0.0000000000000000000000000001", "10"),
        "0.1"
    )]);
    let proposal = propose(r);
    for field in ["etf_sells", "etf_rebal_sells"] {
        assert_money(
            &proposal[field][0]["pnl"],
            "-0.0000000000000000000000000001",
        );
    }
    assert_money(&proposal["losses"], "0");
}
