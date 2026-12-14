//! Does the review of emitted trades accept the baskets `shared/spec` accepts?
//!
//! `Merrillfront/Simulator/Rebalance/Spec.lean` says a basket of trades is feasible when
//! the books accept it as a history: every sale, then every purchase. It
//! proves that happens exactly when no lot is sold more shares than it held,
//! over the whole basket, and no account's purchases cost more than its cash
//! plus what its own sales bring in (`run_basket_isSome`).
//!
//! `composition_optimizer::review` checks the trades the lot optimizer emits
//! before it measures how far they move each company from its target. A trade
//! names a security and a dollar amount: negative to sell, positive to buy.
//! The review applies every sale first, refuses one that sells more of a
//! security than is held, then every purchase, and refuses the basket if the
//! household's cash ends below zero after the transaction cost. Its holdings
//! name no account, so here they are one account: each security one lot whose
//! shares are cents at a cent a share, and the cash its cash. A trade of no
//! dollars is no trade: the spec has no trade of no shares. The transaction
//! cost is zero; a basket's fee is pinned in the opening-trade tests.
//!
//! Each basket is run through the books proved in `shared/spec/rust`, in whole
//! cents, where the two compare exactly. Every input is invented.

use proptest::prelude::*;
use serde_json::{Value, json};
use tax_optimize::composition_optimizer::{ReviewRequest, review};

/// The securities a trade may name: two held, and a fund that is not.
const SYMBOLS: [&str; 3] = ["A", "B", "VT"];
/// What is held of each, and the cash, in cents.
const HELD: [u64; 2] = [80_000, 20_000];
const CASH: u64 = 10_000;

/// $800.00 of A, $200.00 of B and $100.00 of cash, aiming at VT.
fn model() -> Value {
    json!({"projection": {
        "schema_version":2, "composition_id":"a".repeat(64), "target_fund":"VT",
        "target_basis":"published_stock_only_v1",
        "book":{"funds":{"VT":{"A":"0.5","B":"0.5"}}, "direct":{"A":"A","B":"B"},
            "fund_coverage":{"VT":{"published_equity_weight":"1", "unweighted_equity_rows":0,
                "zero_weight_equity_rows":0,"reported_categories":{}}}},
        "allocation":{"equity":"0.9","bond":"0","reit":"0","cash":"0.1"},
        "holdings":[{"symbol":"A","asset_class":"Equity","value_usd":"800"},
                    {"symbol":"B","asset_class":"Equity","value_usd":"200"},
                    {"symbol":"USD","asset_class":"Cash","value_usd":"100"}]},
        "instruments":{"A":"Equity","B":"Equity","VT":"Equity"},
        "max_company_drift_weight":"0.05"})
}

/// A trade: which security, and how many cents, negative to sell.
type Trade = (usize, i64);

fn dollars(cents: i64) -> String {
    rust_decimal::Decimal::new(cents, 2).to_string()
}

/// Whether the review accepts the trades. Any refusal other than the two
/// feasibility checks is a failure of the comparison, not a refusal.
fn production_accepts(trades: &[Trade]) -> Result<bool, String> {
    let trades: Vec<Value> = trades
        .iter()
        .map(|&(symbol, cents)| json!({"symbol": SYMBOLS[symbol], "delta_usd": dollars(cents)}))
        .collect();
    let request: ReviewRequest = serde_json::from_value(
        json!({"model": model(), "trades": trades, "transaction_cost_usd": "0"}),
    )
    .map_err(|e| e.to_string())?;
    match review(&request) {
        Ok(_) => Ok(true),
        Err(why) => {
            let why = why.to_string();
            if why.contains("emitted sales exceed marked holdings")
                || why.contains("emitted trades exhaust cash")
            {
                Ok(false)
            } else {
                Err(why)
            }
        }
    }
}

/// Run the trades through the proved books, one owner's account in one
/// country that keeps cost by lot: every sale, then every purchase.
fn spec_accepts(trades: &[Trade]) -> bool {
    let mut books = books::Books::new(1);
    let account = books.open_account(
        vec![false],
        vec![books::Part {
            person: 0,
            shares: 1,
        }],
    );
    books.deposit(account, CASH);
    for shares in HELD {
        assert!(books.acquire(account, 0, 0, shares, 0, &vec![shares]));
    }
    for &(symbol, cents) in trades.iter().filter(|&&(_, cents)| cents < 0) {
        let shares = cents.unsigned_abs();
        if books.sell(account, symbol, shares, shares).is_none() {
            return false;
        }
    }
    for &(_, cents) in trades.iter().filter(|&&(_, cents)| cents > 0) {
        let shares = cents.unsigned_abs();
        if !books.acquire(account, 0, 0, shares, shares, &vec![shares]) {
            return false;
        }
    }
    true
}

fn compare(trades: &[Trade]) -> Result<(), String> {
    let spec = spec_accepts(trades);
    let production = production_accepts(trades)?;
    if spec != production {
        return Err(format!(
            "the spec {} and the review {}",
            if spec { "accepts" } else { "refuses" },
            if production { "accepts" } else { "refuses" },
        ));
    }
    Ok(())
}

/// A trade, and sometimes one placed on a boundary: all of a security, or all
/// the cash and proceeds left, plus `extra` cents.
fn trades() -> impl Strategy<Value = Vec<Trade>> {
    let trade = prop_oneof![
        4 => (0..2usize, 1..60_000i64).prop_map(|(symbol, cents)| (symbol, -cents)),
        4 => (0..3usize, 1..30_000i64),
        1 => (0..3usize, -90_000..90_000i64),
    ];
    (
        prop::collection::vec(trade, 0..6),
        prop::option::of((0..3usize, 0..2i64)),
        prop::option::of(0..2i64),
    )
        .prop_map(|(mut trades, sell_all, spend_all)| {
            if let Some((symbol, extra)) = sell_all {
                let held = HELD.get(symbol).copied().unwrap_or(0) as i64;
                if held + extra > 0 {
                    trades.push((symbol, -(held + extra)));
                }
            }
            if let Some(extra) = spend_all {
                let net: i64 = trades.iter().map(|&(_, cents)| cents).sum();
                let left = CASH as i64 - net + extra;
                if left > 0 {
                    trades.push((2, left));
                }
            }
            trades
        })
}

proptest! {
    // Failures print their own minimal case; keep no regression file.
    #![proptest_config(ProptestConfig {
        cases: 512,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn the_review_accepts_exactly_what_the_spec_accepts(trades in trades()) {
        if let Err(disagreement) = compare(&trades) {
            prop_assert!(false, "{trades:?}: {disagreement}");
        }
    }
}

/// The generator draws plenty of baskets each way.
#[test]
fn the_generator_draws_baskets_both_accepted_and_refused() {
    use proptest::strategy::ValueTree;
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let accepted = (0..1_000)
        .filter(|_| spec_accepts(&trades().new_tree(&mut runner).unwrap().current()))
        .count();
    assert!(
        (200..=800).contains(&accepted),
        "{accepted} of 1000 accepted"
    );
}

/// Baskets that take each path: a sale paying for a purchase, two sales of one
/// security that together sell all of it, one cent more, a sale of what is not
/// held, all the cash, and a cent more.
#[test]
fn worked_baskets_agree() {
    for (trades, accepted) in [
        (vec![(0, -25_000), (1, 24_000)], true),
        (vec![(0, -50_000), (0, -30_000)], true),
        (vec![(0, -50_000), (0, -30_001)], false),
        (vec![(2, -1)], false),
        (vec![(2, 10_000)], true),
        (vec![(2, 10_001)], false),
        (vec![(0, -80_001), (0, 80_001)], false),
        (vec![], true),
    ] {
        assert_eq!(spec_accepts(&trades), accepted, "{trades:?}");
        compare(&trades).unwrap_or_else(|why| panic!("{trades:?}: {why}"));
    }
}
