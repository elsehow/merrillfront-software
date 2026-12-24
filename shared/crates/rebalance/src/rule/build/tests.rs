use super::super::tests::Rng;
use super::super::*;
use super::PooledHousehold;
use serde_json::{Value, json};
use std::time::Instant;

fn d(text: &str) -> Decimal {
    text.parse().unwrap()
}

fn day(text: &str) -> NaiveDate {
    text.parse().unwrap()
}

/// An invented policy: 65 percent stock, traded below 60 percent to 62 and
/// above 70 percent to 68, buying the pooled fund POOL and the bond fund SAFE.
fn section(reserve: &str, invest_cash: bool, order: &[&str]) -> RebalancingRule {
    serde_json::from_value(json!({
        "schema_version": 1, "target": "0.65",
        "band": {"lower_trigger": "0.6", "lower_destination": "0.62",
                 "upper_destination": "0.68", "upper_trigger": "0.7"},
        "review_months": [4, 10], "min_cash_reserve": reserve,
        "stock_fund": "POOL", "bond_fund": "SAFE",
        "fees": {"commission_per_share": "0.004", "min_commission": "1.5",
                 "spread_rate": "0.0002", "limit_buffer": "0.003"},
        "max_gain_per_excess": "0.2", "min_excess_share": "0.15",
        "trading_cost": "0.0015", "min_order_usd": "500",
        "invest_cash": invest_cash,
        "sheltered": {"buy_stock_order": order, "sell_stock_order": order},
        "cash_order": ["taxable"],
        "replacements": {"POOL": ["SAFE"]}
    }))
    .unwrap()
}

fn lot(reference: usize, symbol: &str, quantity: &str, price: &str, basis: &str) -> Lot {
    Lot {
        lot: reference,
        symbol: symbol.into(),
        quantity: d(quantity),
        price_usd: d(price),
        basis_usd: d(basis),
        holding_started: day("2019-03-04"),
        acquired: day("2019-03-04"),
        pool: Some(symbol.into()),
        canadian_loss: false,
        bond: symbol == "SAFE",
    }
}

fn account(reference: usize, name: &str, stock: &str, bond: &str, cash: &str) -> ShelteredAccount {
    ShelteredAccount {
        account: reference,
        name: name.into(),
        stock: Position {
            symbol: "POOL".into(),
            value_usd: d(stock),
        },
        bond: Position {
            symbol: "SAFE".into(),
            value_usd: d(bond),
        },
        cash_usd: d(cash),
        last_bought: LastBought {
            stock: Some(day("2026-02-11")),
            bond: None,
        },
        withholding_rate: Decimal::ZERO,
    }
}

/// A household of 30,000 in stock and 9,000 in bonds in its taxable account,
/// 400 of cash, and an RRSP of 6,000, 3,000 and 600.
fn household(month_target: &str, review: bool) -> PooledHousehold {
    PooledHousehold {
        as_of: day("2026-04-01"),
        rebalancing_rule: section("1250", false, &["RRSP"]),
        price_level: Decimal::ONE,
        month_target: d(month_target),
        taxable_stock_usd: d("30000"),
        taxable_bonds_usd: d("9000"),
        lots: vec![
            lot(4, "POOL", "120", "125", "11000"),
            lot(7, "SAFE", "180.5", "50", "9300"),
        ],
        other_acquisitions: vec![Acquisition {
            symbol: "POOL".into(),
            pool: Some("POOL".into()),
            acquired: day("2025-11-20"),
        }],
        recent_losses: BTreeMap::from([("SAFE".into(), vec![day("2025-12-01")])]),
        sheltered: vec![account(2, "RRSP", "6000", "3000", "600")],
        stock_buy: Quote {
            mark: d("125"),
            pool: Some("POOL".into()),
        },
        bond_buy: Quote {
            mark: d("50"),
            pool: Some("SAFE".into()),
        },
        cash_usd: d("400"),
        cash_needed_usd: d("2700"),
        review,
        booked: None,
    }
}

/// The same household as a JSON request, written out by hand.
fn household_json(band: [&str; 4], target: &str, review: bool) -> Value {
    let lot = |reference: usize, symbol: &str, quantity: &str, price: &str, basis: &str| {
        json!({"lot": reference, "symbol": symbol, "quantity": quantity, "price_usd": price,
               "basis_usd": basis, "holding_started": "2019-03-04", "acquired": "2019-03-04",
               "pool": symbol, "canadian_loss": false, "bond": symbol == "SAFE"})
    };
    let mut section = serde_json::to_value(section("1250", false, &["RRSP"])).unwrap();
    section["target"] = json!(target);
    section["band"] = json!({"lower_trigger": band[0], "lower_destination": band[1],
                             "upper_destination": band[2], "upper_trigger": band[3]});
    let bond = Decimal::ONE - d(target);
    json!({
        "schema_version": 1,
        "as_of": "2026-04-01",
        "projection": {
            "schema_version": 1,
            "composition_id": "53301cf3d51962fa4915f29c7d2d9e83ea589089a894728541f0646019e28988",
            "book": {"funds": {"POOL": {"pooled stock": "1"}}, "direct": {}},
            "target_fund": "POOL",
            "allocation": {"equity": target, "bond": bond.to_string(), "reit": "0", "cash": "0"},
            "holdings": [
                {"symbol": "POOL", "asset_class": "Equity", "value_usd": "30000"},
                {"symbol": "SAFE", "asset_class": "Bond", "value_usd": "9000"},
                {"symbol": "USD", "asset_class": "Cash", "value_usd": "400"},
                {"symbol": "POOL", "asset_class": "Equity", "value_usd": "6000"},
                {"symbol": "SAFE", "asset_class": "Bond", "value_usd": "3000"},
                {"symbol": "USD", "asset_class": "Cash", "value_usd": "600"}
            ]
        },
        "lots": [lot(4, "POOL", "120", "125", "11000"), lot(7, "SAFE", "180.5", "50", "9300")],
        "other_acquisitions": [{"symbol": "POOL", "pool": "POOL", "acquired": "2025-11-20"}],
        "recent_losses": {"SAFE": ["2025-12-01"]},
        "non_tradable": [],
        "sheltered": [{"account": 2, "name": "RRSP",
                       "stock": {"symbol": "POOL", "value_usd": "6000"},
                       "bond": {"symbol": "SAFE", "value_usd": "3000"},
                       "cash_usd": "600",
                       "last_bought": {"stock": "2026-02-11", "bond": null},
                       "withholding_rate": "0"}],
        "rebalancing_rule": section,
        "max_company_drift_weight": null,
        "stock_buy": {"mark": "125", "pool": "POOL"},
        "bond_buy": {"mark": "50", "pool": "SAFE"},
        "cash_usd": "400",
        "cash_needed_usd": "2700",
        "review": review
    })
}

fn as_value(request: &Request) -> Value {
    serde_json::to_value(request).unwrap()
}

#[test]
fn a_pooled_household_is_the_request_its_json_states_and_gets_the_same_basket() {
    // At the policy's target the section goes in unchanged. Stock is 36,000 of
    // 49,000, about 73.5 percent: above the band, so the review sells stock.
    // At a month's target of 52 percent every bound moves down 13 points.
    let cases = [
        ("0.65", ["0.6", "0.62", "0.68", "0.7"]),
        ("0.52", ["0.47", "0.49", "0.55", "0.57"]),
    ];
    for (target, band) in cases {
        for review in [true, false] {
            let typed = Request::single_company(household(target, review)).unwrap();
            let json: Request =
                serde_json::from_value(household_json(band, target, review)).unwrap();
            assert_eq!(as_value(&typed), as_value(&json), "{target} {review}");
            let (typed, json) = (propose(typed), propose(json));
            assert!(typed.is_ok(), "{target} {review}: {typed:?}");
            assert_eq!(typed, json, "{target} {review}");
            let basket = typed.unwrap();
            if review {
                assert!(basket.measures.band_usd > Decimal::ZERO, "{target}");
            } else {
                // 400 of cash against 1,250 + 2,700 to keep: bonds are sold.
                assert!(basket.sells.iter().all(|s| s.reason == Reason::Cash));
                assert!(!basket.sells.is_empty() && basket.buys.is_empty());
            }
            // One company and no limit: nothing is ever excess.
            assert_eq!(basket.measures.drift_before_usd, Decimal::ZERO);
            assert!(basket.outside_company_limit.is_empty());
        }
    }
    // At the policy's target the section and its digest are the household's.
    let typed = Request::single_company(household("0.65", true)).unwrap();
    assert_eq!(
        typed.rebalancing_rule.sha256(),
        section("1250", false, &["RRSP"]).sha256()
    );
    // A target outside 0 to 1 is refused.
    for target in ["-0.01", "1.0001"] {
        assert!(Request::single_company(household(target, true)).is_err());
    }
}

/// Invented pooled facts: up to `most` lots of POOL and SAFE at gains and
/// losses, acquired long ago or near the order, in their pools or none; up to
/// three sheltered accounts; the month's target the policy's or another; and
/// cash above, at or below the cash to keep, with or without a review.
fn facts(rng: &mut Rng, most: u64) -> PooledHousehold {
    let as_of = day("2026-04-01");
    let date = |rng: &mut Rng| {
        if rng.between(0, 2) == 0 {
            as_of + chrono::Duration::days(rng.between(0, 70) as i64 - 60)
        } else {
            day("2018-07-09")
        }
    };
    let money = |rng: &mut Rng, ceiling: u64| Decimal::new(rng.between(0, ceiling * 100) as i64, 2);
    let prices = [
        rng.decimal(180, 4).max(d("4")),
        rng.decimal(70, 4).max(d("3")),
    ];
    let (mut lots, mut values) = (vec![], [Decimal::ZERO; 2]);
    for at in 0..rng.between(0, most) as usize {
        let bond = rng.between(0, 3) == 0;
        let symbol = if bond { "SAFE" } else { "POOL" };
        let quantity = rng.decimal(300, 3).max(d("0.5"));
        let price = prices[usize::from(bond)];
        let factor =
            ["0.6", "0.97", "0.9999", "1", "1.0002", "1.04", "1.5"][rng.between(0, 6) as usize];
        let acquired = date(rng);
        values[usize::from(bond)] += quantity * price;
        lots.push(Lot {
            lot: at * 3 + 1,
            symbol: symbol.into(),
            quantity,
            price_usd: price,
            basis_usd: (quantity * price * d(factor)).round_dp(2),
            holding_started: acquired,
            acquired,
            pool: (rng.between(0, 3) > 0).then(|| symbol.to_string()),
            canadian_loss: rng.between(0, 3) == 0,
            bond,
        });
    }
    // Lots not offered add to each holding.
    let [taxable_stock_usd, taxable_bonds_usd] = values.map(|offered| offered + money(rng, 20_000));
    let other_acquisitions = (0..rng.between(0, 2))
        .map(|_| Acquisition {
            symbol: ["POOL", "SAFE"][rng.between(0, 1) as usize].into(),
            pool: None,
            acquired: date(rng),
        })
        .collect();
    let names = ["RRSP", "TFSA", "LIRA"];
    let mut sheltered = vec![];
    for (at, name) in names.iter().enumerate().take(rng.between(0, 3) as usize) {
        let mut row = account(
            at + 10,
            name,
            &money(rng, 30_000).to_string(),
            &money(rng, 20_000).to_string(),
            &money(rng, 900).to_string(),
        );
        row.last_bought = LastBought {
            stock: (rng.between(0, 2) == 0).then(|| date(rng).min(as_of)),
            bond: (rng.between(0, 2) == 0).then(|| date(rng).min(as_of)),
        };
        sheltered.push(row);
    }
    let order: Vec<&str> = names
        .iter()
        .take(sheltered.len())
        .copied()
        .filter(|_| rng.between(0, 1) == 0)
        .collect();
    let reserve = money(rng, 1_800);
    let needed = match rng.between(0, 3) {
        0 => Decimal::ZERO,
        _ => money(rng, 6_000),
    };
    let keep = reserve + needed;
    let cash = match rng.between(0, 4) {
        0 => keep,
        1 => keep + money(rng, 3_000),
        2 => (keep - money(rng, 3_000)).max(Decimal::ZERO),
        3 => keep + Decimal::new(1, 2),
        _ => money(rng, 9_000),
    };
    let month_target = if rng.between(0, 1) == 0 {
        d("0.65")
    } else {
        Decimal::new(rng.between(250_000, 900_000) as i64, 6)
    };
    let mut recent_losses = BTreeMap::new();
    if rng.between(0, 9) == 0 {
        recent_losses.insert("SAFE".to_string(), vec![date(rng).min(as_of)]);
    }
    PooledHousehold {
        as_of,
        rebalancing_rule: section(&reserve.to_string(), rng.between(0, 1) == 0, &order),
        price_level: Decimal::ONE,
        month_target,
        taxable_stock_usd,
        taxable_bonds_usd,
        lots,
        other_acquisitions,
        recent_losses,
        sheltered,
        stock_buy: Quote {
            mark: prices[0],
            pool: Some("POOL".into()),
        },
        bond_buy: Quote {
            mark: prices[1],
            pool: Some("SAFE".into()),
        },
        cash_usd: cash,
        cash_needed_usd: needed,
        review: rng.between(0, 2) == 0,
        booked: None,
    }
}

#[test]
fn every_invented_pooled_request_is_a_json_request_with_the_same_basket() {
    let mut rng = Rng(71);
    let (mut baskets, mut refused, mut recentred) = (0, 0, 0);
    for case in 0..3_000 {
        let typed = Request::single_company(facts(&mut rng, 40)).unwrap();
        let value = serde_json::to_value(&typed).unwrap();
        let json: Request = serde_json::from_value(value.clone()).unwrap();
        assert_eq!(serde_json::to_value(&json).unwrap(), value, "case {case}");
        recentred += usize::from(typed.rebalancing_rule.target != d("0.65"));
        let (typed, json) = (propose(typed), propose(json));
        assert_eq!(typed, json, "case {case}: {value}");
        match typed {
            Ok(basket) => {
                baskets += 1;
                assert_eq!(basket.measures.drift_before_usd, Decimal::ZERO);
            }
            Err(_) => refused += 1,
        }
    }
    println!("{baskets} baskets, {refused} refused, {recentred} recentred");
    assert!(
        baskets > 2_000 && recentred > 1_000,
        "{baskets} {refused} {recentred}"
    );
}

#[test]
fn an_idle_run_gets_a_basket_with_no_sale_purchase_or_exchange() {
    let mut rng = Rng(89);
    let (mut idle_runs, mut empty_not_idle, mut traded) = (0, 0, 0);
    for case in 0..6_000 {
        let facts = facts(&mut rng, 40);
        let request = Request::single_company(facts).unwrap();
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
        let value = serde_json::to_value(&request).unwrap();
        let result = propose(request);
        let empty = result.as_ref().is_ok_and(|basket| {
            basket.sells.is_empty() && basket.buys.is_empty() && basket.exchanges.is_empty()
        });
        if is_idle {
            idle_runs += 1;
            assert!(empty, "case {case}: {result:?}: {value}");
        } else if empty {
            empty_not_idle += 1;
        } else {
            traded += 1;
        }
    }
    println!("{idle_runs} idle, {empty_not_idle} empty but not idle, {traded} traded");
    assert!(idle_runs > 800 && traded > 2_000, "{idle_runs} {traded}");
}

/// A book for the timing: `lots` lots, one in four of SAFE, all long held, at
/// gains and losses; `accounts` sheltered accounts in the section's order;
/// stock at `stock_share` of the household; `needed` beyond the reserve.
fn timing_book(
    lots: usize,
    accounts: usize,
    stock_share: Decimal,
    review: bool,
    needed: Decimal,
) -> PooledHousehold {
    let (stock_price, bond_price) = (d("87.4312"), d("31.0567"));
    // A review opens with more than the 1,250 to keep; a raise with 300
    // against 1,250 and `needed`.
    let cash = if review { d("1600") } else { d("300") };
    let mut offered = vec![];
    let mut values = [Decimal::ZERO; 2];
    for at in 0..lots {
        let bond = at % 4 == 3;
        let price = if bond { bond_price } else { stock_price };
        let quantity = Decimal::new(1_000 + (at as i64 * 7_919) % 90_000, 3);
        // Gains and losses, but none at cost: a sale at cost is a loss after
        // its commission, which the gate refuses beside a purchase of POOL.
        let factor = Decimal::new(70 + (at as i64 * 37) % 60, 2);
        let factor = if factor == Decimal::ONE {
            d("1.01")
        } else {
            factor
        };
        values[usize::from(bond)] += quantity * price;
        offered.push(Lot {
            lot: at,
            symbol: if bond { "SAFE" } else { "POOL" }.into(),
            quantity,
            price_usd: price,
            basis_usd: (quantity * price * factor).round_dp(2),
            holding_started: day("2017-05-02"),
            acquired: day("2017-05-02"),
            pool: None,
            canadian_loss: false,
            bond,
        });
    }
    // Each sheltered account holds 9,000 of POOL, 4,000 of SAFE and 150 of
    // cash. The taxable holdings are the offered lots and as much more as
    // puts stock at `stock_share` of the household.
    let names = ["RRSP", "TFSA", "LIRA"];
    let sheltered: Vec<ShelteredAccount> = (0..accounts)
        .map(|at| account(at + 1, names[at], "9000", "4000", "150"))
        .collect();
    let order: Vec<&str> = names.iter().take(accounts).copied().collect();
    let held = Decimal::from(accounts as u64);
    let (other_stock, other) = (d("9000") * held, d("13150") * held + cash);
    let least_stock =
        (stock_share * (values[1] + other) - other_stock) / (Decimal::ONE - stock_share);
    let stock = values[0].max(least_stock).round_dp(2);
    let bond = ((stock + other_stock) / stock_share - stock - other).round_dp(2);
    PooledHousehold {
        as_of: day("2026-04-01"),
        rebalancing_rule: section("1250", false, &order),
        price_level: Decimal::ONE,
        month_target: d("0.65"),
        taxable_stock_usd: stock,
        taxable_bonds_usd: bond,
        lots: offered,
        other_acquisitions: vec![],
        recent_losses: BTreeMap::new(),
        sheltered,
        stock_buy: Quote {
            mark: stock_price,
            pool: None,
        },
        bond_buy: Quote {
            mark: bond_price,
            pool: None,
        },
        cash_usd: cash,
        cash_needed_usd: needed,
        review,
        booked: None,
    }
}

/// Microseconds per call of `f` on `n` prepared inputs.
fn per_call<T, R>(inputs: Vec<T>, mut f: impl FnMut(T) -> R) -> f64 {
    let n = inputs.len();
    let start = Instant::now();
    for input in inputs {
        std::hint::black_box(f(input));
    }
    start.elapsed().as_secs_f64() * 1e6 / n as f64
}

/// Run with `cargo test --release -p rebalance --lib timing -- --ignored --nocapture`.
#[test]
#[ignore]
fn timing() {
    let calls = |lots: usize| (200_000 / (lots + 20)).clamp(50, 5_000);
    println!(
        "case                         lots  accounts  build_us  propose_us  sells  buys  exchanges  band_usd"
    );
    // The first raise is met by the bond lots; the second, of 30,000 beyond
    // the reserve, sells stock lots too in the books of 8 and 32 lots.
    let cases = [
        ("raise, not a review", d("0.65"), false, d("3700")),
        ("raise past the bonds", d("0.65"), false, d("30000")),
        ("review inside the band", d("0.65"), true, Decimal::ZERO),
        ("review above the band", d("0.8"), true, Decimal::ZERO),
    ];
    for (name, share, review, needed) in cases {
        for accounts in [0, 3] {
            for lots in [8, 32, 256, 3_000] {
                let n = calls(lots);
                let book = || timing_book(lots, accounts, share, review, needed);
                let build = per_call((0..n).map(|_| book()).collect(), Request::single_company);
                let requests: Vec<Request> = (0..n)
                    .map(|_| Request::single_company(book()).unwrap())
                    .collect();
                let propose_us = per_call(requests, propose);
                let basket = propose(Request::single_company(book()).unwrap()).unwrap();
                println!(
                    "{name:<28} {lots:>5} {accounts:>9} {build:>9.2} {propose_us:>11.2} {:>6} {:>5} {:>10} {:>9}",
                    basket.sells.len(),
                    basket.buys.len(),
                    basket.exchanges.len(),
                    basket.measures.band_usd
                );
            }
        }
    }
    // Where the time of the 32-lot raise goes: each part of `propose` alone.
    for accounts in [0, 3] {
        let n = 20_000;
        let book = || timing_book(32, accounts, d("0.65"), false, d("3700"));
        let request = Request::single_company(book()).unwrap();
        let requests = || {
            (0..n)
                .map(|_| Request::single_company(book()).unwrap())
                .collect::<Vec<_>>()
        };
        let whole = per_call(requests(), propose);
        let build = per_call((0..n).map(|_| book()).collect(), Request::single_company);
        let validate_us = per_call((0..n).collect(), |_| validate(&request));
        let plan_us = per_call((0..n).collect(), |_| sheltered_plan(&request));
        let plan = sheltered_plan(&request).unwrap();
        let screen_us = per_call((0..n).collect(), |_| {
            let mut screen = Screen::new(&request, &plan);
            (screen.bar(&request), screen.held_back(&request))
        });
        let (_, _, stock_held) = totals(&request.projection);
        let mut symbols: BTreeSet<Symbol> = stock_held.keys().cloned().collect();
        symbols.insert(Symbol::new("POOL"));
        let totals_us = per_call((0..n).collect(), |_| totals(&request.projection));
        let look_us = per_call((0..n).collect(), |_| look(&request.projection, &symbols));
        let waiting_us = per_call((0..n).collect(), |_| waiting(&request));
        let digest_us = per_call((0..n).collect(), |_| request.rebalancing_rule.sha256());
        let section_us = per_call((0..n).collect(), |_| {
            request.rebalancing_rule.clone().validated()
        });
        let parts =
            validate_us + plan_us + screen_us + totals_us + look_us + waiting_us + digest_us;
        println!(
            "32-lot raise, {accounts} accounts: propose {whole:.2} us; build {build:.2}; validate {validate_us:.2} \
             (of which the section's clone and check {section_us:.2}); sheltered plan {plan_us:.2}; gate screen \
             {screen_us:.2}; totals {totals_us:.2}; look-through {look_us:.2}; long-term wait {waiting_us:.2}; \
             section digest {digest_us:.2}; the rest (lot ranking, cash step rows, purchases, measures) {:.2}",
            whole - parts
        );
    }
}

#[test]
fn idle_is_a_run_with_nothing_to_pay_and_no_cash_to_invest() {
    // 1,250 of reserve and 2,700 needed: 3,950 to keep. Under invest_cash a
    // cent beyond it, or a cent in a sheltered account, is cash to invest.
    let keep = d("3950");
    let cent = Decimal::new(1, 2);
    for invest_cash in [false, true] {
        let rule = section("1250", invest_cash, &[]);
        let none = Decimal::ZERO;
        assert!(idle(&rule, keep, d("2700"), none, false));
        assert!(!idle(&rule, keep - cent, d("2700"), none, false));
        assert!(!idle(&rule, keep, d("2700"), none, true));
        assert_eq!(
            idle(&rule, keep + cent, d("2700"), none, false),
            !invest_cash
        );
        assert_eq!(idle(&rule, keep, d("2700"), cent, false), !invest_cash);
        assert!(!idle(&rule, keep + cent, d("2700"), none, true));
    }
}

#[test]
fn a_pooled_raise_passes_over_a_lot_whose_gain_is_smaller_than_its_commission() {
    // 400 of cash against 3,950 to keep, and no bond lot on offer: stock lots
    // closest to their cost are sold. Lot 4 is 0.10 above its cost; sold with
    // lot 5 its share of the order's commission of 1.50 is above that, so its
    // booked sale is a loss, and POOL was bought twelve days before the order.
    let pooled = |recent: bool| {
        let mut facts = household("0.65", false);
        facts.lots = vec![
            lot(4, "POOL", "10", "125", "1249.9"),
            lot(5, "POOL", "40", "125", "4000"),
        ];
        if recent {
            facts.other_acquisitions[0].acquired = day("2026-03-20");
        }
        Request::single_company(facts).unwrap()
    };
    let sold = |basket: &Basket| -> Vec<(usize, Decimal)> {
        basket.sells.iter().map(|s| (s.lot, s.shares)).collect()
    };
    let long_ago = propose(pooled(false)).unwrap();
    assert_eq!(sold(&long_ago), [(4, d("10")), (5, d("19"))]);
    // The loss is barred: lot 4 is held back and lot 5 alone raises the cash,
    // as it does when lot 4 is not on offer.
    let basket = propose(pooled(true)).unwrap();
    assert_eq!(sold(&basket), [(5, d("29"))]);
    assert_eq!(basket.measures.cash_short_usd, Decimal::ZERO);
    let mut without = pooled(true);
    let moved = without.lots.remove(0);
    without.other_acquisitions.push(Acquisition {
        symbol: moved.symbol,
        pool: moved.pool,
        acquired: moved.acquired,
    });
    assert_eq!(propose(without).unwrap(), basket);
}

#[test]
fn the_dollar_settings_follow_the_month_price_level() {
    // At a price level of 1.5 the reserve of 1,250 is 1,875, the least excess
    // order of 500 is 750, and the commissions of at least 1.50 and 0.004 a
    // share are 2.25 and 0.006: the request of a section stating those dollars.
    let mut stated = household("0.52", true);
    let mut dollars = section("1875", false, &["RRSP"]);
    dollars.min_order_usd = d("750");
    dollars.fees.min_commission = d("2.25");
    dollars.fees.commission_per_share = d("0.006");
    stated.rebalancing_rule = dollars;
    let mut indexed = household("0.52", true);
    indexed.price_level = d("1.5");
    let (indexed, stated) = (
        Request::single_company(indexed).unwrap(),
        Request::single_company(stated).unwrap(),
    );
    assert_eq!(as_value(&indexed), as_value(&stated));
    assert_eq!(propose(indexed), propose(stated));
    // A level that is not positive is refused.
    for level in ["0", "-1"] {
        let mut facts = household("0.65", true);
        facts.price_level = d(level);
        assert_eq!(
            Request::single_company(facts).err(),
            Some(format!("the price level {level} is not positive"))
        );
    }
}

#[test]
fn a_month_target_of_all_bonds_or_all_stock_is_answered_review_or_not() {
    // Stock is 36,000 of 49,000. At a target of 0 the band moved there sells
    // stock above 5 percent down to 3; at 1 it buys stock below 95 percent up
    // to 97. A run that is not a review raises the cash, from the bonds alone.
    for (target, band) in [
        ("0", ["0", "0", "0.03", "0.05"]),
        ("1", ["0.95", "0.97", "1", "1"]),
    ] {
        for review in [true, false] {
            let typed = Request::single_company(household(target, review)).unwrap();
            let json: Request =
                serde_json::from_value(household_json(band, target, review)).unwrap();
            assert_eq!(as_value(&typed), as_value(&json), "{target} {review}");
            let basket = propose(typed).unwrap();
            let measures = &basket.measures;
            if !review {
                assert!(!basket.sells.is_empty() && basket.buys.is_empty());
                assert!(basket.sells.iter().all(|s| s.reason == Reason::Cash));
            } else if target == "0" {
                // The RRSP sells stock first, then the taxable account.
                assert!(measures.band_usd > Decimal::ZERO);
                assert!(measures.sheltered_usd < Decimal::ZERO);
                assert!(measures.stock_after_usd < measures.stock_before_usd);
                assert!(basket.buys.iter().all(|buy| buy.symbol == "SAFE"));
            } else {
                // The RRSP buys stock with its bonds and cash; the taxable
                // bond lot is at a loss beside a purchase of SAFE, so it is
                // held back, and the cash still missing sells stock.
                assert!(measures.band_usd > Decimal::ZERO);
                assert_eq!(measures.sheltered_usd, d("3600"));
                assert!(basket.buys.is_empty());
            }
        }
    }
    // Every invented pooled household is answered at either target: a fund
    // the gate bars is named, not a refusal.
    let mut rng = Rng(97);
    let mut barred = 0;
    for case in 0..2_000 {
        let mut facts = facts(&mut rng, 40);
        facts.month_target = Decimal::from(case % 2);
        match propose(Request::single_company(facts).unwrap()) {
            Ok(basket) => barred += usize::from(!basket.barred.is_empty()),
            Err(error) => panic!("case {case}: {error}"),
        }
    }
    assert!(barred > 0, "{barred}");
}

#[test]
fn every_cash_order_gives_within_each_account_and_idle_stays_exact() {
    use crate::policy::TAXABLE;
    let (mut rng, mut orders) = (Rng(113), Rng(127));
    let (mut idle_runs, mut drawn, mut first, mut capped, mut bought_beside) = (0, 0, 0, 0, 0);
    for case in 0..6_000 {
        let mut facts = facts(&mut rng, 40);
        // A cash order of the taxable account and some of the sheltered
        // accounts, in any order, each with its own withholding rate.
        let mut order = vec![TAXABLE.to_string()];
        for account in facts.sheltered.iter_mut() {
            account.withholding_rate = ["0", "0.15", "0.3", "0.2345", "0.99"]
                [orders.between(0, 4) as usize]
                .parse()
                .unwrap();
            if orders.between(0, 2) > 0 {
                let at = orders.between(0, order.len() as u64) as usize;
                order.insert(at, account.name.clone());
            }
        }
        facts.rebalancing_rule.cash_order = order.clone();
        let request = Request::single_company(facts).unwrap();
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
        let keep = request.rebalancing_rule.min_cash_reserve + request.cash_needed_usd;
        let short = keep - request.cash_usd;
        let held: Vec<(String, Decimal)> = request
            .sheltered
            .iter()
            .map(|a| {
                (
                    a.name.clone(),
                    a.cash_usd + a.stock.value_usd + a.bond.value_usd,
                )
            })
            .collect();
        let value = serde_json::to_value(&request).unwrap();
        let Ok(basket) = propose(request) else {
            continue;
        };
        if is_idle {
            idle_runs += 1;
            assert!(
                basket.sells.is_empty()
                    && basket.buys.is_empty()
                    && basket.exchanges.is_empty()
                    && basket.withdrawals.is_empty(),
                "case {case}: {value}"
            );
        }
        let measures = &basket.measures;
        if short > Decimal::ZERO {
            assert!(
                measures.cash_raised_usd + measures.cash_short_usd >= short,
                "case {case}: {value}"
            );
        } else {
            assert!(basket.withdrawals.is_empty(), "case {case}: {value}");
        }
        let mut net = Decimal::ZERO;
        for w in &basket.withdrawals {
            drawn += 1;
            let place = order
                .iter()
                .position(|name| *name == w.name)
                .expect("named");
            first += usize::from(place < order.iter().position(|n| n == TAXABLE).unwrap());
            let (_, all) = held.iter().find(|(name, _)| *name == w.name).unwrap();
            assert!(
                w.gross_usd <= *all + Decimal::new(1, 2),
                "case {case}: {value}"
            );
            capped += usize::from(w.gross_usd >= *all - Decimal::new(1, 2));
            assert_eq!(w.withheld_usd + w.net_usd, w.gross_usd, "case {case}");
            assert!(w.withheld_usd <= w.gross_usd * d("0.99") + Decimal::new(1, 2));
            net += w.net_usd;
        }
        assert!(net <= measures.cash_raised_usd, "case {case}: {value}");
        // No purchase is paid with what is withdrawn: when anything is, the
        // purchases cost no more than the taxable account's sales bring.
        if !basket.withdrawals.is_empty() {
            let brought: Decimal = basket.sells.iter().map(|sale| sale.value_usd).sum();
            let cost: Decimal = basket.buys.iter().map(|buy| buy.limit_value_usd).sum();
            assert!(cost <= brought, "case {case}: {value}");
            bought_beside += usize::from(!basket.buys.is_empty());
        }
    }
    println!(
        "{idle_runs} idle, {drawn} withdrawals, {first} before the taxable turn, {capped} of all \
         held, {bought_beside} buying beside them"
    );
    assert!(
        idle_runs > 800 && drawn > 500 && first > 200 && capped > 20,
        "{idle_runs} {drawn} {first} {capped}"
    );
}

#[test]
fn a_walk_says_when_it_ran_out_of_the_offered_lots() {
    // The household needs 2,700 beside its reserve of 1,250 and holds 400:
    // 3,550 is raised from the bond lot, which holds 9,025.
    let basket = propose(Request::single_company(household("0.65", false)).unwrap()).unwrap();
    assert!(basket.sells.iter().all(|sale| sale.lot == 7));
    assert_eq!(basket.exhausted, Exhausted::default());
    // With only 40 bond shares (2,000) the bonds run out 1,550 short and
    // stock is sold for the rest; with no stock lot offered either, both run
    // out, the second time with the bond sale's commission still to raise.
    let mut facts = household("0.65", false);
    facts.lots[1].quantity = d("40");
    let basket = propose(Request::single_company(facts).unwrap()).unwrap();
    assert!(basket.sells.iter().any(|sale| sale.lot == 4));
    assert_eq!(
        basket.exhausted,
        Exhausted {
            stock: false,
            bonds: true,
            stock_usd: d("0"),
            bonds_usd: d("1550")
        }
    );
    let mut facts = household("0.65", false);
    facts.lots[1].quantity = d("40");
    facts.lots.remove(0);
    let basket = propose(Request::single_company(facts).unwrap()).unwrap();
    assert_eq!(
        basket.exhausted,
        Exhausted {
            stock: true,
            bonds: true,
            stock_usd: d("1551.9"),
            bonds_usd: d("1551.9")
        }
    );
    assert!(basket.measures.cash_short_usd > Decimal::ZERO);
    // A walk that wants nothing has not run out, even with no lot offered.
    let mut facts = household("0.65", false);
    facts.cash_needed_usd = Decimal::ZERO;
    facts.cash_usd = d("1250");
    facts.lots.clear();
    let basket = propose(Request::single_company(facts).unwrap()).unwrap();
    assert_eq!(basket.exhausted, Exhausted::default());
}

/// A lot's place in its sleeve's walk: its gain or loss per dollar at the
/// mark, unsigned, as the rule orders bonds and stock.
fn walk_key(lot: &Lot) -> Decimal {
    if lot.bond {
        let value = lot.quantity * lot.price_usd;
        (value - lot.basis_usd).abs() / value
    } else {
        (lot.price_usd - lot.basis_usd / lot.quantity).abs() / lot.price_usd
    }
}

#[test]
fn a_window_whose_walks_did_not_run_out_answers_as_every_lot_would() {
    // Offer only the lots of one sleeve closest to their cost, stating the
    // others as acquisitions. When no walk over that sleeve ran out, in the
    // basket or a basket the gate refused before it, and every lot sold, by
    // either, is closer to its cost than any lot not offered, the basket is
    // the one every lot gives.
    let mut rng = Rng(151);
    let (mut stood, mut ran_out, mut sold_inside, mut in_rounds) = (0, 0, 0, 0);
    for case in 0..1_500 {
        let seed = rng.0;
        let full =
            answer(Request::single_company(facts(&mut rng, 60)).unwrap()).and_then(Answer::basket);
        let Ok((full, _)) = full else { continue };
        for bond in [false, true] {
            for n in [0, 1, 3, 8] {
                let mut facts = facts(&mut Rng(seed), 60);
                let mut keys: Vec<(Decimal, usize)> = facts
                    .lots
                    .iter()
                    .enumerate()
                    .filter(|(_, lot)| lot.bond == bond)
                    .map(|(at, lot)| (walk_key(lot), at))
                    .collect();
                if n >= keys.len() {
                    continue;
                }
                keys.sort();
                let edge = keys[n].0;
                let outside: BTreeSet<usize> = keys[n..].iter().map(|(_, at)| *at).collect();
                let mut lots = vec![];
                for (at, lot) in std::mem::take(&mut facts.lots).into_iter().enumerate() {
                    if outside.contains(&at) {
                        facts.other_acquisitions.push(Acquisition {
                            symbol: lot.symbol,
                            pool: lot.pool,
                            acquired: lot.acquired,
                        });
                    } else {
                        lots.push(lot);
                    }
                }
                facts.lots = lots;
                let keyed: BTreeMap<usize, Decimal> = facts
                    .lots
                    .iter()
                    .map(|lot| (lot.lot, walk_key(lot)))
                    .collect();
                let bonds: BTreeSet<usize> = facts
                    .lots
                    .iter()
                    .filter(|lot| lot.bond)
                    .map(|lot| lot.lot)
                    .collect();
                let Ok((basket, held)) =
                    answer(Request::single_company(facts).unwrap()).and_then(Answer::basket)
                else {
                    continue;
                };
                // A walk that ran out still wanted some sales; none that did not.
                let ran = basket.exhausted;
                assert_eq!(ran.stock, ran.stock_usd > Decimal::ZERO, "case {case}");
                assert_eq!(ran.bonds, ran.bonds_usd > Decimal::ZERO, "case {case}");
                let exhausted = if bond { ran.bonds } else { ran.stock };
                let inside = basket
                    .sells
                    .iter()
                    .map(|sale| sale.lot)
                    .chain(held.sold_in_rounds.iter().copied())
                    .filter(|lot| bonds.contains(lot) == bond)
                    .all(|lot| keyed[&lot] < edge);
                if exhausted {
                    ran_out += 1;
                } else if inside {
                    stood += 1;
                    in_rounds += usize::from(!held.in_rounds.is_empty());
                    sold_inside += usize::from(
                        basket
                            .sells
                            .iter()
                            .any(|sale| bonds.contains(&sale.lot) == bond),
                    );
                    assert_eq!(basket, full, "case {case}, bonds {bond}, {n} offered");
                }
            }
        }
    }
    let said = format!(
        "{stood} windows stood, {sold_inside} of them selling, {in_rounds} after rounds, \
         {ran_out} ran out"
    );
    println!("{said}");
    assert!(
        stood > 1_000 && sold_inside > 100 && in_rounds > 10 && ran_out > 300,
        "{said}"
    );
}
