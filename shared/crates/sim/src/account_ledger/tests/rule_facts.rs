//! What the ledger states to the rebalancing rule, on invented books.
use super::*;
use crate::account_ledger::rule_facts::{
    FIRST_WINDOW, Facts, Offer, Sorted, Stated, Windowing, place_of, propose_windowed, reference,
};
use books::broker_cash::Charges;
use books::choice::{self, Sold};
use books::lots::Pick;
use books::postings::worth;
use chrono::NaiveDate;
use domain::contribution_share::{ContributionShare, ContributionShares};
use rebalance::policy::RebalancingRule;
use rebalance::rule::{self, Answer, Basket, NoTrade};
use rust_decimal::Decimal;

fn d(text: &str) -> Decimal {
    text.parse().unwrap()
}

fn day(text: &str) -> NaiveDate {
    text.parse().unwrap()
}

/// The household's names: a brokerage account, a pretax "plan" holding the
/// funds WORLD and AGG, and a "roth" holding the same two.
fn stated(l: &Ledger) -> Stated {
    let funds = Some(["WORLD".to_string(), "AGG".to_string()]);
    Stated::new(
        &l.treatments,
        l.terms.taxable,
        vec!["brokerage".into(), "plan".into(), "roth".into()],
        vec![None, funds.clone(), funds],
    )
    .unwrap()
}

/// The facts with no window sorted yet.
fn facts_of(l: &Ledger, month: usize, stated: &Stated, offer: Offer) -> Facts {
    l.rule_facts(month, 1., stated, offer, &mut [None, None])
        .unwrap()
}

/// A taxable lot of `pool`, acquired on `acquired`.
fn pooled(pool: &str, value: f64, us: f64, ca: f64, acquired: Date) -> Position {
    let asset = if pool.starts_with("BOND") {
        Asset::Bond
    } else {
        Asset::Stock
    };
    Position {
        pool: Some(pool.into()),
        acquired: Some(acquired),
        ..lot(asset, value, us, ca)
    }
}

/// A taxable lot of `shares` of `pool` at `price` dollars a share.
fn lot_of(pool: &str, shares: Decimal, price: f64, us: f64, ca: f64, acquired: Date) -> Position {
    use rust_decimal::prelude::ToPrimitive;
    Position {
        value: shares.to_f64().unwrap() * price,
        shares: Some(shares),
        ..pooled(pool, 0., us, ca, acquired)
    }
}

#[test]
fn each_lot_is_stated_in_shares_at_its_exact_price() {
    let old = Date::from_ymd(2020, 1, 1).unwrap();
    let mut l = ledger(vec![
        held(0, Asset::Cash, 12.),
        pooled("STOCKS", 400., 300., 520., old),
        // A US gain and a Canadian loss, of 20 shares at $20.
        lot_of("STOCKS2", d("20"), 20., 300., 700., old),
        // A loss in both.
        pooled("BONDS", 250., 260., 250., old),
        held(1, Asset::Bond, 100.),
        held(1, Asset::Cash, 3.),
        held(2, Asset::Stock, 50.),
    ]);
    l.price = [1.5, 0.9];
    let facts = facts_of(&l, 2, &stated(&l), Offer::ALL);
    assert_eq!(facts.as_of, day("2030-03-01"));
    assert_eq!(facts.cash_usd, d("12"));
    let symbols: Vec<&str> = facts.lots.iter().map(|lot| lot.symbol.as_str()).collect();
    assert_eq!(symbols, ["STOCKS", "STOCKS2", "BONDS"]);
    let stock = &facts.lots[0];
    // Opened at $1 a share, 400 shares at $1.50.
    assert_eq!(
        (stock.quantity, stock.price_usd, stock.basis_usd),
        (d("400"), d("1.5"), d("300"))
    );
    assert_eq!(stock.acquired, day("2020-01-01"));
    assert_eq!(stock.holding_started, day("2020-01-01"));
    assert_eq!(stock.pool.as_deref(), Some("STOCKS"));
    assert!(!stock.bond);
    // Its own shares, at its own price carried by the sleeve's return.
    let other = &facts.lots[1];
    assert_eq!((other.quantity, other.price_usd), (d("20"), d("30")));
    let bond = &facts.lots[2];
    assert_eq!((bond.quantity, bond.price_usd), (d("250"), d("0.9")));
    assert!(bond.bond);
    // What a share must bring in cents: its cost, seven cents, and a cent for
    // each doubling of the lots of the lot or of its pool.
    let needs = |lot: &rule::Lot| [lot.us_needs, lot.canadian_needs];
    assert_eq!(
        facts.lots.iter().map(needs).collect::<Vec<_>>(),
        [[83, 138], [1508, 3508], [112, 108]]
    );
    for lot in &facts.lots {
        let (sleeve, place) = place_of(lot.lot);
        assert_eq!(reference(sleeve, place), lot.lot);
        assert_eq!(sleeve == BOND, lot.bond);
    }
    assert_eq!(facts.taxable_usd, [d("1200"), d("225")]);
    assert!(facts.other_acquisitions.is_empty());
    assert!(facts.recent_losses.is_empty());
    let accounts: Vec<(usize, &str, Decimal, Decimal, Decimal)> = facts
        .sheltered
        .iter()
        .map(|a| {
            (
                a.account,
                a.name.as_str(),
                a.stock.value_usd,
                a.bond.value_usd,
                a.cash_usd,
            )
        })
        .collect();
    assert_eq!(
        accounts,
        [
            (1, "plan", d("0"), d("90"), d("3")),
            (2, "roth", d("75"), d("0"), d("0"))
        ]
    );
    assert_eq!(facts.sheltered[0].stock.symbol, "WORLD");
    assert_eq!(facts.sheltered[0].bond.symbol, "AGG");
    assert!(facts.sheltered[0].last_bought.stock.is_none());
    assert_eq!(
        (facts.stock_buy.mark, facts.stock_buy.pool.as_deref()),
        (d("1.5"), Some("STOCKS"))
    );
    assert_eq!(
        (facts.bond_buy.mark, facts.bond_buy.pool.as_deref()),
        (d("0.9"), Some("BONDS"))
    );
}

#[test]
fn the_household_states_its_names() {
    let l = ledger(vec![held(0, Asset::Cash, 1.)]);
    let funds = || Some(["WORLD".to_string(), "AGG".to_string()]);
    let names = || vec!["a".to_string(), "b".into(), "c".into()];
    assert!(
        Stated::new(
            &l.treatments,
            l.terms.taxable,
            names(),
            vec![None, funds(), funds()]
        )
        .is_ok()
    );
    assert!(
        Stated::new(
            &l.treatments,
            l.terms.taxable,
            vec!["a".into(), "a".into(), "c".into()],
            vec![None, funds(), funds()],
        )
        .is_err()
    );
    assert!(
        Stated::new(
            &l.treatments,
            l.terms.taxable,
            names(),
            vec![funds(), funds(), funds()],
        )
        .is_err()
    );
    let same = Some(["AGG".to_string(), "AGG".to_string()]);
    assert!(
        Stated::new(
            &l.treatments,
            l.terms.taxable,
            names(),
            vec![None, same, funds()],
        )
        .is_err()
    );
}

#[test]
fn a_window_offers_the_lots_nearest_their_cost_and_names_recent_others() {
    let at = |m: u32, day: u32| Date::from_ymd(2030, m, day).unwrap();
    // At $1 a share: costs of 0.5, 0.97, 1.02, 1.4 and 3 dollars a share, and
    // half a share at 0.8.
    let mut l = ledger(vec![
        pooled("STOCKS3", 100., 50., 50., at(1, 2)),
        pooled("STOCKS", 100., 97., 97., at(2, 20)),
        pooled("STOCKS2", 100., 102., 102., at(1, 2)),
        pooled("STOCKS3", 100., 140., 140., at(2, 27)),
        pooled("STOCKS", 100., 300., 300., at(1, 20)),
        pooled("STOCKS2", 0.5, 0.4, 0.4, at(1, 2)),
    ]);
    l.price = [1., 1.];
    // The two nearest lots are of STOCKS and STOCKS2. They are all of
    // STOCKS2's lots with a whole share, so its lot under a share comes with
    // them; STOCKS, offered in part, is named by its lot not offered.
    let facts = facts_of(&l, 2, &stated(&l), Offer([Some(2), None]));
    let mut basis: Vec<Decimal> = facts.lots.iter().map(|lot| lot.basis_usd).collect();
    basis.sort();
    assert_eq!(basis, [d("0.4"), d("97"), d("102")]);
    // Of the others, the one acquired within the screening days of 1 March,
    // and the far lot of STOCKS.
    let mut others: Vec<(&str, NaiveDate)> = facts
        .other_acquisitions
        .iter()
        .map(|a| (a.symbol.as_str(), a.acquired))
        .collect();
    others.sort();
    assert_eq!(
        others,
        [
            ("STOCKS", day("2030-01-20")),
            ("STOCKS3", day("2030-02-27"))
        ]
    );
    // The sleeve is stated whole; offered none, only the recent lots are read.
    assert_eq!(facts.taxable_usd[STOCK], d("500.5"));
    let facts = facts_of(&l, 2, &stated(&l), Offer([Some(0), None]));
    assert!(facts.lots.is_empty());
    let mut recent: Vec<NaiveDate> = facts
        .other_acquisitions
        .iter()
        .map(|a| a.acquired)
        .collect();
    recent.sort();
    assert_eq!(recent, [day("2030-02-20"), day("2030-02-27")]);
}

#[test]
fn a_listed_sale_at_a_loss_in_either_country_dates_its_pool() {
    let old = Date::from_ymd(2020, 1, 1).unwrap();
    let mut l = ledger(vec![
        // Sold at $1: a gain in both, a Canadian loss only, a gain in both.
        pooled("STOCKS", 100., 60., 60., old),
        pooled("STOCKS2", 100., 60., 130., old),
        pooled("STOCKS3", 100., 70., 70., old),
    ]);
    l.price = [1., 1.];
    let quote = l.quotes()[STOCK];
    let picks: Vec<Pick> = (0..3)
        .map(|place| Pick {
            place,
            units: l.ledger.held.pair[STOCK]
                .lot_views()
                .nth(place)
                .unwrap()
                .units[0]
                / 2,
            charge: 0,
            order: 0,
        })
        .collect();
    let date = l.date(3);
    let (gains, rows) = (
        &mut l.ledger.state.tallies.gains,
        &mut l.ledger.state.tallies.rows,
    );
    let paid =
        l.ledger.held.pair[STOCK].sell_listed(&picks, quote, rate_of(1.), date, (gains, rows));
    assert_eq!(paid, Some(3 * worth(50 * 100_000_000, quote).unwrap()));
    let facts = facts_of(&l, 3, &stated(&l), Offer::ALL);
    assert_eq!(
        facts.recent_losses.into_iter().collect::<Vec<_>>(),
        [("STOCKS2".to_string(), vec![day("2030-04-01")])]
    );

    // A US loss: the price falls below the first lot's cost.
    l.price = [0.5, 1.];
    let quote = l.quotes()[STOCK];
    let pick = [Pick {
        place: 0,
        units: 1_000_000_000,
        charge: 0,
        order: 0,
    }];
    let date = l.date(5);
    let (gains, rows) = (
        &mut l.ledger.state.tallies.gains,
        &mut l.ledger.state.tallies.rows,
    );
    l.ledger.held.pair[STOCK]
        .sell_listed(&pick, quote, rate_of(1.), date, (gains, rows))
        .unwrap();
    // The loss of 1 April is 61 days old by 1 June: it refuses no purchase,
    // and is not stated. On 1 May, 30 days on, it still was.
    let facts = facts_of(&l, 5, &stated(&l), Offer::ALL);
    let stated_losses: Vec<&Vec<NaiveDate>> = facts.recent_losses.values().collect();
    assert_eq!(stated_losses, [&vec![day("2030-06-01")]]);
    let facts = facts_of(&l, 4, &stated(&l), Offer::ALL);
    assert!(
        facts
            .recent_losses
            .values()
            .any(|days| days == &[day("2030-04-01")])
    );
}

#[test]
fn a_review_that_buys_in_a_sheltered_account_dates_the_purchase() {
    // Stock far below the band: the pretax account, first to buy stock,
    // exchanges its bonds.
    let mut l = ledger(vec![held(0, Asset::Cash, 10.), held(1, Asset::Bond, 500.)]);
    l.order(6, 1., 0.5, 0, true).unwrap();
    let facts = facts_of(&l, 7, &stated(&l), Offer::ALL);
    let plan = &facts.sheltered[0];
    assert!(plan.stock.value_usd > Decimal::ZERO);
    assert_eq!(plan.last_bought.stock, Some(day("2030-07-01")));
    assert_eq!(plan.last_bought.bond, None);
    assert_eq!(facts.sheltered[1].last_bought.stock, None);
}

/// Invented draws for the window's books.
struct Draws(u64);

impl Draws {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A value in `low..high`.
    fn real(&mut self, low: f64, high: f64) -> f64 {
        low + (high - low) * (self.next() % 1_000_000) as f64 / 1e6
    }

    fn pick(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// An invented policy: 60 percent stock, traded below 50 percent to 55 and
/// above 70 percent to 65, buying STOCKS and BONDS, the pretax plan exchanging.
fn section(reserve: &str, invest_cash: bool) -> RebalancingRule {
    serde_json::from_value(serde_json::json!({
        "schema_version": 1, "target": "0.6",
        "band": {"lower_trigger": "0.5", "lower_destination": "0.55",
                 "upper_destination": "0.65", "upper_trigger": "0.7"},
        "review_months": [3, 9], "min_cash_reserve": reserve,
        "stock_fund": "STOCKS", "bond_fund": "BONDS",
        "fees": {"commission_per_share": "0.006", "min_commission": "1.3",
                 "spread_rate": "0.0004", "limit_buffer": "0.004"},
        "max_gain_per_excess": "0.3", "min_excess_share": "0.2",
        "trading_cost": "0.0012", "min_order_usd": "350",
        "invest_cash": invest_cash,
        "sheltered": {"buy_stock_order": ["plan"], "sell_stock_order": ["plan"]},
        "cash_order": ["taxable", "plan"],
        "replacements": {}
    }))
    .unwrap()
}

/// A book of many taxable lots at costs on both sides of the price, some
/// bought within the last month, some smaller than a share and some with a
/// part of a share, of four pools each at its own price: STOCKS and BONDS, the
/// funds the rule buys, at 20 and 8 dollars, STOCKS2 and BONDS2 at 37.45 and
/// 11.30.
fn many_lots(draws: &mut Draws, lots: usize, rules: &Rules) -> Ledger {
    let mut positions = vec![
        held(0, Asset::Cash, draws.real(0., 3_000.)),
        held(1, Asset::Stock, draws.real(0., 20_000.)),
        held(1, Asset::Bond, draws.real(0., 20_000.)),
        held(2, Asset::Stock, draws.real(0., 5_000.)),
    ];
    for i in 0..lots {
        let at = draws.pick(4) as usize;
        let pool = ["STOCKS", "STOCKS2", "BONDS", "BONDS2"][at];
        let price = [20., 37.45, 8., 11.3][at];
        let shares = match draws.pick(9) {
            0 => Decimal::new(draws.pick(9_999) as i64 + 1, 4),
            1 => Decimal::new(draws.pick(2_000_000) as i64 + 10_000, 4),
            _ => Decimal::from(1 + draws.pick(200)),
        };
        let acquired = if draws.pick(6) == 0 {
            Date::from_ymd(2030, 2, 1 + draws.pick(28) as u32).unwrap()
        } else {
            Date::from_ymd(2010 + (i % 19) as i32, 1 + draws.pick(12) as u32, 1).unwrap()
        };
        let value = rust_decimal::prelude::ToPrimitive::to_f64(&shares).unwrap() * price;
        let cost = value * draws.real(0.5, 1.6);
        let canadian = cost * draws.real(0.85, 1.15);
        positions.push(lot_of(pool, shares, price, cost, canadian, acquired));
    }
    let o = opening_at([20., 8.], positions);
    let mut l = household(&o, rules).unwrap();
    l.price = [draws.real(0.6, 1.9), draws.real(0.8, 1.2)];
    l
}

#[test]
fn every_lot_is_an_exact_share_count_whatever_its_units_and_share_price() {
    // Lots of arbitrary shares, in ten-thousandths, of pools at arbitrary
    // prices in hundredths of a cent: each is stated as the shares the opening gave it, at a price
    // that makes its value the ledger's exact worth, and a month that must
    // sell many of them carries the rule's order out.
    let mut draws = Draws(0x0005_4A2E);
    let (mut lots_seen, mut odd, mut sold) = (0, 0, 0);
    let ticks = |usd: f64| (usd * 1e4).round().max(1.) / 1e4;
    for case in 0..40 {
        let prices = if case == 0 {
            [125., 80., 3.17]
        } else {
            [
                ticks(draws.real(0.05, 900.)),
                ticks(draws.real(0.05, 300.)),
                ticks(draws.real(0.01, 2_000.)),
            ]
        };
        let mut positions = vec![held(0, Asset::Cash, draws.real(0., 50.))];
        let mut given: BTreeMap<String, Vec<Decimal>> = BTreeMap::new();
        for _ in 0..12 {
            let at = draws.pick(3) as usize;
            let pool = ["STOCKS", "BONDS", "STOCKS2"][at];
            let shares = Decimal::new(draws.pick(90_000_000) as i64 + 1, 4);
            let value = rust_decimal::prelude::ToPrimitive::to_f64(&shares).unwrap() * prices[at];
            let cost = value * draws.real(0.5, 1.6);
            let acquired = Date::from_ymd(2012 + draws.pick(15) as i32, 3, 1).unwrap();
            positions.push(lot_of(pool, shares, prices[at], cost, cost, acquired));
            given.entry(pool.into()).or_default().push(shares);
        }
        let o = opening_at([prices[0], prices[1]], positions);
        let mut l = household(&o, &rules_with(section("0", false))).unwrap();
        l.price = [draws.real(0.5, 2.), draws.real(0.5, 2.)];
        let facts = facts_of(&l, 2, &stated(&l), Offer::ALL);
        let quotes = l.quotes();
        let mut found: BTreeMap<String, Vec<Decimal>> = BTreeMap::new();
        for lot in &facts.lots {
            let (sleeve, place) = place_of(lot.lot);
            let view = l.ledger.held.pair[sleeve].lot_views().nth(place).unwrap();
            let units = view.units[0] + view.units[1];
            // The value at the stated price is the units' exact worth.
            assert_eq!(
                lot.quantity * lot.price_usd,
                Decimal::from_i128_with_scale(i128::from(units) * i128::from(quotes[sleeve]), 18)
            );
            found
                .entry(lot.symbol.clone())
                .or_default()
                .push(lot.quantity);
            lots_seen += 1;
            odd += usize::from(lot.quantity.fract() != Decimal::ZERO);
        }
        for shares in given.values_mut().chain(found.values_mut()) {
            shares.sort();
        }
        assert_eq!(found, given, "case {case}");
        let total = l.total();
        let units_before = l.lots();
        l.trade(2, 1., 0.6, [total * draws.real(0.2, 0.9), 0., 0.], 0.)
            .unwrap();
        assert!(l.rule_month.refusal.is_none(), "{:?}", l.rule_month);
        sold += usize::from(l.lots() != units_before);
    }
    assert!(
        lots_seen > 400 && odd > 300 && sold > 30,
        "{lots_seen} {odd} {sold}"
    );
}

/// A decision without faults: its basket, or the reason of a month without a
/// trade as the full list's caller reads it, and how its windows went.
fn decided(
    windowed: Result<(Result<Basket, NoTrade>, Windowing), String>,
) -> (Result<Basket, String>, Windowing) {
    let (basket, how) = windowed.unwrap();
    (basket.map_err(|reason| reason.to_string()), how)
}

/// The basket for the full list, and for windows of `first` lots of each
/// sleeve, widened as the ledger widens them.
fn both(
    l: &Ledger,
    stated: &Stated,
    first: usize,
    ask: (Decimal, Decimal, bool, bool),
) -> (Result<Basket, String>, (Result<Basket, String>, Windowing)) {
    let (month_target, cash_needed, review, invest_cash) = ask;
    let sorted = std::cell::RefCell::new([None, None]);
    let household = |offer: Offer| {
        let facts = l.rule_facts(2, 1., stated, offer, &mut sorted.borrow_mut())?;
        Ok(facts.household(
            section("750", invest_cash),
            Decimal::ONE,
            month_target,
            cash_needed,
            review,
        ))
    };
    let full =
        household(Offer::ALL).and_then(|(h, _)| rule::propose(rule::Request::single_company(h)?));
    let reach = |k, from, dollars| l.reach(k, &mut sorted.borrow_mut(), from, dollars);
    let windowed = propose_windowed(l.sellable(), [first; 2], household, reach);
    (full, decided(windowed))
}

#[test]
fn a_windowed_basket_is_the_full_lists_basket() {
    let mut draws = Draws(0x005E_ED0F_1075);
    let (mut cases, mut traded, mut at_first, mut widened) = (0, 0, 0, 0);
    let (mut fallbacks, mut barred) = (0, 0);
    for _ in 0..12 {
        let mut l = many_lots(&mut draws, 260, &rules());
        // A loss sold this month on a stock pool, so its loss lots and the
        // purchases the gate sees meet a recent loss: on the stock fund's
        // own pool, a run that can buy the fund finds it barred.
        if draws.pick(2) == 0 {
            let pool = ["STOCKS2", "STOCKS"][draws.pick(2) as usize];
            let quote = l.quotes()[STOCK];
            let date = l.date(2);
            let loss = l.ledger.held.pair[STOCK]
                .lot_views()
                .find(|v| {
                    l.pool_names[v.pool] == pool && worth(v.units[0], quote).unwrap() < v.basis[0]
                })
                .map(|v| Pick {
                    place: v.place,
                    units: v.units[0],
                    charge: 0,
                    order: 0,
                });
            if let Some(pick) = loss {
                let (gains, rows) = (
                    &mut l.ledger.state.tallies.gains,
                    &mut l.ledger.state.tallies.rows,
                );
                l.ledger.held.pair[STOCK]
                    .sell_listed(&[pick], quote, rate_of(1.), date, (gains, rows))
                    .unwrap();
            }
        }
        let stated = stated(&l);
        for _ in 0..6 {
            // Mostly near the policy's target, sometimes far from it.
            let month_target = if draws.pick(4) == 0 {
                Decimal::new(draws.pick(1_000_000) as i64, 6)
            } else {
                Decimal::new(450_000 + draws.pick(300_000) as i64, 6)
            };
            let cash_needed = Decimal::new(draws.pick(800_000) as i64, 2);
            let review = draws.pick(2) == 0;
            let invest_cash = draws.pick(3) == 0;
            for first in [0, 2, FIRST_WINDOW] {
                let (full, (windowed, how)) = both(
                    &l,
                    &stated,
                    first,
                    (month_target, cash_needed, review, invest_cash),
                );
                assert_eq!(full, windowed, "{how:?}");
                cases += 1;
                traded += usize::from(full.as_ref().is_ok_and(|b| !b.sells.is_empty()));
                at_first += usize::from(how.calls == 1 && how.widened == 0);
                widened += usize::from(how.widened > 0 && !how.fallback);
                fallbacks += usize::from(how.fallback);
                barred += usize::from(full.as_ref().is_ok_and(|b| !b.barred.is_empty()));
            }
        }
    }
    // The test bites: windows that stood at once, widened windows, requests
    // that offered every lot, barred funds, and baskets that sell.
    let seen = format!(
        "{cases} cases: {traded} trade, {at_first} at the first window, {widened} widened, \
         {fallbacks} offered every lot, {barred} with a fund barred"
    );
    println!("{seen}");
    assert!(
        traded > cases / 4 && at_first > 0 && widened > 0 && fallbacks > 0 && barred > 0,
        "{seen}"
    );
}

/// The invented rules with `section`, whose withdrawals from the plan are
/// withheld at 25 percent.
fn rules_with(section: RebalancingRule) -> Rules {
    Rules {
        rebalancing_rule: section,
        ..rules()
    }
}

#[test]
fn the_ledger_carries_out_every_order_the_rule_gives_to_the_cent() {
    // Each month's order is executed and its withdrawals made by the proved
    // ledger, which refuses an order it cannot carry out, and the shell
    // compares the ledger's cents with the rule's: every sale's proceeds,
    // every purchase at its mark, every exchanging account's cash, and every
    // withdrawal's withholding and net. Any difference is an error. Among the
    // orders are full exits, which sell lots' parts of a share: the only sales
    // that lower the units the lots hold in parts of a share.
    let mut draws = Draws(0x0DE5_1A7E);
    let (mut months, mut called, mut traded, mut withdrew, mut refused) = (0, 0, 0, 0, 0);
    let mut exits = 0;
    for book in 0..10 {
        let invest_cash = book % 3 == 0;
        let reserve = ["0", "750", "1300.5"][book % 3];
        let mut l = many_lots(&mut draws, 120, &rules_with(section(reserve, invest_cash)));
        for month in 0..14 {
            let target = if draws.pick(5) == 0 {
                draws.real(0., 1.)
            } else {
                draws.real(0.45, 0.75)
            };
            // Mostly a month's spending; now and then more than the taxable
            // account holds, so the plan is drawn.
            let spending = if draws.pick(6) == 0 {
                [draws.real(200_000., 900_000.), 0., 0.]
            } else {
                [
                    draws.real(0., 6_000.),
                    draws.real(0., 2_500.),
                    draws.real(0., 500.),
                ]
            };
            let income = draws.real(0., 4_000.);
            let (lots_before, withheld_before) = (l.lot_counts(), l.pretax_withdrawal_tax);
            let parts_before = parts(&l);
            let level = draws.real(0.8, 1.25);
            l.trade(month, level, target, spending, income).unwrap();
            exits += usize::from(parts(&l) < parts_before);
            months += 1;
            called += usize::from(l.rule_month.called);
            refused += usize::from(l.rule_month.refusal.is_some());
            traded += usize::from(l.lot_counts() != lots_before || l.rule_month.fee > 0);
            withdrew += usize::from(l.pretax_withdrawal_tax > withheld_before);
            l.pay(month, income, spending[0], spending[1], spending[2])
                .unwrap();
            l.grow([draws.real(-0.08, 0.08), draws.real(-0.02, 0.02)]);
            if l.closes_tax_year(month) {
                l.close_tax_year(month, level, false);
            }
        }
    }
    let seen = format!(
        "{months} months: {called} asked, {traded} traded, {withdrew} withdrew, {refused} refused, \
         {exits} sold parts of a share"
    );
    println!("{seen}");
    assert!(
        traded > months / 4 && withdrew > 0 && called < months && exits > 5,
        "{seen}"
    );
}

/// The units the taxable lots hold in parts of a share.
fn parts(l: &Ledger) -> u64 {
    [STOCK, BOND]
        .into_iter()
        .flat_map(|k| l.ledger.held.pair[k].lot_views())
        .map(|v| (v.units[0] + v.units[1]) % (l.share_ticks[v.pool] * super::UNITS_PER_TICK))
        .sum()
}

/// An invented household for a lifetime: a taxable account of `lots` lots,
/// most of them stock in `pools` pools, the rest in the bond fund's pool, and
/// four sheltered accounts, the two plans and the two Roths each holding WORLD
/// and AGG, all of them exchanging and named in the cash order.
fn life_book(draws: &mut Draws, lots: usize, pools: usize, invest_cash: bool) -> Ledger {
    priced_life_book(draws, lots, pools, invest_cash, [1., 1.])
}

/// [`life_book`] with each sleeve's opening share price.
fn priced_life_book(
    draws: &mut Draws,
    lots: usize,
    pools: usize,
    invest_cash: bool,
    share_price_usd: [f64; 2],
) -> Ledger {
    let mut section = section("750", invest_cash);
    let names = ["taxable", "plan", "plan2", "roth", "roth2"].map(String::from);
    section.sheltered.buy_stock_order = names[1..].to_vec();
    section.sheltered.sell_stock_order = names[1..].to_vec();
    section.cash_order = names.to_vec();
    let mut positions = vec![held(0, Asset::Cash, 40_000.)];
    for account in 1..5 {
        positions.push(held(account, Asset::Stock, draws.real(150_000., 400_000.)));
        positions.push(held(account, Asset::Bond, draws.real(50_000., 150_000.)));
        positions.push(held(account, Asset::Cash, draws.real(0., 2_000.)));
    }
    // Each pool at its own price, from a third to three times the stock
    // fund's, to the hundredth of a cent, the funds the rule buys at theirs;
    // every lot whole shares, at least one.
    let prices: Vec<f64> = (0..pools)
        .map(|_| (share_price_usd[STOCK] * draws.real(0.3, 3.) * 1e4).round() / 1e4)
        .collect();
    for i in 0..lots {
        let (pool, price) = if draws.pick(6) == 0 {
            ("BONDS".to_string(), share_price_usd[BOND])
        } else {
            match draws.pick(pools as u64) {
                0 => ("STOCKS".to_string(), share_price_usd[STOCK]),
                p => (format!("POOL{p:03}"), prices[p as usize]),
            }
        };
        let value = if draws.pick(9) == 0 {
            draws.real(1., 15.)
        } else {
            draws.real(30., 4_000.)
        };
        let shares = Decimal::from((value / price).round().max(1.) as u64);
        let acquired =
            Date::from_ymd(2005 + (i % 25) as i32, 1 + draws.pick(12) as u32, 1).unwrap();
        let cost = rust_decimal::prelude::ToPrimitive::to_f64(&shares).unwrap()
            * price
            * draws.real(0.5, 1.6);
        positions.push(lot_of(
            &pool,
            shares,
            price,
            cost,
            cost * draws.real(0.85, 1.15),
            acquired,
        ));
    }
    let mut o = opening_at(share_price_usd, positions);
    o.accounts = vec![
        Treatment::Taxable,
        Treatment::Pretax,
        Treatment::Pretax,
        Treatment::Roth,
        Treatment::Roth,
    ];
    o.account_names = names.to_vec();
    let funds = Some(["WORLD".to_string(), "AGG".to_string()]);
    o.account_funds = vec![None, funds.clone(), funds.clone(), funds.clone(), funds];
    o.account_plans = vec![
        None,
        Some(Plan::Governmental),
        Some(Plan::Governmental),
        None,
        None,
    ];
    o.dates_of_birth = [
        Date::from_ymd(1995, 3, 1).unwrap(),
        Date::from_ymd(1996, 3, 1).unwrap(),
    ];
    let rules = Rules {
        stock_payout_yield: 0.018,
        bond_payout_yield: 0.031,
        cash_interest: 0.012,
        inflation: 0.021,
        ..rules_with(section)
    };
    household(&o, &rules).unwrap()
}

/// The month's windowed basket, as the order asks for it, is the one the full
/// list gives.
fn check_month(l: &Ledger, month: usize, spending: [f64; 3], income: f64, checked: &mut Checked) {
    let needed = l.cash_needed(month, spending, income);
    let review = l.reviews(month);
    let price_level = Decimal::from_i128_with_scale(i128::from(l.level()), 12);
    let section = l.rules.rebalancing_rule.clone();
    let cash = Decimal::from_i128_with_scale(
        i128::from(l.ledger.state.cash.accounts[l.terms.taxable].cash),
        2,
    );
    let at_level = section.clone().at_price_level(price_level).unwrap();
    if rule::idle(&at_level, cash, needed, l.sheltered_cash(), review) {
        return;
    }
    let target = d("0.6");
    let household =
        |facts: Facts| facts.household(section.clone(), price_level, target, needed, review);
    let full = l
        .rule_facts(month, 1., &l.stated, Offer::ALL, &mut [None, None])
        .map(household)
        .and_then(|(h, _)| {
            let request = rule::Request::single_company(h)?;
            let held = !rule::lots_held_back(&request)?.is_empty();
            Ok((rule::answer(request)?.basket()?, held))
        });
    let raise = f64::try_from(needed + at_level.min_cash_reserve - cash).unwrap();
    let (windowed, how) = decided(l.propose_month(month, 1., raise, household));
    let held = full.as_ref().is_ok_and(|(_, held)| *held);
    assert_eq!(
        full.map(|(basket, _)| basket),
        windowed,
        "month {month}: {how:?}"
    );
    checked.months += 1;
    checked.held_windowed += usize::from(held && !how.fallback);
}

#[test]
fn a_lifes_windowed_baskets_are_the_full_lists() {
    // Invented lives of 400 months on a book of 600 lots in 60 pools, with
    // spare cash invested and not: each month the rule is asked, the windowed
    // basket is the full list's, including months whose windows the gate
    // held lots back from.
    let mut seen = vec![];
    for (life, invest_cash) in (0..4).flat_map(|life| [(life, false), (life, true)]) {
        let mut l = life_book(&mut Draws(0x11FE_0601 + life), 600, 60, invest_cash);
        // The Roths are in neither order, so each review, and with spare cash
        // invested each call, buys their funds with their cash, and a loss on
        // any pool lists both their funds: a sale of a lot the books would
        // record at a loss is held back beside that purchase.
        let pools = l.pool_names.clone();
        let section = &mut l.rules.rebalancing_rule;
        // A narrow band, so most reviews trade.
        section.band = serde_json::from_value(serde_json::json!({
            "lower_trigger": "0.59", "lower_destination": "0.595",
            "upper_destination": "0.605", "upper_trigger": "0.61"}))
        .unwrap();
        section.sheltered.buy_stock_order = vec!["plan".into(), "plan2".into()];
        section.sheltered.sell_stock_order = section.sheltered.buy_stock_order.clone();
        section.replacements = pools
            .into_iter()
            .map(|pool| (pool, ["WORLD".to_string(), "AGG".to_string()].into()))
            .collect();
        let mut checked = Checked::default();
        live_checked(&mut l, 0x11FE_5EE1 + life, 400, Some(&mut checked));
        seen.push(checked);
    }
    println!("{seen:?}");
    assert!(seen.iter().all(|c| c.months > 10), "{seen:?}");
    let held: usize = seen.iter().map(|c| c.held_windowed).sum();
    assert!(held > 5, "{seen:?}");
}

/// A lifetime of `months` months on `l`: each month's order and payment,
/// then a month's returns and, in December, the tax year's close. Returns the
/// seconds taken.
fn live(l: &mut Ledger, seed: u64, months: usize) -> f64 {
    live_checked(l, seed, months, None)
}

/// What a life's check of its windows saw: months decided, months whose
/// basket the gate refused a basket before, and of those, months whose window
/// stood without every lot; and months whose window stood without every lot
/// while the gate held lots back as the books would record their sales.
#[derive(Debug, Default)]
struct Checked {
    months: usize,
    held_windowed: usize,
}

/// [`live`], and with `check` each month the rule is asked, before it
/// trades: the windowed basket is the full list's.
fn live_checked(l: &mut Ledger, seed: u64, months: usize, mut check: Option<&mut Checked>) -> f64 {
    let mut draws = Draws(seed);
    let start = std::time::Instant::now();
    for month in 0..months {
        let spending = [
            draws.real(4_000., 6_500.),
            draws.real(0., 2_500.),
            draws.real(0., 600.),
        ];
        let income = if month < 300 {
            draws.real(7_000., 10_000.)
        } else {
            draws.real(1_500., 3_500.)
        };
        if let Some(checked) = check.as_deref_mut() {
            check_month(l, month, spending, income, checked);
        }
        l.trade(month, 1., 0.6, spending, income).unwrap();
        l.pay(month, income, spending[0], spending[1], spending[2])
            .unwrap();
        l.grow([draws.real(-0.05, 0.065), draws.real(-0.012, 0.016)]);
        if l.closes_tax_year(month) {
            l.close_tax_year(month, 1., false);
        }
    }
    start.elapsed().as_secs_f64()
}

#[test]
#[ignore = "a timing, run on its own"]
fn timing_of_a_life_on_a_book_of_three_thousand_lots() {
    let months = 792;
    for invest_cash in [false, true] {
        let mut l = life_book(&mut Draws(0x11FE_0003), 3_000, 270, invest_cash);
        let secs = live(&mut l, 0x11FE_5EED, months);
        println!(
            "invest_cash {invest_cash}: {secs:.2} s a life of {months} months, \
             {} lots at the end",
            l.lot_counts().iter().sum::<usize>(),
        );
    }
}

/// A household shaped like a real one: 2,800 taxable lots, all but five of
/// stock in 270 pools at prices from 8 to 400 dollars, lots worth 15 to 1,500
/// dollars with many small, one in seven with a part of a share and one in
/// twenty under a share; five bond lots of the bond fund; four sheltered
/// accounts; a narrow band. With `all_exchange` every sheltered account
/// exchanges and a month's cash is raised from dozens of stock lots; without,
/// only a small plan does and a review's band trade takes hundreds.
fn shaped_book(draws: &mut Draws, invest_cash: bool, all_exchange: bool) -> Ledger {
    let share_price_usd = [110., 70.];
    let mut section = section("750", invest_cash);
    let names = ["taxable", "plan", "plan2", "roth", "roth2"].map(String::from);
    let exchanging = if all_exchange {
        names[1..].to_vec()
    } else {
        vec![names[1].clone()]
    };
    section.sheltered.buy_stock_order = exchanging.clone();
    section.sheltered.sell_stock_order = exchanging;
    section.cash_order = names.to_vec();
    section.band = serde_json::from_value(serde_json::json!({
        "lower_trigger": "0.58", "lower_destination": "0.59",
        "upper_destination": "0.61", "upper_trigger": "0.62"}))
    .unwrap();
    let mut positions = vec![held(0, Asset::Cash, 20_000.)];
    for account in 1..5 {
        let scale = if account == 1 && !all_exchange {
            0.15
        } else {
            1.
        };
        positions.push(held(
            account,
            Asset::Stock,
            scale * draws.real(100_000., 250_000.),
        ));
        positions.push(held(
            account,
            Asset::Bond,
            scale * draws.real(40_000., 100_000.),
        ));
        positions.push(held(account, Asset::Cash, draws.real(0., 2_000.)));
    }
    let pools = 270;
    let prices: Vec<f64> = (0..pools)
        .map(|_| (draws.real(8., 400.) * 1e4).round() / 1e4)
        .collect();
    for i in 0..2_800i32 {
        let (pool, price) = if i < 5 {
            ("BONDS".to_string(), share_price_usd[BOND])
        } else {
            match draws.pick(pools as u64) {
                0 => ("STOCKS".to_string(), share_price_usd[STOCK]),
                p => (format!("POOL{p:03}"), prices[p as usize]),
            }
        };
        let u = draws.real(0., 1.);
        let value = if i < 5 {
            draws.real(300., 900.)
        } else {
            15. * 100f64.powf(u * u)
        };
        let shares = match draws.pick(20) {
            0 => Decimal::new(draws.pick(9_999) as i64 + 1, 4),
            1..=3 => Decimal::from_f64_retain(value / price)
                .unwrap()
                .round_dp(4)
                .max(d("0.0001")),
            _ => Decimal::from((value / price).round().max(1.) as u64),
        };
        let acquired = Date::from_ymd(2005 + i % 25, 1 + draws.pick(12) as u32, 1).unwrap();
        let cost = rust_decimal::prelude::ToPrimitive::to_f64(&shares).unwrap()
            * price
            * draws.real(0.5, 1.6);
        let canadian = cost * draws.real(0.85, 1.15);
        positions.push(lot_of(&pool, shares, price, cost, canadian, acquired));
    }
    let mut o = opening_at(share_price_usd, positions);
    o.accounts = vec![
        Treatment::Taxable,
        Treatment::Pretax,
        Treatment::Pretax,
        Treatment::Roth,
        Treatment::Roth,
    ];
    o.account_names = names.to_vec();
    let funds = Some(["WORLD".to_string(), "AGG".to_string()]);
    o.account_funds = vec![None, funds.clone(), funds.clone(), funds.clone(), funds];
    o.account_plans = vec![
        None,
        Some(Plan::Governmental),
        Some(Plan::Governmental),
        None,
        None,
    ];
    o.dates_of_birth = [
        Date::from_ymd(1960, 3, 1).unwrap(),
        Date::from_ymd(1961, 3, 1).unwrap(),
    ];
    let rules = Rules {
        stock_payout_yield: 0.018,
        bond_payout_yield: 0.031,
        cash_interest: 0.012,
        inflation: 0.021,
        ..rules_with(section)
    };
    household(&o, &rules).unwrap()
}

/// What a retired household's months need: spending, and a smaller income.
fn retired_month(draws: &mut Draws) -> ([f64; 3], f64) {
    let spending = [
        draws.real(5_000., 9_000.),
        draws.real(0., 3_000.),
        draws.real(0., 1_000.),
    ];
    (spending, draws.real(1_000., 2_000.))
}

/// A month's windowed basket, how its windows went, and the full list's.
type Decided = (
    Result<Basket, String>,
    Windowing,
    Option<Result<Basket, String>>,
);

/// The month's rule decision on `l` as the order asks for it, and the full
/// list's when `full`; `None` when the rule is not asked.
fn month_decision(
    l: &Ledger,
    month: usize,
    spending: [f64; 3],
    income: f64,
    full: bool,
) -> Option<Decided> {
    let needed = l.cash_needed(month, spending, income);
    let review = l.reviews(month);
    let price_level = Decimal::from_i128_with_scale(i128::from(l.level()), 12);
    let section = l.rules.rebalancing_rule.clone();
    let cash = Decimal::from_i128_with_scale(
        i128::from(l.ledger.state.cash.accounts[l.terms.taxable].cash),
        2,
    );
    let at_level = section.clone().at_price_level(price_level).unwrap();
    if rule::idle(&at_level, cash, needed, l.sheltered_cash(), review) {
        return None;
    }
    let household =
        |facts: Facts| facts.household(section.clone(), price_level, d("0.6"), needed, review);
    let raise = f64::try_from(needed + at_level.min_cash_reserve - cash).unwrap();
    let (windowed, how) = decided(l.propose_month(month, 1., raise, household));
    let full = full.then(|| {
        l.rule_facts(month, 1., &l.stated, Offer::ALL, &mut [None, None])
            .map(household)
            .and_then(|(h, _)| rule::propose(rule::Request::single_company(h)?))
    });
    Some((windowed, how, full))
}

/// A retired household's `months` on `l`, the rule's way, timed; with `each`
/// called before each month the rule is asked.
fn live_retired(
    l: &mut Ledger,
    seed: u64,
    months: usize,
    mut each: impl FnMut(&mut Ledger, usize, [f64; 3], f64),
) -> f64 {
    let mut draws = Draws(seed);
    let mut secs = 0.;
    for month in 0..months {
        let (spending, income) = retired_month(&mut draws);
        each(l, month, spending, income);
        let start = std::time::Instant::now();
        l.trade(month, 1., 0.6, spending, income).unwrap();
        l.pay(month, income, spending[0], spending[1], spending[2])
            .unwrap();
        l.grow([draws.real(-0.05, 0.065), draws.real(-0.012, 0.016)]);
        if l.closes_tax_year(month) {
            l.close_tax_year(month, 1., false);
        }
        secs += start.elapsed().as_secs_f64();
    }
    secs
}

#[test]
fn a_real_shaped_lifes_windowed_baskets_are_the_full_lists() {
    // Two years of each real-shaped household: every month the rule is asked,
    // the windowed basket is the full list's, mostly at the first request,
    // full exits included: those are of small pools, so each life is also
    // lived with no least order.
    let (mut months, mut requests, mut fallbacks, mut sold) = (0, 0, 0, 0);
    let mut exits = 0;
    // No month's basket was refused, the last month's included.
    let traded = |l: &Ledger| assert!(l.rule_month.refusal.is_none(), "{:?}", l.rule_month);
    let lives = [
        (true, "350"),
        (false, "350"),
        (true, "0"),
        (false, "0"),
        // The band often needs less than an order: it sells of one other pool.
        (false, "5000"),
    ];
    for (all_exchange, least) in lives {
        let mut l = shaped_book(&mut Draws(0x5A9E_0001), true, all_exchange);
        l.rules.rebalancing_rule.min_order_usd = d(least);
        live_retired(&mut l, 0x5A9E_5EED, 24, |l, month, spending, income| {
            traded(l);
            if let Some((windowed, how, full)) = month_decision(l, month, spending, income, true) {
                assert_eq!(full.unwrap(), windowed, "month {month}: {how:?}");
                months += 1;
                requests += how.calls;
                fallbacks += u32::from(how.fallback);
                let sales = windowed.map_or(vec![], |b| b.sells);
                sold += sales.len();
                if !how.fallback {
                    exits += sales
                        .iter()
                        .filter(|s| s.shares.fract() != Decimal::ZERO)
                        .count();
                }
            }
        });
        traded(&l);
    }
    let seen = format!(
        "{months} months, {requests} requests, {fallbacks} fallbacks, {sold} sales, \
         {exits} parts of a share sold in a window"
    );
    println!("{seen}");
    assert!(
        months > 40 && sold > 1_000 && exits > 20 && f64::from(requests) < 1.3 * f64::from(months),
        "{seen}"
    );
}

#[test]
#[ignore = "a timing, run on its own"]
fn timing_of_a_real_shaped_life() {
    // Ten years of each real-shaped household: the life's time, the lots a called month, and where a
    // request's time goes. Spare cash is invested never, only in a review
    // (the section's `invest_cash` set in the review months alone), or on
    // every call.
    use std::time::Instant;
    let months = 120;
    let ways = [
        (true, "never", false, false),
        (true, "at reviews", true, true),
        (true, "every call", true, false),
        (false, "never", false, false),
        (false, "at reviews", true, true),
        (false, "every call", true, false),
    ];
    for (all_exchange, way, invest_cash, at_reviews) in ways {
        let toggle = |l: &mut Ledger, month: usize| {
            if at_reviews {
                l.rules.rebalancing_rule.invest_cash = l.reviews(month);
            }
        };
        let book = shaped_book(&mut Draws(0x5A9E_0001), invest_cash, all_exchange);
        let mut l = book.clone();
        let secs = live_retired(&mut l, 0x5A9E_5EED, months, |l, month, _, _| {
            toggle(l, month)
        });
        println!(
            "all exchange {all_exchange}, invest {way}: {:.1} ms a life, \
             lots {:?} at the end",
            1e3 * secs,
            l.lot_counts(),
        );
        // Each called month's last request again, in parts.
        let (mut parts, mut offered, mut called) = ([0.; 3], [0usize; 2], 0);
        let mut l = book;
        live_retired(&mut l, 0x5A9E_5EED, months, |l, month, spending, income| {
            toggle(l, month);
            let needed = l.cash_needed(month, spending, income);
            let review = l.reviews(month);
            let section = l.rules.rebalancing_rule.clone();
            let price_level = Decimal::from_i128_with_scale(i128::from(l.level()), 12);
            let cash = Decimal::from_i128_with_scale(
                i128::from(l.ledger.state.cash.accounts[l.terms.taxable].cash),
                2,
            );
            let at_level = section.clone().at_price_level(price_level).unwrap();
            if rule::idle(&at_level, cash, needed, l.sheltered_cash(), review) {
                return;
            }
            let raise = f64::try_from(needed + at_level.min_cash_reserve - cash).unwrap();
            let household = |facts: Facts| {
                facts.household(section.clone(), price_level, d("0.6"), needed, review)
            };
            // The offer of the month's last request.
            let last = std::cell::Cell::new(Offer::ALL);
            let _ = l.propose_month(month, 1., raise, |facts| {
                last.set(Offer([false, true].map(|bond| {
                    Some(facts.lots.iter().filter(|lot| lot.bond == bond).count())
                })));
                household(facts)
            });
            let offer = last.get();
            let start = Instant::now();
            let facts = l
                .rule_facts(month, 1., &l.stated, offer, &mut [None, None])
                .unwrap();
            for lot in &facts.lots {
                offered[usize::from(lot.bond)] += 1;
            }
            let (household, _) = household(facts);
            let built = Instant::now();
            let request = rule::Request::single_company(household).unwrap();
            let asked = Instant::now();
            let _ = rule::answer(request);
            let done = Instant::now();
            parts[0] += (built - start).as_secs_f64();
            parts[1] += (asked - built).as_secs_f64();
            parts[2] += (done - asked).as_secs_f64();
            called += 1;
        });
        let n = f64::from(called.max(1));
        println!(
            "  a request, ms: facts {:.3}, request {:.3}, rule {:.3}; {:.0} stock and {:.1} bond \
             lots offered",
            1e3 * parts[0] / n,
            1e3 * parts[1] / n,
            1e3 * parts[2] / n,
            offered[0] as f64 / n,
            offered[1] as f64 / n,
        );
    }
}

#[test]
#[ignore = "a timing, run on its own"]
fn timing_on_a_book_of_three_thousand_lots() {
    use std::time::Instant;
    let mut draws = Draws(0x7135_0003);
    let l = many_lots(&mut draws, 3_000, &rules_with(section("750", false)));
    let price_level = Decimal::ONE;
    let runs = 20;
    for (review, needed) in [(true, Decimal::ZERO), (false, Decimal::from(9_000))] {
        let ask = |offer: Offer, sorted: &mut Sorted| {
            let facts = l.rule_facts(2, 1., &l.stated, offer, sorted)?;
            Ok::<_, String>(facts.household(
                section("750", false),
                price_level,
                d("0.6"),
                needed,
                review,
            ))
        };
        let start = Instant::now();
        let mut how = Windowing::default();
        let raise = f64::try_from(needed).unwrap();
        for _ in 0..runs {
            how = l
                .propose_month(2, 1., raise, |facts| {
                    facts.household(section("750", false), price_level, d("0.6"), needed, review)
                })
                .unwrap()
                .1;
        }
        let window = start.elapsed().as_secs_f64() * 1e3 / f64::from(runs);
        let start = Instant::now();
        for _ in 0..runs {
            let (household, _) = ask(Offer::ALL, &mut [None, None]).unwrap();
            rule::answer(rule::Request::single_company(household).unwrap()).unwrap();
        }
        let all = start.elapsed().as_secs_f64() * 1e3 / f64::from(runs);
        println!(
            "review {review}: window {window:.2} ms ({how:?}), all lots {all:.2} ms a month's decision"
        );
    }
}

/// What a life's trades did, in real dollars: the gains each step realized in
/// US dollars, the cash raises by sleeve and side of the target, purchases,
/// sales of lots bought within the year, and reviews that sold stock.
#[derive(Debug, Default)]
struct Behaviour {
    review_months_selling_stock: u32,
    review_stock_sold: f64,
    review_gain: f64,
    review_loss: f64,
    bonds_raised_since_review_before_stock_sale: f64,
    cash_months: u32,
    cash_months_above_target: u32,
    cash_bonds_sold: f64,
    cash_stock_sold: f64,
    cash_stock_months_above_target: u32,
    cash_stock_months_below_target: u32,
    cash_gain: f64,
    cash_loss: f64,
    purchase_months: u32,
    stock_bought: f64,
    bonds_bought: f64,
    young_lots_sold: u32,
    young_sold: f64,
    young_gain: f64,
    sold_within_3_months_of_purchase: u32,
    short_term_net: f64,
    mean_drift: f64,
    end_stock_share: f64,
    end_total: f64,
}

/// The gains and losses, in real dollars, of the sale rows a step added.
fn rows_since(l: &Ledger, before: [[usize; 2]; 2]) -> (f64, f64) {
    let (mut gain, mut loss) = (0., 0.);
    for (owner, terms) in l.ledger.state.tallies.rows.iter().enumerate() {
        for row in terms
            .iter()
            .enumerate()
            .flat_map(|(term, rows)| &rows[before[owner][term]..])
        {
            let us = l.real(row[0]);
            if us > 0. {
                gain += us;
            } else {
                loss += us;
            }
        }
    }
    (gain, loss)
}

/// One life of `months` by the rule, tallied.
fn behave(l: &mut Ledger, seed: u64, months: usize) -> Behaviour {
    use rust_decimal::prelude::ToPrimitive;
    use std::collections::BTreeMap;
    let mut b = Behaviour::default();
    let mut draws = Draws(seed);
    let (mut bonds_raised, mut last_purchase) = (0., None::<usize>);
    for month in 0..months {
        let spending = [
            draws.real(4_000., 6_500.),
            draws.real(0., 2_500.),
            draws.real(0., 600.),
        ];
        let income = if month < 300 {
            draws.real(7_000., 10_000.)
        } else {
            draws.real(1_500., 3_500.)
        };
        let short = |l: &Ledger| {
            l.ledger
                .state
                .tallies
                .gains
                .iter()
                .map(|g| g[0])
                .sum::<i64>()
        };
        let short_before = short(l);
        let review = l.reviews(month);
        {
            let above = l.stock_share() > 0.6;
            let level = l.price_level;
            let needed = l.cash_needed(month, spending, income);
            let price_level = Decimal::from_i128_with_scale(i128::from(l.level()), 12);
            let section = l.rules.rebalancing_rule.clone();
            let acquired = std::cell::RefCell::new(BTreeMap::new());
            let (basket, _) = decided(l.propose_month(month, 1., 0., |facts| {
                for lot in &facts.lots {
                    acquired
                        .borrow_mut()
                        .insert(lot.lot, (lot.acquired, lot.bond));
                }
                facts.household(section.clone(), price_level, d("0.6"), needed, review)
            }));
            let acquired = acquired.into_inner();
            let today = l.date(month);
            let today = NaiveDate::from_ymd_opt(today.year(), today.month(), today.day()).unwrap();
            let real = |usd: Decimal| usd.to_f64().unwrap() / level;
            if let Ok(basket) = &basket {
                let (mut cash_bonds, mut cash_stock, mut band_stock) = (0., 0., 0.);
                let (mut band_gain, mut band_loss) = (0., 0.);
                for sale in &basket.sells {
                    let (day, bond) = acquired[&sale.lot];
                    let value = real(sale.value_usd);
                    let gain = real(sale.gain_usd);
                    if sale.reason == rule::Reason::Cash {
                        if gain > 0. {
                            b.cash_gain += gain;
                        } else {
                            b.cash_loss += gain;
                        }
                    }
                    match (sale.reason, bond) {
                        (rule::Reason::Cash, true) => cash_bonds += value,
                        (rule::Reason::Cash, false) => cash_stock += value,
                        (_, false) => {
                            band_stock += value;
                            if gain > 0. {
                                band_gain += gain;
                            } else {
                                band_loss += gain;
                            }
                        }
                        _ => {}
                    }
                    if (today - day).num_days() <= 365 {
                        b.young_lots_sold += 1;
                        b.young_sold += value;
                        b.young_gain += gain;
                    }
                }
                if cash_bonds + cash_stock > 0. {
                    b.cash_months += 1;
                    b.cash_months_above_target += u32::from(above);
                    b.cash_bonds_sold += cash_bonds;
                    b.cash_stock_sold += cash_stock;
                    if cash_stock > 0. {
                        let facts = l
                            .rule_facts(month, 1., &l.stated, Offer::ALL, &mut [None, None])
                            .unwrap();
                        let bonds: Vec<usize> = facts
                            .lots
                            .iter()
                            .filter(|lot| lot.bond)
                            .map(|lot| lot.lot)
                            .collect();
                        let losses = facts
                            .lots
                            .iter()
                            .filter(|lot| lot.bond && lot.quantity * lot.price_usd < lot.basis_usd)
                            .count();
                        let taxable_bonds = facts.taxable_usd[BOND];
                        let (household, _) =
                            facts.household(section.clone(), price_level, d("0.6"), needed, review);
                        let request = rule::Request::single_company(household).unwrap();
                        let held = rule::lots_held_back(&request).unwrap();
                        let full = rule::answer(request).and_then(Answer::basket).unwrap();
                        let held_bonds = bonds.iter().filter(|lot| held.contains(lot)).count();
                        println!(
                            "month {month} review {review}: stock sold for cash {cash_stock:.0}, bonds sold {cash_bonds:.0}, \
                             {} bond lots ({losses} at a loss, {held_bonds} held back), taxable bonds {taxable_bonds}, \
                             bought {:?}, exhausted {:?}",
                            bonds.len(),
                            full.buys
                                .iter()
                                .map(|buy| (&buy.symbol, buy.mark_value_usd))
                                .collect::<Vec<_>>(),
                            full.exhausted,
                        );
                        b.cash_stock_months_above_target += u32::from(above);
                        b.cash_stock_months_below_target += u32::from(!above);
                    }
                    if last_purchase.is_some_and(|m| month - m <= 3) {
                        b.sold_within_3_months_of_purchase += 1;
                    }
                }
                bonds_raised += cash_bonds;
                if review && band_stock > 0. {
                    b.review_months_selling_stock += 1;
                    b.review_stock_sold += band_stock;
                    b.review_gain += band_gain;
                    b.review_loss += band_loss;
                    b.bonds_raised_since_review_before_stock_sale += bonds_raised;
                }
                if review {
                    bonds_raised = 0.;
                }
                for buy in &basket.buys {
                    let value = real(buy.mark_value_usd);
                    if buy.symbol == section.stock_fund {
                        b.stock_bought += value;
                    } else {
                        b.bonds_bought += value;
                    }
                }
                if !basket.buys.is_empty() {
                    b.purchase_months += 1;
                    last_purchase = Some(month);
                }
            }
            l.trade(month, 1., 0.6, spending, income).unwrap();
            assert!(l.rule_month.refusal.is_none(), "{:?}", l.rule_month);
            l.pay(month, income, spending[0], spending[1], spending[2])
                .unwrap();
        }
        b.short_term_net += l.real(short(l) - short_before);
        b.mean_drift += (l.stock_share() - 0.6).abs() / months as f64;
        l.grow([draws.real(-0.05, 0.065), draws.real(-0.012, 0.016)]);
        if l.closes_tax_year(month) {
            l.close_tax_year(month, 1., false);
        }
    }
    b.end_stock_share = l.stock_share();
    b.end_total = l.total();
    b
}

#[test]
#[ignore = "an analysis, run on its own"]
fn what_the_rule_does_over_invented_lives() {
    // Three invented lives of 792 months on a book of 1,000 lots in 100
    // pools, spare cash invested and not. It prints, for each month the rule
    // raises cash by selling stock, why its bonds did not.
    for invest_cash in [false, true] {
        let mut total = vec![];
        for seed in 0..3u64 {
            let mut l = life_book(&mut Draws(0x11FE_0003 + seed), 1_000, 100, invest_cash);
            total.push(behave(&mut l, 0x11FE_5EED + seed, 792));
        }
        println!("invest_cash {invest_cash}:");
        for b in &total {
            println!("  {b:?}");
        }
    }
}

/// How a life's month is run in the cash-drag analysis.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Month {
    /// The rule's month.
    Switch,
    /// The rule's month, with spare cash invested only in a review: the
    /// section's `invest_cash` is set in the review months and cleared in the
    /// others.
    SwitchAtReviews,
}

/// The real taxable value in lots of less than one share, their number, and
/// the real value of the part of a share every lot holds beyond its whole
/// shares.
fn small_lots(l: &Ledger) -> (f64, usize, f64) {
    let quotes = l.quotes();
    let (mut value, mut count, mut fractions) = (0., 0, 0.);
    for k in [STOCK, BOND] {
        for v in l.ledger.held.pair[k].lot_views() {
            let units = v.units[0] + v.units[1];
            let share = l.share_ticks[v.pool] * super::UNITS_PER_TICK;
            let part = units % share;
            fractions += l.real(worth(part, quotes[k]).unwrap() as i64);
            if units < share {
                value += l.real(worth(units, quotes[k]).unwrap() as i64);
                count += 1;
            }
        }
    }
    (value, count, fractions)
}

/// One life's months on `l`, run the `way` given: each account's real stock,
/// bonds and cash at each year's end, the taxable and sheltered cash at each
/// month's end, the month's real returns, the fees, taxes and withholding at
/// the end, the real gains and losses realized and the real tax on gains and
/// in all, the real spending asked and not paid, and at each year's end the
/// real taxable value in lots of less than a share and their number.
struct Lived {
    gains: [f64; 2],
    taxes: [f64; 2],
    missed: f64,
    small: Vec<(f64, usize, f64)>,
    seconds: f64,
    /// The months the rule was asked in.
    called: u32,
    /// After each review's trade: the taxable cash, and whether a fund was
    /// barred.
    reviewed: Vec<(f64, bool)>,
    shares: Vec<f64>,
    years: Vec<Vec<[f64; 3]>>,
    cash: Vec<[f64; 2]>,
    returns: Vec<[f64; 2]>,
    totals: Vec<f64>,
    costs: [f64; 3],
}

fn live_way(l: &mut Ledger, seed: u64, months: usize, way: Month) -> Lived {
    let mut draws = Draws(seed);
    let start = std::time::Instant::now();
    let (mut years, mut cash, mut returns, mut totals) = (vec![], vec![], vec![], vec![]);
    let (mut reviewed, mut shares) = (vec![], vec![]);
    let (mut gains, mut taxes, mut missed, mut small) = ([0.; 2], [0.; 2], 0., vec![]);
    let mut called = 0;
    let accounts = l.ledger.state.cash.accounts.len();
    for month in 0..months {
        let rows_before = l
            .ledger
            .state
            .tallies
            .rows
            .each_ref()
            .map(|terms| terms.each_ref().map(Vec::len));
        let spending = [
            draws.real(3_500., 5_000.),
            draws.real(0., 1_500.),
            draws.real(0., 400.),
        ];
        // Wages above spending for 30 years, then a pension below it.
        let income = if month < 360 {
            draws.real(7_000., 9_000.)
        } else {
            draws.real(1_500., 2_500.)
        };
        let review = l.reviews(month);
        let unpaid = match way {
            Month::Switch | Month::SwitchAtReviews => {
                if matches!(way, Month::SwitchAtReviews) {
                    l.rules.rebalancing_rule.invest_cash = review;
                }
                l.trade(month, 1., 0.6, spending, income).unwrap();
                assert!(l.rule_month.refusal.is_none(), "{:?}", l.rule_month);
                if review {
                    reviewed.push((l.row(l.terms.taxable)[2], l.rule_month.barred > 0));
                }
                called += u32::from(l.rule_month.called);
                l.pay(month, income, spending[0], spending[1], spending[2])
                    .unwrap();
                l.rule_month.unpaid
            }
        };
        missed += l.real(unpaid as i64);
        let (gain, loss) = rows_since(l, rows_before);
        gains[0] += gain;
        gains[1] += loss;
        let r = [draws.real(-0.035, 0.045), draws.real(-0.008, 0.012)];
        l.grow(r);
        returns.push(r);
        if l.closes_tax_year(month) {
            let before = [l.realized_gain_tax, l.assessed_tax];
            l.close_tax_year(month, 1., false);
            taxes[0] += (l.realized_gain_tax - before[0]) / l.price_level;
            taxes[1] += (l.assessed_tax - before[1]) / l.price_level;
        }
        let rows: Vec<[f64; 3]> = (0..accounts).map(|a| l.row(a)).collect();
        cash.push([
            rows[l.terms.taxable][2],
            (0..accounts)
                .filter(|a| *a != l.terms.taxable)
                .map(|a| rows[a][2])
                .sum(),
        ]);
        totals.push(l.total());
        shares.push(l.stock_share());
        if month % 12 == 11 {
            years.push(rows);
            small.push(small_lots(l));
        }
    }
    Lived {
        gains,
        taxes,
        missed,
        small,
        seconds: start.elapsed().as_secs_f64(),
        called,
        reviewed,
        shares,
        years,
        cash,
        returns,
        totals,
        costs: [l.trading_costs, l.assessed_tax, l.pretax_withdrawal_tax],
    }
}

#[test]
#[ignore = "an analysis, run on its own"]
fn investing_every_call_against_at_reviews() {
    let every = ["plan", "plan2", "roth", "roth2"];
    println!("Only the two pretax plans named in the orders; no pool related to a fund:");
    cash_drag(&every[..2], false, false);
    println!("The same, with each stock pool related to WORLD and the bond pool to AGG:");
    cash_drag(&every[..2], true, false);
}

fn cash_drag(named: &[&str], related: bool, per_account: bool) {
    // Invented lives of 60 years with payouts on, wages above spending for
    // 30 years, then retirement: the rule's month with spare cash invested on
    // every call, at reviews only, or never. Prints each way's mean wealth and
    // cash by year and per account, its gains and taxes, the spending it
    // missed and what its lots hold in parts of a share, and how much of each
    // way's wealth gap to investing every call the cash it holds beyond that
    // way's explains at the bond return. With `related`, each stock pool is related to the
    // sheltered accounts' stock fund and the bond pool to their bond fund, so
    // a sheltered purchase holds back a taxable loss beside it.
    let months = 720;
    let lives = 6u64;
    let ways = [
        ("switch, invest every call", Month::Switch, true),
        ("switch, invest at reviews", Month::SwitchAtReviews, true),
        ("switch, never invest", Month::Switch, false),
    ];
    let mut all: Vec<Vec<Lived>> = vec![];
    for (_, way, invest_cash) in ways {
        let mut lived = vec![];
        for life in 0..lives {
            let mut l = priced_life_book(
                &mut Draws(0xCA5D_0000 + life),
                300,
                30,
                invest_cash,
                [110., 70.],
            );
            let orders = &mut l.rules.rebalancing_rule.sheltered;
            orders.buy_stock_order = named.iter().map(|n| n.to_string()).collect();
            orders.sell_stock_order = orders.buy_stock_order.clone();
            if related {
                let pools = l.pool_names.clone();
                l.rules.rebalancing_rule.replacements = pools
                    .into_iter()
                    .map(|pool| {
                        let fund = if pool == "BONDS" { "AGG" } else { "WORLD" };
                        (pool, [fund.to_string()].into())
                    })
                    .collect();
            }
            lived.push(live_way(&mut l, 0xCA5D_5EED + life, months, way));
        }
        all.push(lived);
    }
    let n = lives as f64;
    let mean = |w: usize, f: &dyn Fn(&Lived) -> f64| all[w].iter().map(f).sum::<f64>() / n;
    let cash_real = (1. + 0.012 / 12.) / (1.021f64).powf(1. / 12.) - 1.;
    for (w, (name, ..)) in ways.iter().enumerate() {
        let avg_cash = |k: usize| {
            mean(w, &|l: &Lived| {
                l.cash.iter().map(|c| c[k]).sum::<f64>() / months as f64
            })
        };
        println!(
            "{name}: mean taxable cash {:.0}, sheltered cash {:.0}; fees {:.0}, tax {:.0}, withheld {:.0}",
            avg_cash(0),
            avg_cash(1),
            mean(w, &|l: &Lived| l.costs[0]),
            mean(w, &|l: &Lived| l.costs[1]),
            mean(w, &|l: &Lived| l.costs[2]),
        );
        println!(
            "  real: gains realized {:.0}, losses {:.0}, tax on gains {:.0}, all tax {:.0}, \
             spending missed {:.0}",
            mean(w, &|l: &Lived| l.gains[0]),
            mean(w, &|l: &Lived| l.gains[1]),
            mean(w, &|l: &Lived| l.taxes[0]),
            mean(w, &|l: &Lived| l.taxes[1]),
            mean(w, &|l: &Lived| l.missed),
        );
        let mut line =
            "  taxable value in lots under a share (real, lots; parts of a share in all lots):"
                .to_string();
        for year in [10usize, 30, 60] {
            line += &format!(
                " {year}y {:.0} ({:.0}; {:.0})",
                mean(w, &|l: &Lived| l.small[year - 1].0),
                mean(w, &|l: &Lived| l.small[year - 1].1 as f64),
                mean(w, &|l: &Lived| l.small[year - 1].2),
            );
        }
        println!("{line}");
        let share = mean(w, &|l: &Lived| l.shares.iter().sum::<f64>() / months as f64);
        let reviews = mean(w, &|l: &Lived| l.reviewed.len() as f64);
        let barred = mean(w, &|l: &Lived| {
            l.reviewed.iter().filter(|r| r.1).count() as f64
        });
        let after = mean(w, &|l: &Lived| {
            l.reviewed.iter().map(|r| r.0).sum::<f64>() / l.reviewed.len().max(1) as f64
        });
        let after_barred = mean(w, &|l: &Lived| {
            let b: Vec<f64> = l.reviewed.iter().filter(|r| r.1).map(|r| r.0).collect();
            b.iter().sum::<f64>() / b.len().max(1) as f64
        });
        println!(
            "  {:.3} s a life; {months} months, {:.0} called",
            mean(w, &|l: &Lived| l.seconds),
            mean(w, &|l: &Lived| f64::from(l.called)),
        );
        println!(
            "  mean stock share {share:.4}; {reviews:.0} reviews, {barred:.1} with a fund barred; \
             taxable cash after a review {after:.0}, after a barred one {after_barred:.0}"
        );
        if w == 0 {
            continue;
        }
        // The cash this way holds beyond investing every call, carried at the
        // bond return against the cash return: what it would have earned in
        // bonds.
        println!(
            "  year: wealth gap to investing every call %, explained by extra taxable / \
             sheltered cash %"
        );
        let mut line = String::new();
        for year in [1usize, 2, 5, 10, 20, 30, 31, 40, 50, 60] {
            let end = year * 12 - 1;
            let mut gap = 0.;
            let mut explained = [0.; 2];
            for (every, this) in all[0].iter().zip(&all[w]) {
                gap += (every.totals[end] - this.totals[end]) / every.totals[end] / n;
                for (k, explained) in explained.iter_mut().enumerate() {
                    let mut drag = 0.;
                    for t in 0..=end {
                        let extra = this.cash[t][k] - every.cash[t][k];
                        let r = every.returns[t][BOND];
                        drag = drag * (1. + r) + extra * (r - cash_real);
                    }
                    *explained += drag / every.totals[end] / n;
                }
            }
            line += &format!(
                "  {year}: {:.3}% ({:.3}% + {:.3}%)",
                100. * gap,
                100. * explained[0],
                100. * explained[1]
            );
        }
        println!("{line}");
    }
    // Each account's mean real stock, bonds and cash at chosen year ends.
    if !per_account {
        return;
    }
    for year in [1usize, 5, 10, 30, 31, 45, 60] {
        println!("year {year}:");
        for (w, (name, ..)) in ways.iter().enumerate() {
            let mut row = format!("  {name:28}");
            for a in 0..5 {
                let m = |k: usize| mean(w, &|l: &Lived| l.years[year - 1][a][k]) / 1e3;
                let share = mean(w, &|l: &Lived| {
                    let [stock, bonds, cash] = l.years[year - 1][a];
                    stock / (stock + bonds + cash)
                });
                row += &format!(" | a{a} {:6.0} {:6.0} {:5.1} {share:.3}", m(0), m(1), m(2));
            }
            println!("{row}");
        }
    }
}

#[test]
fn a_review_leaves_no_cash_in_a_sheltered_account_no_order_names() {
    // An invented life of 20 years with payouts on, the two Roths in neither
    // sheltered order: their payouts collect as cash between reviews, and
    // each review reinvests all of it in their funds.
    let mut l = priced_life_book(&mut Draws(0xCA5D_0101), 200, 20, true, [110., 70.]);
    let orders = &mut l.rules.rebalancing_rule.sheltered;
    orders.buy_stock_order = vec!["plan".into(), "plan2".into()];
    orders.sell_stock_order = orders.buy_stock_order.clone();
    let mut draws = Draws(0xCA5D_5EE1);
    let (mut reviews, mut collected) = (0, 0.);
    for month in 0..240 {
        let spending = [draws.real(3_500., 5_000.), draws.real(0., 1_500.), 0.];
        let income = draws.real(7_000., 9_000.);
        let roth_cash = |l: &Ledger| l.row(3)[2] + l.row(4)[2];
        let before = roth_cash(&l);
        l.trade(month, 1., 0.6, spending, income).unwrap();
        assert!(l.rule_month.refusal.is_none(), "{:?}", l.rule_month);
        if l.reviews(month) && l.rule_month.barred == 0 {
            reviews += 1;
            collected += before;
            assert!(roth_cash(&l) < 0.01, "month {month}: {}", roth_cash(&l));
        }
        l.pay(month, income, spending[0], spending[1], spending[2])
            .unwrap();
        l.grow([draws.real(-0.035, 0.045), draws.real(-0.008, 0.012)]);
        if l.closes_tax_year(month) {
            l.close_tax_year(month, 1., false);
        }
    }
    assert!(
        reviews > 35 && collected > 10_000.,
        "{reviews} reviews, {collected}"
    );
}

/// What the books would record of the stock sleeve's lots at these places when
/// these shares of each, all of one pool, are sold as one order: whether each
/// is at a loss for an owner in US and in Canadian dollars. The places rise.
fn recorded(l: &Ledger, sold: &[(usize, Decimal)]) -> Vec<[bool; 2]> {
    let pool = l.ledger.held.pair[STOCK].index.lots[sold[0].0].pool;
    let share = Decimal::from(l.share_ticks[pool] * UNITS_PER_TICK);
    let units = |shares: Decimal| u64::try_from(shares * share).unwrap();
    let all: Decimal = sold.iter().map(|(_, shares)| shares).sum();
    let charge = l.charge().unwrap()(STOCK, pool, all).unwrap();
    let picks: Vec<Pick> = (sold.iter())
        .map(|&(place, shares)| Pick {
            place,
            units: units(shares),
            charge,
            order: units(all),
        })
        .collect();
    let fx = rate_of(l.usd_per_cad);
    let book = &l.ledger.held.pair[STOCK];
    book.losses(&picks, l.quotes()[STOCK], fx, l.date(2))
        .unwrap()
}

/// Whether some sale of each lot of the stock sleeve could lose, by place, in
/// an order of `all` shares under `fees` (`charging`).
fn could_lose(l: &Ledger, fees: [&str; 3], all: Decimal) -> Vec<[bool; 2]> {
    let [minimum, per_share, spread] =
        fees.map(|fee| u128::try_from((d(fee) * d("100000")).normalize().mantissa()).unwrap());
    let charges = Charges {
        minimum,
        per_share,
        fee_scale: 5,
        spread,
        spread_scale: 5,
        unit: 1_000_000_000,
    };
    let (needs, price) = (l.needs(1.), |pool| l.pool_price(l.quotes()[STOCK], pool));
    let asked = |lot: crate::account_ledger::holdings::LotView| {
        let price = (price(lot.pool) * d("100000000000000")).normalize();
        let share = l.share_ticks[lot.pool] * UNITS_PER_TICK;
        assert!(lot.units[0] + lot.units[1] >= share && price.scale() == 0);
        let one = Sold {
            units: charges.unit,
            worth: u128::try_from(price.mantissa()).unwrap() * u128::from(charges.unit),
        };
        let pieces = u64::try_from(all).unwrap();
        choice::could_lose(one, Some(pieces), &charges, needs(STOCK, &lot).into()).into()
    };
    l.ledger.held.pair[STOCK].lot_views().map(asked).collect()
}

/// A policy whose broker charges a commission of `each` a share and at least
/// `least` an order, and a spread of `spread` of an order's worth.
fn charging([least, each, spread]: [&str; 3]) -> Rules {
    let mut section = section("0", false);
    section.fees = serde_json::from_value(serde_json::json!({
        "min_commission": least, "commission_per_share": each,
        "spread_rate": spread, "limit_buffer": "0.004"}))
    .unwrap();
    rules_with(section)
}

#[test]
fn two_lots_sold_together_can_lose_a_cent_that_neither_loses_alone() {
    let old = Date::from_ymd(2020, 1, 1).unwrap();
    let pair = |us: [f64; 2], ca: [f64; 2], fees: [&str; 3]| {
        let lot = |k: usize| lot_of("STOCKS2", d("1"), 10., us[k], ca[k], old);
        household(&opening(vec![lot(0), lot(1)]), &charging(fees)).unwrap()
    };
    let one = d("1");
    // A pool of two shares that cost 20.01 Canadian dollars, worth 10.00 each:
    // the first takes out 10.00 of the cost and leaves 10.01 to the second.
    let free = ["0", "0", "0"];
    let l = pair([5., 5.], [10., 10.01], free);
    for place in [0, 1] {
        assert_eq!(recorded(&l, &[(place, one)]), [[false; 2]]);
    }
    assert_eq!(
        recorded(&l, &[(0, one), (1, one)]),
        [[false, false], [false, true]]
    );
    assert_eq!(could_lose(&l, free, d("2")), [[false, true]; 2]);
    // Two shares at their cost, charged four tenths of a cent each: nothing
    // when sold alone, a cent together, which one of them bears.
    let fees = ["0", "0.004", "0"];
    let l = pair([10., 10.], [5., 5.], fees);
    for place in [0, 1] {
        assert_eq!(recorded(&l, &[(place, one)]), [[false; 2]]);
    }
    let both = recorded(&l, &[(0, one), (1, one)]);
    assert_eq!(both.iter().filter(|lost| lost[0]).count(), 1);
    assert_eq!(could_lose(&l, fees, d("2")), [[true, false]; 2]);
}

#[test]
fn a_share_bears_its_part_of_the_minimum_commission_of_its_order() {
    // Two shares worth 10.00 that cost 9.40, and a commission of 1.00 an order:
    // alone a share loses 40 cents, together each gains 10.
    let old = Date::from_ymd(2020, 1, 1).unwrap();
    let lot = || lot_of("STOCKS2", d("1"), 10., 9.4, 5., old);
    let fees = ["1", "0", "0"];
    let l = household(&opening(vec![lot(), lot()]), &charging(fees)).unwrap();
    let one = d("1");
    assert_eq!(recorded(&l, &[(0, one)]), [[true, false]]);
    assert_eq!(recorded(&l, &[(0, one), (1, one)]), [[false; 2]; 2]);
    assert_eq!(could_lose(&l, fees, one), [[true, false]; 2]);
    assert_eq!(could_lose(&l, fees, d("2")), [[false; 2]; 2]);
}

#[test]
fn the_books_record_no_loss_on_lots_none_of_which_could_lose() {
    // Invented pools worth about their cost, of one owner or of two with
    // uneven parts, sold a few lots and a few shares at a time as one order.
    let old = Date::from_ymd(2020, 1, 1).unwrap();
    let mut draws = Draws(0x0B00_CE27);
    let (mut clear, mut moved, mut sales) = ([0; 2], [0; 2], 0);
    for case in 0..4_000 {
        let price = draws.real(5., 300.).round() + draws.pick(100) as f64 / 100.;
        let fx = draws.real(0.6, 2.);
        // Gains a share, in US cents, about what a sale's rounding can move.
        let most = [3., 12., 60.][draws.pick(3) as usize];
        let ones = draws.pick(2) == 0;
        let positions: Vec<Position> = (0..2 + draws.pick(39))
            .map(|_| {
                let shares = if ones || draws.pick(3) == 0 {
                    1
                } else {
                    1 + draws.pick(200)
                };
                let cost = |gain: f64, rate: f64| {
                    ((price - gain / 100.) * shares as f64 / rate * 100.).round() / 100.
                };
                let (us, ca) = (draws.real(-1., most), draws.real(-1., most));
                let shares_ = Decimal::from(shares);
                lot_of("STOCKS2", shares_, price, cost(us, 1.), cost(ca, fx), old)
            })
            .collect();
        let mut o = opening(positions);
        o.usd_per_cad = fx;
        let least = ["0", "0.03", "1.25"][draws.pick(3) as usize];
        let each = ["0", "0.004", "0.007"][draws.pick(3) as usize];
        let spread = ["0", "0.00002"][draws.pick(2) as usize];
        let fees = [least, each, spread];
        let rules = charging(fees);
        let l = match [0., 0.5, 0.3, 0.137][draws.pick(4) as usize] {
            0. => household(&o, &rules),
            part => {
                let [ada, ben] = filers();
                let part = Decimal::from_f64_retain(part).unwrap().round_dp(3);
                let furnished = |part| ContributionShare::new(part).unwrap();
                let shares = ContributionShares::new(BTreeMap::from([
                    (ada, furnished(part)),
                    (ben, furnished(Decimal::ONE - part)),
                ]))
                .unwrap();
                let facts = Ownership {
                    filers: filers(),
                    taxable: TaxAttribution::joint(shares).unwrap(),
                    first_death: None,
                };
                attributed(&o, &rules, &facts)
            }
        }
        .unwrap();
        let views: Vec<_> = l.ledger.held.pair[STOCK].lot_views().collect();
        let share = l.share_ticks[views[0].pool] * UNITS_PER_TICK;
        for country in [0, 1] {
            // The lots that could not lose in this country, and any at all.
            for safe in [true, false] {
                let mut sold = vec![];
                for (place, lot) in views.iter().enumerate() {
                    let held = (lot.units[0] + lot.units[1]) / share;
                    if draws.pick(4) > 0 {
                        let some = 1 + draws.pick(held);
                        let all = draws.pick(3) == 0;
                        sold.push((place, Decimal::from(if all { held } else { some })));
                    }
                }
                // Without what could lose the order is smaller, and more could.
                while safe && !sold.is_empty() {
                    let could = could_lose(&l, fees, sold.iter().map(|sale| sale.1).sum());
                    let before = sold.len();
                    sold.retain(|(place, _)| !could[*place][country]);
                    if sold.len() == before {
                        break;
                    }
                }
                if sold.is_empty() {
                    continue;
                }
                let lost = recorded(&l, &sold);
                let any = lost.iter().any(|lost| lost[country]);
                if safe {
                    assert!(!any, "case {case}: {country} {sold:?} {lost:?}");
                    clear[country] += 1;
                    sales += sold.len();
                } else if any {
                    let alone = |sale| !recorded(&l, &[sale])[0][country];
                    moved[country] += usize::from(sold.iter().copied().all(alone));
                }
            }
        }
    }
    println!("{clear:?} orders of {sales} lots clear, {moved:?} that lose only together");
    assert!(clear.iter().all(|n| *n > 300) && moved.iter().all(|n| *n > 5));
}
