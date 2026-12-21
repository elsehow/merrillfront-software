//! What the ledger states to the rebalancing rule, on invented books.
use super::*;
use crate::account_ledger::rule_facts::{
    FIRST_WINDOW, Offer, Stated, Windowing, place_of, propose_windowed, reference,
};
use books::lots::Pick;
use books::postings::worth;
use chrono::NaiveDate;
use rebalance::policy::RebalancingRule;
use rebalance::rule::{self, Basket};
use rust_decimal::Decimal;

fn d(text: &str) -> Decimal {
    text.parse().unwrap()
}

fn day(text: &str) -> NaiveDate {
    text.parse().unwrap()
}

/// The household's names: a brokerage account, a pretax "plan" holding the
/// funds WORLD and AGG, and a "roth" holding the same two.
fn stated(l: &Ledger, rule_share_usd: [u32; 2]) -> Stated {
    let funds = Some(["WORLD".to_string(), "AGG".to_string()]);
    Stated::new(
        l,
        vec!["brokerage".into(), "plan".into(), "roth".into()],
        vec![None, funds.clone(), funds],
        rule_share_usd,
    )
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

#[test]
fn each_lot_is_stated_in_rule_shares_at_its_exact_price() {
    let old = Date::from_ymd(2020, 1, 1).unwrap();
    let mut l = ledger(vec![
        held(0, Asset::Cash, 12.),
        pooled("STOCKS", 400., 300., 520., old),
        // A US gain and a Canadian loss.
        pooled("STOCKS2", 400., 300., 700., old),
        // A loss in both.
        pooled("BONDS", 250., 260., 250., old),
        held(1, Asset::Bond, 100.),
        held(1, Asset::Cash, 3.),
        held(2, Asset::Stock, 50.),
    ]);
    l.price = [1.5, 0.9];
    let facts = l
        .rule_facts(2, 1., &stated(&l, [20, 4]), Offer::ALL)
        .unwrap();
    assert_eq!(facts.as_of, day("2030-03-01"));
    assert_eq!(facts.cash_usd, d("12"));
    let symbols: Vec<&str> = facts.lots.iter().map(|lot| lot.symbol.as_str()).collect();
    assert_eq!(symbols, ["STOCKS", "STOCKS2", "BONDS"]);
    let stock = &facts.lots[0];
    // 400 synthetic shares are 20 rule shares of 20 synthetic shares at $1.50.
    assert_eq!(
        (stock.quantity, stock.price_usd, stock.basis_usd),
        (d("20"), d("30"), d("300"))
    );
    assert_eq!(stock.acquired, day("2020-01-01"));
    assert_eq!(stock.holding_started, day("2020-01-01"));
    assert_eq!(stock.pool.as_deref(), Some("STOCKS"));
    assert!(!stock.canadian_loss && !stock.bond);
    assert!(facts.lots[1].canadian_loss);
    let bond = &facts.lots[2];
    assert_eq!((bond.quantity, bond.price_usd), (d("62.5"), d("3.6")));
    assert!(bond.bond && bond.canadian_loss);
    for lot in &facts.lots {
        let (sleeve, place) = place_of(lot.lot);
        assert_eq!(reference(sleeve, place), lot.lot);
        assert_eq!(sleeve == BOND, lot.bond);
    }
    let held: Vec<(&str, bool, Decimal)> = facts
        .taxable
        .iter()
        .map(|h| (h.symbol.as_str(), h.bond, h.value_usd))
        .collect();
    assert_eq!(
        held,
        [
            ("STOCKS", false, d("600")),
            ("STOCKS2", false, d("600")),
            ("BONDS", true, d("225"))
        ]
    );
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
        (d("30"), Some("STOCKS"))
    );
    assert_eq!(
        (facts.bond_buy.mark, facts.bond_buy.pool.as_deref()),
        (d("3.6"), Some("BONDS"))
    );
}

#[test]
fn the_household_states_its_names_and_a_decimal_rule_share() {
    let l = ledger(vec![held(0, Asset::Cash, 1.)]);
    let funds = || Some(["WORLD".to_string(), "AGG".to_string()]);
    let names = || vec!["a".to_string(), "b".into(), "c".into()];
    assert!(Stated::new(&l, names(), vec![None, funds(), funds()], [125, 64]).is_ok());
    assert!(Stated::new(&l, names(), vec![None, funds(), funds()], [30, 1]).is_err());
    assert!(Stated::new(&l, names(), vec![None, funds(), funds()], [0, 1]).is_err());
    assert!(
        Stated::new(
            &l,
            vec!["a".into(), "a".into(), "c".into()],
            vec![None, funds(), funds()],
            [1, 1]
        )
        .is_err()
    );
    assert!(Stated::new(&l, names(), vec![funds(), funds(), funds()], [1, 1]).is_err());
    let same = Some(["AGG".to_string(), "AGG".to_string()]);
    assert!(Stated::new(&l, names(), vec![None, same, funds()], [1, 1]).is_err());
}

#[test]
fn a_window_offers_the_lots_nearest_their_cost_and_names_recent_others() {
    let at = |m: u32, day: u32| Date::from_ymd(2030, m, day).unwrap();
    // At $1 a share: costs of 0.5, 0.97, 1.02, 1.4 and 3 dollars a share.
    let mut l = ledger(vec![
        pooled("STOCKS", 100., 50., 50., at(1, 2)),
        pooled("STOCKS", 100., 97., 97., at(2, 20)),
        pooled("STOCKS2", 100., 102., 102., at(1, 2)),
        pooled("STOCKS", 100., 140., 140., at(2, 27)),
        pooled("STOCKS2", 100., 300., 300., at(1, 20)),
    ]);
    l.price = [1., 1.];
    let facts = l
        .rule_facts(2, 1., &stated(&l, [1, 1]), Offer([Some(2), None]))
        .unwrap();
    let mut basis: Vec<Decimal> = facts.lots.iter().map(|lot| lot.basis_usd).collect();
    basis.sort();
    assert_eq!(basis, [d("97"), d("102")]);
    // Of the others, only the one acquired within the screening days of 1 March.
    let others: Vec<(&str, NaiveDate)> = facts
        .other_acquisitions
        .iter()
        .map(|a| (a.symbol.as_str(), a.acquired))
        .collect();
    assert_eq!(others, [("STOCKS", day("2030-02-27"))]);
    // Every security is stated whole.
    assert_eq!(facts.taxable.len(), 2);
    assert_eq!(facts.taxable[0].value_usd, d("300"));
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
            units: l.books[STOCK].lot_views().nth(place).unwrap().units[0] / 2,
        })
        .collect();
    let date = l.date(3);
    let (gains, rows) = (&mut l.state.tallies.gains, &mut l.state.tallies.rows);
    let paid = l.books[STOCK].sell_listed(&picks, quote, rate_of(1.), date, (gains, rows));
    assert_eq!(paid, Some(3 * worth(50 * 100_000_000, quote).unwrap()));
    let facts = l
        .rule_facts(3, 1., &stated(&l, [1, 1]), Offer::ALL)
        .unwrap();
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
    }];
    let date = l.date(5);
    let (gains, rows) = (&mut l.state.tallies.gains, &mut l.state.tallies.rows);
    l.books[STOCK]
        .sell_listed(&pick, quote, rate_of(1.), date, (gains, rows))
        .unwrap();
    let facts = l
        .rule_facts(5, 1., &stated(&l, [1, 1]), Offer::ALL)
        .unwrap();
    assert_eq!(facts.recent_losses.len(), 2);
    assert!(
        facts
            .recent_losses
            .values()
            .any(|days| days == &[day("2030-06-01")])
    );
}

#[test]
fn a_review_that_buys_in_a_sheltered_account_dates_the_purchase() {
    // Stock far below the band: the pretax account, first to buy stock,
    // exchanges its bonds.
    let mut l = ledger(vec![held(0, Asset::Cash, 10.), held(1, Asset::Bond, 500.)]);
    l.rebalance(0.5, 1., 6).unwrap();
    let facts = l
        .rule_facts(7, 1., &stated(&l, [1, 1]), Offer::ALL)
        .unwrap();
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
        "replacements": {}
    }))
    .unwrap()
}

/// A book of many taxable lots at costs on both sides of the price, some
/// bought within the last month, some smaller than a rule share.
fn many_lots(draws: &mut Draws, lots: usize) -> Ledger {
    let mut positions = vec![
        held(0, Asset::Cash, draws.real(0., 3_000.)),
        held(1, Asset::Stock, draws.real(0., 20_000.)),
        held(1, Asset::Bond, draws.real(0., 20_000.)),
        held(2, Asset::Stock, draws.real(0., 5_000.)),
    ];
    for i in 0..lots {
        let pool = ["STOCKS", "STOCKS2", "BONDS", "BONDS2"][draws.pick(4) as usize];
        let value = if draws.pick(9) == 0 {
            draws.real(1., 15.)
        } else {
            draws.real(30., 4_000.)
        };
        let acquired = if draws.pick(6) == 0 {
            Date::from_ymd(2030, 2, 1 + draws.pick(28) as u32).unwrap()
        } else {
            Date::from_ymd(2010 + (i % 19) as i32, 1 + draws.pick(12) as u32, 1).unwrap()
        };
        let cost = value * draws.real(0.5, 1.6);
        let canadian = cost * draws.real(0.85, 1.15);
        positions.push(pooled(pool, value, cost, canadian, acquired));
    }
    let mut l = ledger(positions);
    l.price = [draws.real(0.6, 1.9), draws.real(0.8, 1.2)];
    l
}

/// The basket for the full list, and for windows of `first` lots.
fn both(
    l: &Ledger,
    stated: &Stated,
    first: usize,
    ask: (Decimal, Decimal, bool, bool),
) -> (Result<Basket, String>, (Result<Basket, String>, Windowing)) {
    let (month_target, cash_needed, review, invest_cash) = ask;
    let household = |offer: Offer| {
        let facts = l.rule_facts(2, 1., stated, offer)?;
        Ok(facts.household(
            section("750", invest_cash),
            month_target,
            cash_needed,
            review,
        ))
    };
    let full =
        household(Offer::ALL).and_then(|(h, _)| rule::propose(rule::Request::single_company(h)?));
    (full, propose_windowed(first, l.lot_counts(), household))
}

#[test]
fn a_windowed_basket_is_the_full_lists_basket() {
    let mut draws = Draws(0x005E_ED0F_1075);
    let (mut cases, mut traded, mut at_first, mut widened) = (0, 0, 0, 0);
    let (mut fallbacks, mut refusals) = (0, 0);
    for _ in 0..12 {
        let mut l = many_lots(&mut draws, 260);
        // A loss sold this month on the second stock pool, so its loss lots
        // and the purchases the gate sees meet a recent loss.
        if draws.pick(2) == 0 {
            let quote = l.quotes()[STOCK];
            let date = l.date(2);
            let loss = l.books[STOCK]
                .lot_views()
                .find(|v| {
                    l.pool_names[v.pool] == "STOCKS2"
                        && worth(v.units[0], quote).unwrap() < v.basis[0]
                })
                .map(|v| Pick {
                    place: v.place,
                    units: v.units[0],
                });
            if let Some(pick) = loss {
                let (gains, rows) = (&mut l.state.tallies.gains, &mut l.state.tallies.rows);
                l.books[STOCK]
                    .sell_listed(&[pick], quote, rate_of(1.), date, (gains, rows))
                    .unwrap();
            }
        }
        let stated = stated(&l, [20, 8]);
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
            for first in [2, FIRST_WINDOW] {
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
                refusals += usize::from(how.refused);
            }
        }
    }
    // The test bites: windows that stood at once, widened windows, windows
    // that reached every lot, refusals, and baskets that sell.
    let seen = format!(
        "{cases} cases: {traded} trade, {at_first} at the first window, {widened} widened, \
         {fallbacks} widened to every lot, {refusals} refused"
    );
    assert!(
        traded > cases / 4 && at_first > 0 && widened > 0 && fallbacks > 0 && refusals > 0,
        "{seen}"
    );
}
