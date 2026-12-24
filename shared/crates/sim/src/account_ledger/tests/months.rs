//! Whole months on invented books of many lots at gains and at losses.
use super::*;
use crate::runner::accounts::Market;
use books::month::Stopped;
use rust_decimal::Decimal;

/// Invented draws.
struct Draws(u64);

impl Draws {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn real(&mut self, low: f64, high: f64) -> f64 {
        low + (high - low) * (self.next() % 1_000_000) as f64 / 1e6
    }

    fn pick(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// A taxable account of `lots` lots in the two funds the rule buys and twenty
/// other pools, a plan the sheltered orders name and a Roth they do not.
fn many_lots(draws: &mut Draws, lots: usize) -> Ledger {
    let mut positions = vec![held(0, Asset::Cash, 40_000.)];
    for account in 1..3 {
        positions.push(held(account, Asset::Stock, draws.real(150_000., 400_000.)));
        positions.push(held(account, Asset::Bond, draws.real(50_000., 150_000.)));
    }
    let prices: Vec<f64> = (0..20).map(|_| draws.real(30., 330.).round()).collect();
    for i in 0..lots {
        let (asset, pool, price) = match draws.pick(24) {
            0..=3 => (Asset::Bond, "BONDS".to_string(), 70.),
            4 => (Asset::Stock, "STOCKS".to_string(), 110.),
            _ => {
                let p = draws.pick(20) as usize;
                (Asset::Stock, format!("POOL{p:02}"), prices[p])
            }
        };
        let shares = 1 + draws.pick(40);
        let value = shares as f64 * price;
        let (us, ca) = (value * draws.real(0.5, 1.6), value * draws.real(0.5, 1.6));
        let day = Date::from_ymd(2005 + (i % 20) as i32, 1 + draws.pick(12) as u32, 1);
        positions.push(Position {
            pool: Some(pool),
            acquired: Some(day.unwrap()),
            shares: Some(Decimal::from(shares)),
            ..lot(asset, value, us, ca)
        });
    }
    let mut section = section();
    section.invest_cash = true;
    section.sheltered.buy_stock_order = vec!["plan".into()];
    section.sheltered.sell_stock_order = vec!["plan".into()];
    let rules = Rules {
        stock_payout_yield: 0.018,
        bond_payout_yield: 0.031,
        cash_interest: 0.012,
        rebalancing_rule: section,
        ..rules()
    };
    household(&opening_at([110., 70.], positions), &rules).unwrap()
}

#[test]
fn a_life_on_many_lots_records_no_barred_loss_and_reinvests_what_no_order_names() {
    let (mut recorded, mut reviews, mut collected) = (0, 0, 0.);
    for seed in [0xCA5D_0101, 0xCA5D_5EE1, 0x0B00_CE27] {
        let mut draws = Draws(seed);
        let mut l = many_lots(&mut draws, 300);
        for month in 0..180 {
            let mut spending = quiet_spending(
                draws.real(1_000., 3_000.),
                draws.real(3_500., 5_000.),
                draws.real(0., 1_500.),
                0.,
            );
            spending.expected_income = spending.income;
            let market = Market {
                returns: [draws.real(-0.06, 0.065), draws.real(-0.012, 0.015)],
                closing_level: draws.real(0.95, 1.05),
            };
            // The Roth's payouts collect as cash until a review.
            collected += l.balances()[2][CASH];
            // A month whose books recorded a barred loss is refused.
            l.run_month(0.6, &spending, &market)
                .unwrap_or_else(|why| panic!("{seed:x} {why}"));
            assert!(!l.rule_month.refused);
            if l.reviews(month) {
                reviews += 1;
            }
        }
        let losses = l.ledger.held.pair.iter().flat_map(|k| &k.losses);
        recorded += losses.flatten().count();
    }
    // Losses that nothing bars are taken.
    assert!(
        recorded > 0 && reviews > 80 && collected > 0.,
        "{recorded} {reviews} {collected}"
    );
}

#[test]
fn a_barred_loss_names_the_month_the_lot_and_the_amount() {
    let l = household(&opening(vec![lot(Asset::Stock, 5., 9., 9.)]), &rules()).unwrap();
    let pool = l.ledger.held.pair[STOCK].index.lots[0].pool;
    let units = l.ledger.held.pair[STOCK].total_units();
    let why = l.stopped(
        0,
        Stopped::Loss {
            sleeve: STOCK,
            place: 0,
            pool,
            units,
        },
    );
    assert_eq!(
        why,
        "the month 2030-01 failed: the books recorded a loss that the wash-sale rules bar on the \
         sale of 5 shares of STOCKS, worth 5 dollars, from lot 0"
    );
}
