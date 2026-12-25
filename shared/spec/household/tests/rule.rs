//! The sixteen months of `Merrillfront/Program/RuleExample.lean`: the rule makes
//! the trades the page prints.

use household::rule::{trades, Rule};
use household::*;
use taxes::Wrapper;

const WORLD: Asset = 2;
const BONDS: Asset = 3;
const BANK: Account = 0;
const IRA: Account = 1;

fn market(world: u128) -> Market {
    let prices = vec![SCALE, SCALE * 3 / 4, world * SCALE, 5000 * SCALE];
    Market {
        buy: prices.clone(),
        sell: prices,
    }
}

fn lot(purchase: usize, account: Account, asset: Asset, n: u128, cost: u128, month: Month) -> Lot {
    Lot {
        purchase,
        account,
        asset,
        bought: n,
        left: n,
        cost,
        month,
        inherited: false,
    }
}

/// `start`, as January 2027 begins.
fn start() -> Household {
    Household {
        month: 24324,
        market: market(10000),
        events: 5,
        owns: vec![vec![2_000_000, 0, 2400, 0], vec![0, 0, 0, 1000]],
        lots: vec![
            lot(1, BANK, WORLD, 1000, 5_000_000, 24240),
            lot(2, IRA, BONDS, 1000, 5_000_000, 24240),
            lot(3, BANK, WORLD, 1000, 11_000_000, 24300),
            lot(4, BANK, WORLD, 400, 5_200_000, 24312),
        ],
        bought: vec![0, 0, 24312, 24240],
        // The rule reads only the years, and of them the sales at a loss: none here.
        owner: vec![],
        died: vec![],
        pools: vec![],
        years: vec![],
    }
}

fn facts() -> Facts {
    Facts {
        born: vec![],
        status: vec![],
        spouse: vec![],
        joint: false,
        wrapper: vec![Wrapper::Ordinary, Wrapper::Ira],
        first: 2027,
        before: vec![],
        last_year: [0, 0],
    }
}

/// The month's trades and payments, and then the next month: C$7,000 of pay.
fn live(h: &mut Household, trades: &[Trade], bills: &[Bill], spends: &[(Word, Asset, u128)]) {
    for t in trades {
        h.owns[t.payer][t.give] -= t.given;
        h.owns[t.into][t.take] += t.taken;
        match t.word {
            Word::Buy => {
                h.bought[t.take] = h.month;
                let new = lot(h.events, t.into, t.take, t.taken, t.given, h.month);
                h.lots.push(new);
            }
            Word::Sell(purchase) => {
                let sold = h.lots.iter_mut().find(|l| l.purchase == purchase);
                sold.unwrap().left -= t.given;
                h.lots.retain(|l| l.left > 0);
            }
            _ => {}
        }
        h.events += 1;
    }
    let owed = bills.iter().map(|b| (b.asset, b.amount as u128));
    for (asset, amount) in owed.chain(spends.iter().map(|s| (s.1, s.2))) {
        let has = &mut h.owns[BANK][asset];
        *has -= amount.min(*has);
        h.events += 1;
    }
    h.month += 1;
    let fallen = (24327..24332).contains(&h.month);
    h.market = market(if fallen { 7000 } else { 10000 });
    h.owns[BANK][LOONIE] += 700_000;
    h.events += 1;
}

#[test]
fn it_makes_the_trades_the_page_prints() {
    use Word::{Buy, Other, Sell};
    let rule = Rule {
        stock: WORLD,
        bond: BONDS,
        is_stock: vec![false, false, true, false],
        target: 800_000,
        drift: 50_000,
        bank: BANK,
        accounts: vec![IRA, BANK],
        givers: vec![BANK, IRA],
    };
    let to_dollars = (Other(0), LOONIE, 200_000, DOLLAR, 150_000);
    let world = |n: u128, cents: u128| (Buy, DOLLAR, cents, WORLD, n);
    let bonds = |n: u128| (Buy, DOLLAR, n * 5000, BONDS, n);
    let sold = |purchase, asset, n: u128, cents: u128| (Sell(purchase), asset, n, DOLLAR, cents);
    let printed = [
        vec![
            (Other(0), DOLLAR, 375_000, LOONIE, 500_000),
            world(50, 500_000),
            bonds(225),
        ],
        vec![to_dollars, world(12, 120_000), bonds(6)],
        vec![to_dollars, world(12, 120_000), bonds(6)],
        vec![
            sold(7, BONDS, 225, 1_125_000),
            sold(13, BONDS, 6, 30_000),
            sold(19, BONDS, 6, 30_000),
            sold(1, WORLD, 238, 1_666_000),
            to_dollars,
        ],
        vec![to_dollars, world(21, 147_000)],
        vec![to_dollars, world(22, 154_000)],
        vec![to_dollars, world(21, 147_000)],
        vec![to_dollars, world(21, 147_000), bonds(1)],
        vec![to_dollars, bonds(30)],
        vec![to_dollars, bonds(30)],
        vec![to_dollars, bonds(30)],
        vec![to_dollars, bonds(30)],
        vec![to_dollars, bonds(30)],
        vec![to_dollars, world(8, 80_000), bonds(14)],
        vec![to_dollars, world(12, 120_000), bonds(6)],
        vec![
            sold(6, WORLD, 50, 500_000),
            sold(12, WORLD, 12, 120_000),
            sold(18, WORLD, 12, 120_000),
            sold(80, WORLD, 8, 80_000),
            sold(87, WORLD, 12, 120_000),
            sold(33, WORLD, 21, 210_000),
            sold(38, WORLD, 22, 220_000),
            sold(43, WORLD, 21, 210_000),
            sold(48, WORLD, 21, 210_000),
            sold(1, WORLD, 95, 950_000),
            sold(49, BONDS, 1, 5_000),
            sold(54, BONDS, 30, 150_000),
            sold(59, BONDS, 30, 150_000),
            sold(64, BONDS, 30, 150_000),
            sold(69, BONDS, 30, 150_000),
            sold(74, BONDS, 17, 85_000),
            (Other(0), DOLLAR, 427_500, LOONIE, 570_000),
        ],
    ];
    let mut h = start();
    for expected in printed {
        // `tenth`: each year's tax falls due the April after.
        let bills: Vec<Bill> = (2027..=h.month / 12)
            .map(|year| Bill {
                word: Word::Tax(Country::Canada, year),
                asset: LOONIE,
                amount: if h.month == 24339 && year == 2027 {
                    770_000
                } else {
                    0
                },
            })
            .collect();
        let mut spends = vec![(Other(2), LOONIE, 500_000)];
        if h.month % 12 == 3 {
            spends.push((Other(3), DOLLAR, 3_000_000));
        }
        let made = trades(&rule, &facts(), &h, &bills, &spends);
        // None of them moves anything out of the bank.
        assert!(made.iter().all(|t| (t.payer, t.into) == (BANK, BANK)));
        let made_here: Vec<_> = made
            .iter()
            .map(|t| (t.word, t.give, t.given, t.take, t.taken))
            .collect();
        assert_eq!(made_here, expected, "month {}", h.month);
        live(&mut h, &made, &bills, &spends);
    }
}
