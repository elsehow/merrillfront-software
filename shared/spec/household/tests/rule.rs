//! The sixteen months of `Merrillfront/Program/RuleExample.lean`: the rule makes
//! the trades the page prints.

use household::rule::{trades, Rule};
use household::*;
use taxes::{Item, Wrapper};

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

fn facts() -> Facts {
    Facts {
        born: vec![],
        status: vec![],
        spouse: vec![None],
        joint: false,
        wrapper: vec![Wrapper::Ordinary, Wrapper::Ira],
        first: 2027,
        before: vec![],
        investment: vec![],
        last_year: [0, 0],
    }
}

/// `start`: what was bought, at the prices of the day.
fn start() -> Household {
    let buy = |mut h: Household, month, world, account, take, taken, given| {
        (h.month, h.market) = (month, market(world));
        let t = Trade {
            word: Word::Buy,
            payer: account,
            give: DOLLAR,
            given,
            into: account,
            take,
            taken,
        };
        trade(h, &facts(), &t)
    };
    let h = empty(24240, market(5000), vec![0, 0], 1);
    let put = [(BANK, 23_200_000), (IRA, 5_000_000)].map(|(account, amount)| Change {
        account,
        asset: DOLLAR,
        amount,
    });
    let h = add(h, &facts(), Word::Other(1), &put.to_vec());
    let h = buy(h, 24240, 5000, BANK, WORLD, 1000, 5_000_000);
    let h = buy(h, 24240, 5000, IRA, BONDS, 1000, 5_000_000);
    let h = buy(h, 24300, 11000, BANK, WORLD, 1000, 11_000_000);
    let mut h = buy(h, 24312, 13000, BANK, WORLD, 400, 5_200_000);
    h.month = 24323;
    let january = Arrival {
        market: market(10000),
        events: vec![],
    };
    arrive(h, &facts(), january)
}

#[test]
fn it_makes_the_trades_the_page_prints() {
    use Word::{Buy, Other, Sell};
    let rule = Rule {
        stock: WORLD,
        bond: BONDS,
        is_stock: vec![false, false, true, false],
        target: 800_000,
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
            sold(1, WORLD, 114, 798_000),
            sold(7, BONDS, 225, 1_125_000),
            sold(13, BONDS, 6, 30_000),
            sold(19, BONDS, 6, 30_000),
            sold(1, WORLD, 124, 868_000),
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
            sold(81, WORLD, 8, 80_000),
            sold(88, WORLD, 12, 120_000),
            sold(3, WORLD, 178, 1_780_000),
            sold(50, BONDS, 1, 5_000),
            sold(55, BONDS, 30, 150_000),
            sold(60, BONDS, 30, 150_000),
            sold(65, BONDS, 30, 150_000),
            sold(70, BONDS, 30, 150_000),
            sold(75, BONDS, 14, 70_000),
            (Other(0), DOLLAR, 395_367, LOONIE, 527_155),
        ],
    ];
    let mut h = start();
    for expected in printed {
        // `tenth`: each year's tax falls due the April after.
        let bills: Vec<Bill> = (2027..=h.month / 12)
            .map(|year| Bill {
                word: Word::Other(year),
                asset: LOONIE,
                amount: if h.month == 24339 && year == 2027 {
                    727_155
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
        for t in &made {
            h = trade(h, &facts(), t);
        }
        let chosen = spends.iter().map(|&(word, asset, n)| Bill {
            word,
            asset,
            amount: n as i128,
        });
        for b in bills.into_iter().chain(chosen) {
            h = pay(h, &facts(), BANK, b).0;
        }
        // Next month, by hand: `arrive` would ask for 2027's returns, and the bills
        // are given here. Stocks fall by three tenths for five months, and C$7,000 of
        // pay comes in.
        h.month += 1;
        let fallen = (24327..24332).contains(&h.month);
        h.market = market(if fallen { 7000 } else { 10000 });
        if h.month == 24336 {
            h.years.push(h.years[0].clone());
        }
        let wages = Change {
            account: BANK,
            asset: LOONIE,
            amount: 700_000,
        };
        let word = Word::Received(Item::Wages(false, false), 0);
        h = add(h, &facts(), word, &vec![wages]);
    }
}
