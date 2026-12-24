//! In place of `household`'s `act`, `arrive`, `bills` and rule, until they are
//! written: the pages' folds, with an invented law and an invented rule.

use household::{
    Arrival, Bill, Change, Country, DOLLAR, Decision, Facts, Household, LOONIE, Lot, Market, SCALE,
    Trade, Word, Year,
};

pub struct Rule {
    pub stock: usize,
    pub bond: usize,
    pub is_stock: Vec<bool>,
    /// In millionths.
    pub target: i128,
    pub drift: i128,
    pub bank: usize,
    pub accounts: Vec<usize>,
    pub givers: Vec<usize>,
}

fn year<'a>(h: &'a mut Household, f: &Facts, y: u32) -> &'a mut Year {
    let people = h.died.len();
    while h.years.len() <= (y - f.first) as usize {
        h.years.push(Year {
            payments: vec![],
            sales: vec![],
            held: [vec![0; people], vec![0; people]],
            premiums: vec![0; people],
            paid: [0; 2],
            prices: None,
            closed: None,
        });
    }
    &mut h.years[(y - f.first) as usize]
}

fn add(mut h: Household, f: &Facts, word: Word, changes: &[Change]) -> Household {
    let cents =
        |h: &Household, c: &Change| c.amount.unsigned_abs() * h.market.sell[c.asset] / SCALE;
    for c in changes {
        let owned = &mut h.owns[c.account][c.asset];
        *owned = owned
            .checked_add_signed(c.amount)
            .expect("more than there is");
    }
    match word {
        // The invented law takes a tenth of what comes in, which it keeps here.
        Word::Received(..) => {
            let (n, m) = (cents(&h, &changes[0]), h.month);
            year(&mut h, f, m / 12)
                .closed
                .get_or_insert(household::Closed {
                    tax: [0; 2],
                    base: [0; 2],
                    carried: vec![],
                })
                .tax[0] += (n / 10) as i128;
        }
        Word::Withheld(c, y, who) => {
            let n = cents(&h, &changes[0]);
            year(&mut h, f, y).held[c as usize][who] += n;
        }
        Word::Premiums(y, who) => {
            let n = cents(&h, &changes[0]);
            year(&mut h, f, y).premiums[who] += n;
        }
        Word::Tax(c, y) => year(&mut h, f, y).paid[c as usize] -= changes[0].amount,
        Word::Buy | Word::Had(..) => {
            let c = changes.iter().find(|c| c.amount > 0).expect("a purchase");
            let n = c.amount as u128;
            let lot = Lot {
                purchase: h.events,
                account: c.account,
                asset: c.asset,
                bought: n,
                left: n,
                cost: 0,
                month: h.month,
                inherited: false,
            };
            h.lots.push(lot);
        }
        Word::Sell(p) => {
            let c = changes.iter().find(|c| c.amount < 0).expect("a sale");
            let lot = h.lots.iter_mut().find(|l| l.purchase == p).expect("a lot");
            lot.left -= c.amount.unsigned_abs();
            h.lots.retain(|l| l.left > 0);
        }
        Word::Died(who) => {
            let heir = f.spouse[who]
                .filter(|s| h.died[*s].is_none())
                .unwrap_or(who);
            h.owner
                .iter_mut()
                .filter(|o| **o == who)
                .for_each(|o| *o = heir);
            h.died[who] = Some(h.month);
        }
        _ => {}
    }
    h.events += 1;
    h
}

fn pay(
    h: Household,
    f: &Facts,
    payer: usize,
    word: Word,
    asset: usize,
    amount: i128,
) -> (Household, i128) {
    let paid = amount.min(h.owns[payer][asset] as i128);
    let change = Change {
        account: payer,
        asset,
        amount: -paid,
    };
    (add(h, f, word, &[change]), paid)
}

pub fn trade(h: Household, f: &Facts, t: &Trade) -> Household {
    if t.given > h.owns[t.payer][t.give]
        || t.taken * h.market.buy[t.take] > t.given * h.market.sell[t.give]
    {
        return h;
    }
    let gives = Change {
        account: t.payer,
        asset: t.give,
        amount: -(t.given as i128),
    };
    let takes = Change {
        account: t.into,
        asset: t.take,
        amount: t.taken as i128,
    };
    add(h, f, t.word, &[gives, takes])
}

/// The household, and what it got of each thing it chose to spend on.
pub fn act(mut h: Household, f: &Facts, d: &Decision) -> (Household, Vec<i128>) {
    for t in &d.trades {
        h = trade(h, f, t);
    }
    for b in owed(&h, f) {
        h = pay(h, f, d.payer, b.word, b.asset, b.amount).0;
    }
    let mut got = Vec::new();
    for (word, asset, amount) in &d.spends {
        let paid;
        (h, paid) = pay(h, f, d.payer, *word, *asset, *amount as i128);
        got.push(paid);
    }
    for w in &d.notes {
        h = add(h, f, *w, &[]);
    }
    (h, got)
}

/// A household to which nothing has happened.
pub fn empty(month: u32, market: Market, owner: Vec<usize>, people: usize) -> Household {
    let assets = market.sell.len();
    Household {
        month,
        market,
        events: 0,
        owns: vec![vec![0; assets]; owner.len()],
        lots: vec![],
        owner,
        died: vec![None; people],
        pools: vec![],
        bought: vec![0; assets],
        years: vec![],
    }
}

pub fn arrive(mut h: Household, f: &Facts, next: Arrival) -> Household {
    h.month += 1;
    h.market = next.market;
    if h.month / 12 >= f.first {
        let y = h.month / 12;
        year(&mut h, f, y);
    }
    next.events
        .into_iter()
        .fold(h, |h, (word, changes)| add(h, f, word, &changes))
}

/// Every bill, less what has been paid of it (`Household.owed`).
pub fn owed(h: &Household, f: &Facts) -> Vec<Bill> {
    let less = |b: Bill| {
        let Word::Tax(c, y) = b.word else {
            unreachable!("a bill is a tax")
        };
        let paid = h.years[(y - f.first) as usize].paid[c as usize];
        let amount = b.amount - paid;
        Bill { amount, ..b }
    };
    bills(h, f).into_iter().map(less).collect()
}

fn bills(h: &Household, f: &Facts) -> Vec<Bill> {
    let due = |(i, y): (usize, &Year)| {
        let year = f.first + i as u32;
        let tax = y.closed.as_ref().map_or(0, |c| c.tax[0]);
        let late = h.month >= 12 * (year + 1) + 3;
        let amount = if late { tax } else { y.paid[0] };
        Bill {
            word: Word::Tax(Country::Us, year),
            asset: DOLLAR,
            amount,
        }
    };
    h.years.iter().enumerate().map(due).collect()
}

pub fn trades(
    r: &Rule,
    f: &Facts,
    h: &Household,
    owed: &[Bill],
    spends: &[(Word, usize, u128)],
) -> Vec<Trade> {
    assert!(r.drift >= 0);
    let mut all = Vec::new();
    let mut now = h.clone();
    let mut go = |now: &mut Household, t: Trade| {
        if t.given > 0 {
            *now = trade(now.clone(), f, &t);
            all.push(t);
        }
    };
    let need = |x| {
        spends
            .iter()
            .filter(|s| s.1 == x)
            .map(|s| s.2)
            .sum::<u128>()
    };
    let bank = r.bank;
    let bills: i128 = owed.iter().map(|b| b.amount.max(0)).sum();
    let lacks = need(LOONIE).saturating_sub(h.owns[bank][LOONIE]);
    let dollars = need(DOLLAR) + bills as u128 + (lacks * h.market.buy[LOONIE]).div_ceil(SCALE);
    for l in h.lots.iter().filter(|l| l.account == bank) {
        let short = dollars.saturating_sub(now.owns[bank][DOLLAR]);
        let given = (short * SCALE).div_ceil(h.market.sell[l.asset]).min(l.left);
        let taken = given * h.market.sell[l.asset] / SCALE;
        go(
            &mut now,
            Trade {
                word: Word::Sell(l.purchase),
                payer: bank,
                give: l.asset,
                given,
                into: bank,
                take: DOLLAR,
                taken,
            },
        );
    }
    let taken = lacks.min(now.owns[bank][DOLLAR] * SCALE / h.market.buy[LOONIE]);
    let given = (taken * h.market.buy[LOONIE]).div_ceil(SCALE);
    go(
        &mut now,
        Trade {
            word: Word::Other(0),
            payer: bank,
            give: DOLLAR,
            given,
            into: bank,
            take: LOONIE,
            taken,
        },
    );
    let spare = now.owns[bank][DOLLAR].saturating_sub(need(DOLLAR) + bills as u128);
    let taken = spare * SCALE / h.market.buy[r.stock];
    let given = (taken * h.market.buy[r.stock]).div_ceil(SCALE);
    go(
        &mut now,
        Trade {
            word: Word::Buy,
            payer: bank,
            give: DOLLAR,
            given,
            into: bank,
            take: r.stock,
            taken,
        },
    );
    all
}
