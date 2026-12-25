//! A month of the household (`Domain.lean`), and what the law reads of each
//! event as it happens (`Tax.lean`).
use crate::*;
use std::mem::replace;
use taxes::returns::{deferring, pension};
use taxes::us::at_death;
use taxes::{loss, same_wrapper, signed, to_nat, Deferral, Flow, Gift};

/// `x / y`, rounded up; nothing of nothing.
fn part(x: u128, y: u128) -> u128 {
    if y == 0 {
        0
    } else {
        (x + (y - 1)) / y
    }
}

fn plus(x: u128, n: i128) -> u128 {
    x + to_nat(n) - loss(n)
}

/// `came`: the first change that brings something in.
fn came(changes: &Vec<Change>) -> Option<Change> {
    let mut found = None;
    let mut i = 0;
    while i < changes.len() {
        let c = changes[i];
        if found.is_none() && 0 < c.amount {
            found = Some(c);
        }
        i += 1;
    }
    found
}

/// `went`: the first that takes something out.
fn went(changes: &Vec<Change>) -> Option<Change> {
    let mut found = None;
    let mut i = 0;
    while i < changes.len() {
        let c = changes[i];
        if found.is_none() && c.amount < 0 {
            found = Some(c);
        }
        i += 1;
    }
    found
}

/// What a change is worth now, in whole US cents.
fn cents(m: &Market, c: Option<Change>) -> u128 {
    match c {
        Some(c) => (to_nat(c.amount) + loss(c.amount)) * m.sell[c.asset] / SCALE,
        None => 0,
    }
}

/// US cents in whole Canadian ones.
fn canadian(m: &Market, n: u128) -> u128 {
    n * SCALE / m.sell[LOONIE]
}

/// How many of the changes are of shares, and not of money.
fn shares(changes: &Vec<Change>) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < changes.len() {
        if LOONIE < changes[i].asset {
            n += 1;
        }
        i += 1;
    }
    n
}

/// What an account is worth, in whole US cents.
fn worth(m: &Market, owns: &Vec<u128>) -> u128 {
    let mut n = 0;
    let mut x = 0;
    while x < owns.len() {
        n += owns[x] * m.sell[x];
        x += 1;
    }
    n / SCALE
}

/// What came in altogether, in whole US cents each.
fn pay_in(m: &Market, changes: &Vec<Change>) -> u128 {
    let mut n = 0;
    let mut i = 0;
    while i < changes.len() {
        if 0 < changes[i].amount {
            n += cents(m, Some(changes[i]));
        }
        i += 1;
    }
    n
}

/// The first of it that went straight into an employer's plan.
fn deferred(h: &Household, f: &Facts, changes: &Vec<Change>) -> Option<Deferral> {
    let mut found = None;
    let mut i = 0;
    while i < changes.len() {
        let c = changes[i];
        let (plan, amount) = (c.account, cents(&h.market, Some(c)));
        let defers = deferring(f.wrapper[plan]).is_some();
        if found.is_none() && 0 < c.amount && defers {
            found = Some(Deferral { plan, amount });
        }
        i += 1;
    }
    found
}

fn ordinary(w: Wrapper) -> bool {
    match w {
        Wrapper::Ordinary => true,
        _ => false,
    }
}

/// The place of this year among the years.
fn this_year(h: &Household, f: &Facts) -> usize {
    (h.month / 12 - f.first) as usize
}

/// A payment is made today.
fn paid(
    mut h: Household,
    f: &Facts,
    person: Person,
    account: Account,
    amount: u128,
    flow: Flow,
) -> Household {
    let date = Date {
        year: (h.month / 12) as u128,
        month: (h.month % 12 + 1) as u128,
        day: 1,
    };
    let y = this_year(&h, f);
    h.years[y].payments.push(Payment {
        person,
        date,
        account,
        amount,
        flow,
    });
    h
}

/// What of pay goes straight into an RRSP is contributed.
fn contributed(mut h: Household, f: &Facts, who: Person, changes: &Vec<Change>) -> Household {
    let mut i = 0;
    while i < changes.len() {
        let c = changes[i];
        let (w, n) = (f.wrapper[c.account], cents(&h.market, Some(c)));
        assert!(c.amount <= 0 || !same_wrapper(w, Wrapper::Ira));
        let rrsp = same_wrapper(w, Wrapper::Rrsp);
        if 0 < c.amount && rrsp {
            h = paid(h, f, who, c.account, n, Flow::Contributed);
        }
        i += 1;
    }
    h
}

/// Income arrives in an account: pay, or what something in it earns.
fn received(
    h: Household,
    f: &Facts,
    item: Item,
    who: Person,
    account: Account,
    changes: &Vec<Change>,
) -> Household {
    let n = pay_in(&h.market, changes);
    match item {
        Item::Interest(_) => paid(h, f, who, account, n, Flow::Earned(item)),
        Item::Dividends(_, _, _) => paid(h, f, who, account, n, Flow::Earned(item)),
        _ => {
            let flow = Flow::Income(item, deferred(&h, f, changes));
            contributed(paid(h, f, who, account, n, flow), f, who, changes)
        }
    }
}

/// Money leaves a plan, or joins one. We refuse a move from one plan straight into
/// another, which would be taxed as if it were withdrawn (`Facts.payments`).
fn moved(h: Household, f: &Facts, p: Change, c: Change) -> Household {
    assert!(law::may_pay(&h, f, p.account));
    let n = cents(&h.market, Some(p));
    if pension(f.wrapper[p.account]).is_some() {
        assert!(ordinary(f.wrapper[c.account]));
        let (who, all) = (h.owner[p.account], worth(&h.market, &h.owns[p.account]));
        paid(h, f, who, p.account, n, Flow::Withdrawn(all))
    } else if ordinary(f.wrapper[c.account]) {
        h
    } else {
        assert!(!same_wrapper(f.wrapper[c.account], Wrapper::Ira));
        let who = h.owner[c.account];
        paid(h, f, who, c.account, n, Flow::Contributed)
    }
}

/// So many more of an asset replace what was sold of it this month or last.
fn replace_sold(mut sales: Vec<Sale>, x: Asset, month: Month, n: u128) -> Vec<Sale> {
    let mut i = 0;
    while i < sales.len() {
        let s = sales[i];
        let last = s.month + 1;
        if s.asset == x && month <= last {
            let replaced = s.replaced + n;
            sales[i] = Sale { replaced, ..s };
        }
        i += 1;
    }
    sales
}

fn replace_in(mut years: Vec<Year>, y: usize, x: Asset, month: Month, n: u128) -> Vec<Year> {
    let sales = replace(&mut years[y].sales, Vec::new());
    years[y].sales = replace_sold(sales, x, month, n);
    years
}

/// Shares are bought, for so much in each country's cents.
fn buy(mut h: Household, f: &Facts, c: Change, us: u128, canada: u128) -> Household {
    assert!(LOONIE < c.asset);
    let (x, n) = (c.asset, to_nat(c.amount));
    h.lots.push(Lot {
        purchase: h.events,
        account: c.account,
        asset: x,
        bought: n,
        left: n,
        cost: us,
        month: h.month,
        inherited: false,
    });
    if pooled(f.wrapper[c.account]) {
        let who = h.owner[c.account];
        let p = h.pools[who][x];
        h.pools[who][x] = Pool {
            shares: p.shares + n,
            cost: p.cost + canada,
        };
    }
    h.bought[x] += n;
    if f.first <= h.month / 12 {
        let y = this_year(&h, f);
        h.years = replace_in(h.years, y, x, h.month, n);
        if 0 < y {
            h.years = replace_in(h.years, y - 1, x, h.month, n);
        }
    }
    h
}

/// The place of a purchase among the lots, if it is there.
fn find(lots: &Vec<Lot>, purchase: usize) -> usize {
    let mut i = 0;
    while i < lots.len() && lots[i].purchase != purchase {
        i += 1;
    }
    i
}

/// Whether the US calls a gain long-term: held for more than a year, or
/// inherited.
fn long(lot: &Lot, month: Month) -> bool {
    if lot.inherited {
        true
    } else {
        lot.month + 12 < month
    }
}

/// The lots without the one at `gone`.
fn without(lots: Vec<Lot>, gone: usize) -> Vec<Lot> {
    let mut rest = Vec::with_capacity(lots.len());
    let mut i = 0;
    while i < lots.len() {
        if i != gone {
            rest.push(lots[i]);
        }
        i += 1;
    }
    rest
}

/// Shares of a lot are sold, and the rest are kept.
fn sell(
    mut h: Household,
    f: &Facts,
    purchase: usize,
    gone: Change,
    got: Option<Change>,
) -> Household {
    let i = find(&h.lots, purchase);
    let lot = h.lots[i];
    let x = gone.asset;
    assert!(lot.purchase == purchase && lot.account == gone.account && lot.asset == x);
    let n = loss(gone.amount);
    let who = h.owner[gone.account];
    let p = h.pools[who][x];
    let cost = part(p.cost * n, p.shares);
    let fetched = cents(&h.market, got);
    let own = if h.month <= lot.month + 1 {
        lot.bought
    } else {
        0
    };
    let y = this_year(&h, f);
    h.years[y].sales.push(Sale {
        who,
        month: h.month,
        purchase,
        asset: x,
        shares: n,
        account: gone.account,
        long: long(&lot, h.month),
        us: signed(fetched) - signed(part(lot.cost * n, lot.bought)),
        canada: signed(canadian(&h.market, fetched)) - signed(cost),
        replaced: h.bought[x] + h.bought_last[x] - own,
    });
    if pooled(f.wrapper[gone.account]) {
        h.pools[who][x] = Pool {
            shares: p.shares - n,
            cost: p.cost - cost,
        };
    }
    let left = lot.left - n;
    if left == 0 {
        h.lots = without(h.lots, i);
    } else {
        h.lots[i].left = left;
    }
    h
}

pub(crate) fn country(c: Country) -> usize {
    match c {
        Country::Us => 0,
        Country::Canada => 1,
    }
}

/// What a country's tax is paid in.
pub(crate) fn unit(c: Country) -> Asset {
    match c {
        Country::Us => DOLLAR,
        Country::Canada => LOONIE,
    }
}

fn total(changes: &Vec<Change>, x: Asset) -> i128 {
    let mut n = 0;
    let mut i = 0;
    while i < changes.len() {
        if changes[i].asset == x {
            n += changes[i].amount;
        }
        i += 1;
    }
    n
}

/// What the law reads of an event that moves money only.
fn note(mut h: Household, f: &Facts, word: Word, changes: &Vec<Change>) -> Household {
    let gone = went(changes);
    let got = came(changes);
    match word {
        Word::Received(item, who) => match got {
            Some(c) => received(h, f, item, who, c.account, changes),
            None => h,
        },
        Word::Withheld(c, year, who) => {
            assert!(year == h.month / 12);
            let n = cents(&h.market, gone);
            let y = this_year(&h, f);
            h.years[y].held[country(c)][who] += n;
            h
        }
        Word::Premiums(year, who) => {
            assert!(year == h.month / 12);
            let n = cents(&h.market, gone);
            let y = this_year(&h, f);
            h.years[y].premiums[who] += n;
            h
        }
        Word::Tax(c, year) => {
            let y = (year - f.first) as usize;
            h.years[y].paid[country(c)] -= total(changes, unit(c));
            h
        }
        Word::Move => match (gone, got) {
            (Some(p), Some(c)) => moved(h, f, p, c),
            _ => h,
        },
        Word::Gave => match gone {
            Some(p) => {
                let (who, n) = (h.owner[p.account], cents(&h.market, gone));
                paid(h, f, who, p.account, n, Flow::Given(Gift::Cash))
            }
            None => h,
        },
        Word::Died(who) => die(h, f, who),
        _ => h,
    }
}

/// Whether the US gives what someone had a new cost at their death.
fn steps_up(f: &Facts, who: Person) -> bool {
    let spouse = match f.spouse[who] {
        Some(spouse) => Some(f.status[spouse]),
        None => None,
    };
    at_death(f.status[who], spouse)
}

/// The lots of someone who died, each at its worth today.
fn stepped(mut lots: Vec<Lot>, m: &Market, owner: &Vec<Person>, who: Person) -> Vec<Lot> {
    let mut i = 0;
    while i < lots.len() {
        let lot = lots[i];
        let cost = lot.bought * m.sell[lot.asset] / SCALE;
        if owner[lot.account] == who {
            lots[i] = Lot {
                cost,
                inherited: true,
                ..lot
            };
        }
        i += 1;
    }
    lots
}

fn inherit(mut owner: Vec<Person>, who: Person, heir: Person) -> Vec<Person> {
    let mut a = 0;
    while a < owner.len() {
        if owner[a] == who {
            owner[a] = heir;
        }
        a += 1;
    }
    owner
}

/// The pools `to`, joined by the pools `from`.
fn join(mut to: Vec<Pool>, from: &Vec<Pool>) -> Vec<Pool> {
    let mut x = 0;
    while x < from.len() {
        let (p, q) = (to[x], from[x]);
        to[x] = Pool {
            shares: p.shares + q.shares,
            cost: p.cost + q.cost,
        };
        x += 1;
    }
    to
}

/// A living spouse inherits.
fn heir(h: &Household, f: &Facts, who: Person) -> Person {
    match f.spouse[who] {
        Some(spouse) => {
            if h.died[spouse].is_none() {
                spouse
            } else {
                who
            }
        }
        None => who,
    }
}

/// Someone dies: their lots are worth what they are worth today, and the heir
/// gets the accounts and the pools.
fn die(mut h: Household, f: &Facts, who: Person) -> Household {
    assert!(h.died[who].is_none());
    let heir = heir(&h, f, who);
    h.died[who] = Some(h.month);
    if steps_up(f, who) {
        h.lots = stepped(h.lots, &h.market, &h.owner, who);
    }
    if heir != who {
        h.owner = inherit(h.owner, who, heir);
        let gone = replace(&mut h.pools[who], Vec::new());
        let to = replace(&mut h.pools[heir], Vec::new());
        h.pools[heir] = join(to, &gone);
    }
    h
}

/// Whether Canada pools what an account holds: it does not shelter it.
fn pooled(w: Wrapper) -> bool {
    match w {
        Wrapper::Ordinary | Wrapper::Plan529 | Wrapper::Hsa => true,
        _ => false,
    }
}

/// What is owned after some changes.
fn hold(mut owns: Vec<Vec<u128>>, changes: &Vec<Change>) -> Vec<Vec<u128>> {
    let mut i = 0;
    while i < changes.len() {
        let c = changes[i];
        owns[c.account][c.asset] = plus(owns[c.account][c.asset], c.amount);
        i += 1;
    }
    owns
}

/// Shares come only by a purchase and leave only by a sale, one asset at a
/// time; anything else moves money.
fn read(h: Household, f: &Facts, word: Word, changes: &Vec<Change>) -> Household {
    let n = shares(changes);
    match word {
        Word::Buy => {
            assert!(n == 1);
            let us = cents(&h.market, went(changes));
            let canada = canadian(&h.market, us);
            buy(h, f, came(changes).unwrap(), us, canada)
        }
        Word::Had(us, canada) => {
            assert!(n == 1);
            buy(h, f, came(changes).unwrap(), us, canada)
        }
        Word::Sell(purchase) => {
            assert!(n == 1);
            sell(h, f, purchase, went(changes).unwrap(), came(changes))
        }
        _ => {
            assert!(n == 0);
            note(h, f, word, changes)
        }
    }
}

/// Something happens now.
pub fn add(h: Household, f: &Facts, word: Word, changes: &Vec<Change>) -> Household {
    let mut h = read(h, f, word, changes);
    h.owns = hold(h.owns, changes);
    h.events += 1;
    if f.first <= h.month / 12 {
        let y = this_year(&h, f);
        h.years[y].prices = Some(h.market.sell.clone());
    }
    h
}

/// A trade happens if the household has what it gives, and takes no more than
/// that is worth.
pub fn trade(h: Household, f: &Facts, t: &Trade) -> Household {
    if h.owns[t.payer][t.give] < t.given
        || t.given * h.market.sell[t.give] < t.taken * h.market.buy[t.take]
    {
        return h;
    }
    let mut changes = Vec::with_capacity(2);
    changes.push(Change {
        account: t.payer,
        asset: t.give,
        amount: 0 - signed(t.given),
    });
    changes.push(Change {
        account: t.into,
        asset: t.take,
        amount: signed(t.taken),
    });
    add(h, f, t.word, &changes)
}

/// A bill is paid as far as the money goes; and how much of it was.
pub fn pay(h: Household, f: &Facts, payer: Account, b: Bill) -> (Household, i128) {
    let has = signed(h.owns[payer][b.asset]);
    let n = if b.amount <= has { b.amount } else { has };
    let mut changes = Vec::with_capacity(1);
    changes.push(Change {
        account: payer,
        asset: b.asset,
        amount: 0 - n,
    });
    (add(h, f, b.word, &changes), n)
}

/// What is still owed of a tax: what is due, less what has been paid.
pub fn owed(h: &Household, f: &Facts, due: Bill) -> Bill {
    match due.word {
        Word::Tax(c, year) => {
            assert!(due.asset == unit(c));
            let y = (year - f.first) as usize;
            Bill {
                amount: due.amount - h.years[y].paid[country(c)],
                ..due
            }
        }
        _ => panic!(),
    }
}

/// It trades. Then it pays what it owes.
fn settle(mut h: Household, f: &Facts, d: &Decision) -> Household {
    let mut i = 0;
    while i < d.trades.len() {
        h = trade(h, f, &d.trades[i]);
        i += 1;
    }
    let due = law::bills(&h, f);
    let mut i = 0;
    while i < due.len() {
        let b = owed(&h, f, due[i]);
        h = pay(h, f, d.payer, b).0;
        i += 1;
    }
    h
}

/// **The household acts.** It settles, and then pays what it chose to spend,
/// in its order. Beside the household, what was paid of each.
pub fn act(h: Household, f: &Facts, d: &Decision) -> (Household, Vec<i128>) {
    let mut h = settle(h, f, d);
    let mut spent = Vec::with_capacity(d.spends.len());
    let mut i = 0;
    while i < d.spends.len() {
        let (word, asset, n) = d.spends[i];
        let amount = signed(n);
        let b = Bill {
            word,
            asset,
            amount,
        };
        let (next, n) = pay(h, f, d.payer, b);
        h = next;
        spent.push(n);
        i += 1;
    }
    let mut i = 0;
    while i < d.notes.len() {
        h = add(h, f, d.notes[i], &Vec::new());
        i += 1;
    }
    (h, spent)
}

/// A year in which nothing has happened.
fn blank(people: usize) -> Year {
    Year {
        payments: Vec::new(),
        sales: Vec::new(),
        held: [vec![0; people], vec![0; people]],
        premiums: vec![0; people],
        paid: [0, 0],
        asked: [None, None],
        prices: None,
        closed: None,
    }
}

/// **A household to which nothing has happened**, in a month before
/// `Facts::first`. `owner` is who opened each account.
pub fn empty(month: Month, market: Market, owner: Vec<Person>, people: usize) -> Household {
    assert!(market.buy[DOLLAR] == SCALE && market.sell[DOLLAR] == SCALE);
    let assets = market.sell.len();
    let mut died = Vec::with_capacity(people);
    while died.len() < people {
        died.push(None);
    }
    Household {
        month,
        events: 0,
        owns: vec![vec![0; assets]; owner.len()],
        lots: Vec::new(),
        died,
        pools: vec![vec![Pool { shares: 0, cost: 0 }; assets]; people],
        bought: vec![0; assets],
        bought_last: vec![0; assets],
        years: Vec::new(),
        owner,
        market,
    }
}

/// A month begins, and in January a year.
fn begin(mut h: Household, f: &Facts, market: Market) -> Household {
    assert!(market.buy[DOLLAR] == SCALE && market.sell[DOLLAR] == SCALE);
    h.month += 1;
    h.market = market;
    let assets = h.bought.len();
    h.bought_last = replace(&mut h.bought, vec![0; assets]);
    if h.month % 12 == 0 && f.first <= h.month / 12 {
        h.years.push(blank(f.spouse.len()));
    }
    h
}

/// In February nothing can change the year before it any more.
fn close(mut h: Household, f: &Facts) -> Household {
    let n = h.years.len();
    if h.month % 12 == 1 && 1 < n {
        h.years[n - 2].closed = Some(law::close(&h, f));
    }
    h
}

/// This month's instalments for one of the last two years.
fn ask(mut h: Household, f: &Facts, back: usize) -> Household {
    let n = h.years.len();
    if back <= n {
        h.years[n - back].asked = law::asked(&h, f, n - back);
    }
    h
}

/// **The next month arrives.** What instalments ask is settled before anything
/// happens.
pub fn arrive(h: Household, f: &Facts, next: Arrival) -> Household {
    let mut h = ask(ask(close(begin(h, f, next.market), f), f, 2), f, 1);
    let mut i = 0;
    while i < next.events.len() {
        h = add(h, f, next.events[i].0, &next.events[i].1);
        i += 1;
    }
    h
}

/// What happens to a household next, and what it does: each sees the
/// household, and nothing else.
pub trait World {
    fn next(&self, h: &Household) -> Arrival;
}
pub trait Policy {
    fn decide(&self, h: &Household) -> Decision;
}

/// **To live a month**: the household acts, and the next month arrives. Beside
/// it, what was paid of each thing it chose to spend.
pub fn live<W: World, P: Policy>(
    world: &W,
    f: &Facts,
    policy: &P,
    h: Household,
) -> (Household, Vec<i128>) {
    let d = policy.decide(&h);
    let (acted, spent) = act(h, f, &d);
    let next = world.next(&acted);
    (arrive(acted, f, next), spent)
}
