//! The household's rule for what it owns: `Merrillfront/Program/Rule.lean`, by
//! the same names. Each step looks at the household as the trades before it leave
//! it, so what they change is kept beside it (`Now`).
//!
//! Exact amounts are `SCALE`ths of a cent. A share of the whole is in millionths,
//! so what is compared with one is in millionths of those (`WHOLE`).
//! A sum too large for an `i128` stops the program, as `overflow-checks` asks.

use crate::{Account, Asset, Bill, Facts, Household, Lot, Trade, Word, DOLLAR, LOONIE, SCALE};
use taxes::Wrapper;

const WHOLE: i128 = 1_000_000;
const CENT: i128 = SCALE as i128;
const BILLION: i128 = 1_000_000_000;

/// What the household has chosen (`Rule`).
pub struct Rule {
    pub stock: Asset,
    pub bond: Asset,
    /// By asset.
    pub is_stock: Vec<bool>,
    /// In millionths.
    pub target: i128,
    pub drift: i128,
    pub bank: Account,
    pub accounts: Vec<Account>,
    pub givers: Vec<Account>,
}

/// **The cash it needs** of a country's money (`Rule.needs`): what it still owes
/// under each bill, and what it will spend.
pub fn needs(owed: &[Bill], spends: &[(Word, Asset, u128)], x: Asset) -> i128 {
    let mut sum = 0;
    let mut i = 0;
    while i < owed.len() {
        if owed[i].asset == x {
            sum += larger(0, owed[i].amount);
        }
        i += 1;
    }
    let mut i = 0;
    while i < spends.len() {
        if spends[i].1 == x {
            sum += int(spends[i].2);
        }
        i += 1;
    }
    sum
}

/// **The rule** (`Rule.trades`).
pub fn trades(
    rule: &Rule,
    facts: &Facts,
    h: &Household,
    owed: &[Bill],
    spends: &[(Word, Asset, u128)],
) -> Vec<Trade> {
    let plan = Plan {
        rule,
        facts,
        h,
        dollars: needs(owed, spends, DOLLAR),
        loonies: needs(owed, spends, LOONIE),
    };
    let mut now = plan.now();
    plan.restore(&mut now);
    let mut i = 0;
    while i < rule.givers.len() {
        plan.raise(&mut now, rule.givers[i], false);
        plan.raise(&mut now, rule.givers[i], true);
        plan.hand(&mut now, rule.givers[i]);
        i += 1;
    }
    let mut i = 0;
    while i < rule.accounts.len() {
        plan.exchange(&mut now, rule.accounts[i]);
        i += 1;
    }
    let mut i = 0;
    while i < rule.accounts.len() {
        plan.invest(&mut now, rule.accounts[i]);
        i += 1;
    }
    now.trades
}

/// The rule, once it has worked out the cash it needs this month (`Plan`), and
/// the household at the start of it.
struct Plan<'a> {
    rule: &'a Rule,
    facts: &'a Facts,
    h: &'a Household,
    dollars: i128,
    loonies: i128,
}

/// What the trades so far have changed, and those trades.
struct Now {
    /// By account.
    dollars: Vec<i128>,
    loonies: Vec<i128>,
    /// By place in the household's lots.
    left: Vec<i128>,
    /// What all of its lots are worth, and its stocks.
    worth: i128,
    stocks: i128,
    /// By asset, whether buying it would waste a loss (`Plan.wastes`).
    wastes: Vec<bool>,
    trades: Vec<Trade>,
}

/// A lot that may be sold.
#[derive(Clone, Copy)]
struct Offer {
    place: usize,
    wasted: bool,
    far: i128,
}

impl Plan<'_> {
    fn now(&self) -> Now {
        let h = self.h;
        let mut now = Now {
            dollars: Vec::with_capacity(h.owns.len()),
            loonies: Vec::with_capacity(h.owns.len()),
            left: Vec::with_capacity(h.lots.len()),
            worth: 0,
            stocks: 0,
            wastes: vec![false; h.market.sell.len()],
            trades: Vec::new(),
        };
        let mut a = 0;
        while a < h.owns.len() {
            now.dollars.push(int(h.owns[a][DOLLAR]));
            now.loonies.push(int(h.owns[a][LOONIE]));
            a += 1;
        }
        let mut i = 0;
        while i < h.lots.len() {
            now.left.push(int(h.lots[i].left));
            self.count(&mut now, h.lots[i].asset, int(h.lots[i].left));
            i += 1;
        }
        // A month ago is this year or the last.
        let mut year = h.years.len().saturating_sub(2);
        while year < h.years.len() {
            let sales = &h.years[year].sales;
            let mut i = 0;
            while i < sales.len() {
                if sales[i].us < 0 && h.month <= sales[i].month + 1 && self.taxed(sales[i].account)
                {
                    now.wastes[sales[i].asset] = true;
                }
                i += 1;
            }
            year += 1;
        }
        now
    }

    /// So many more shares of an asset, or below zero, fewer.
    fn count(&self, now: &mut Now, x: Asset, shares: i128) {
        now.worth += shares * self.sell_price(x);
        if self.rule.is_stock[x] {
            now.stocks += shares * self.sell_price(x);
        }
    }

    fn sell_price(&self, x: Asset) -> i128 {
        int(self.h.market.sell[x])
    }

    fn buy_price(&self, x: Asset) -> i128 {
        int(self.h.market.buy[x])
    }

    fn taxed(&self, a: Account) -> bool {
        matches!(self.facts.wrapper[a], Wrapper::Ordinary)
    }

    /// Whether an asset was bought within the month (`Facts.barred`).
    fn barred(&self, x: Asset) -> bool {
        self.h.month <= self.h.bought[x] + 1
    }

    fn spare(&self, now: &Now, a: Account) -> i128 {
        let cash = now.dollars[a] * CENT + now.loonies[a] * self.sell_price(LOONIE);
        if a == self.rule.bank {
            cash - self.dollars * CENT - self.loonies * self.buy_price(LOONIE)
        } else {
            cash
        }
    }

    /// What all of its accounts can spare.
    fn spares(&self, now: &Now) -> i128 {
        let mut sum = 0;
        let mut i = 0;
        while i < self.rule.accounts.len() {
            sum += self.spare(now, self.rule.accounts[i]);
            i += 1;
        }
        sum
    }

    /// The cents the bank is short of, or 0.
    fn short(&self, now: &Now) -> i128 {
        up(-self.spare(now, self.rule.bank), CENT)
    }

    fn wealth(&self, now: &Now) -> i128 {
        now.worth + self.spares(now)
    }

    /// In millionths.
    fn lacks(&self, now: &Now) -> i128 {
        self.rule.target * self.wealth(now) - now.stocks * WHOLE
    }

    fn offer(&self, place: usize, lot: &Lot) -> Offer {
        let worth = int(lot.bought) * self.sell_price(lot.asset);
        let cost = int(lot.cost) * CENT;
        if !self.taxed(lot.account) {
            return Offer {
                place,
                wasted: false,
                far: 0,
            };
        }
        Offer {
            place,
            wasted: worth < cost && self.barred(lot.asset),
            far: larger(worth - cost, cost - worth) * BILLION / worth,
        }
    }

    /// The lots it may sell, of stocks or of the rest, and of one account or of all.
    /// One that would fetch nothing is not sold.
    fn offers(&self, now: &Now, from: Option<Account>, stocks: bool) -> Vec<Offer> {
        let mut all = Vec::with_capacity(now.left.len());
        let mut i = 0;
        while i < now.left.len() {
            let lot = &self.h.lots[i];
            if now.left[i] > 0
                && self.rule.is_stock[lot.asset] == stocks
                && among(from, lot.account)
                && self.sell_price(lot.asset) > 0
            {
                all.push(self.offer(i, lot));
            }
            i += 1;
        }
        all
    }

    /// **Sell what changes least for tax** (`Plan.sell`), until it fetches `enough`
    /// cents.
    fn sell(&self, now: &mut Now, mut enough: i128, from: Option<Account>, stocks: bool) {
        if enough <= 0 {
            return;
        }
        let offers = self.offers(now, from, stocks);
        while enough > 0 {
            let Some(offer) = nearest(&offers, &now.left) else {
                return;
            };
            enough -= self.sell_lot(now, offer.place, enough);
        }
    }

    /// Sell of a lot what fetches `enough` cents, or all of it. What it fetched.
    fn sell_lot(&self, now: &mut Now, place: usize, enough: i128) -> i128 {
        let lot = &self.h.lots[place];
        let price = self.sell_price(lot.asset);
        let shares = smaller(now.left[place], up(enough * CENT, price));
        let taken = shares * price / CENT;
        now.left[place] -= shares;
        self.count(now, lot.asset, -shares);
        now.dollars[lot.account] += taken;
        if taken * int(lot.bought) < shares * int(lot.cost)
            && self.taxed(lot.account)
            && !self.barred(lot.asset)
        {
            now.wastes[lot.asset] = true;
        }
        let a = lot.account;
        now.push(
            Word::Sell(lot.purchase),
            (a, lot.asset, shares),
            (a, DOLLAR, taken),
        );
        taken
    }

    fn restore(&self, now: &mut Now) {
        let lacks = self.lacks(now);
        if larger(lacks, -lacks) <= self.rule.drift * self.wealth(now) {
            return;
        }
        if lacks < 0 {
            self.sell(now, up(-lacks, CENT * WHOLE), None, true);
        } else {
            let short = lacks - self.spares(now) * WHOLE;
            self.sell(now, up(short, CENT * WHOLE), None, false);
        }
    }

    fn raise(&self, now: &mut Now, a: Account, stocks: bool) {
        let has = if a == self.rule.bank {
            0
        } else {
            now.dollars[a]
        };
        self.sell(now, self.short(now) - has, Some(a), stocks);
    }

    fn hand(&self, now: &mut Now, a: Account) {
        if a != self.rule.bank {
            let n = smaller(self.short(now), now.dollars[a]);
            now.swap(Word::Move, (a, DOLLAR, n), (self.rule.bank, DOLLAR, n));
        }
    }

    fn exchange(&self, now: &mut Now, a: Account) {
        let keeps = if a == self.rule.bank { self.loonies } else { 0 };
        let short = keeps - now.loonies[a];
        if short > 0 {
            let price = self.buy_price(LOONIE);
            let n = smaller(short, now.dollars[a] * CENT / price);
            now.swap(
                Word::Other(0),
                (a, DOLLAR, up(n * price, CENT)),
                (a, LOONIE, n),
            );
        } else {
            let taken = -short * self.sell_price(LOONIE) / CENT;
            now.swap(Word::Other(0), (a, LOONIE, -short), (a, DOLLAR, taken));
        }
    }

    fn invest(&self, now: &mut Now, a: Account) {
        let spare = self.spare(now, a) * WHOLE;
        let given = self.buy(now, a, self.rule.stock, smaller(spare, self.lacks(now)));
        self.buy(now, a, self.rule.bond, spare - given * CENT * WHOLE);
    }

    /// Buy what `money`, in millionths, pays for. What it cost.
    fn buy(&self, now: &mut Now, a: Account, x: Asset, money: i128) -> i128 {
        if now.wastes[x] || money <= 0 {
            return 0;
        }
        let price = self.buy_price(x);
        let n = money / (price * WHOLE);
        let given = up(n * price, CENT);
        self.count(now, x, n);
        now.dollars[a] -= given;
        now.push(Word::Buy, (a, DOLLAR, given), (a, x, n));
        given
    }
}

/// So much of an asset in an account.
type Part = (Account, Asset, i128);

impl Now {
    /// Money for money.
    fn swap(&mut self, word: Word, give: Part, take: Part) {
        self.add(give.0, give.1, -give.2);
        self.add(take.0, take.1, take.2);
        self.push(word, give, take);
    }

    fn add(&mut self, a: Account, x: Asset, n: i128) {
        if x == DOLLAR {
            self.dollars[a] += n;
        } else {
            self.loonies[a] += n;
        }
    }

    /// A trade that gives nothing is none.
    fn push(&mut self, word: Word, give: Part, take: Part) {
        if give.2 > 0 {
            self.trades.push(Trade {
                word,
                payer: give.0,
                give: give.1,
                given: give.2 as u128,
                into: take.0,
                take: take.1,
                taken: take.2 as u128,
            });
        }
    }
}

/// The offer with shares left to sell first: a loss that would be wasted last, and
/// then the nearest its cost, and then the oldest.
fn nearest(offers: &[Offer], left: &[i128]) -> Option<Offer> {
    let mut best: Option<Offer> = None;
    let mut i = 0;
    while i < offers.len() {
        if left[offers[i].place] > 0 && first(offers[i], best) {
            best = Some(offers[i]);
        }
        i += 1;
    }
    best
}

fn first(a: Offer, best: Option<Offer>) -> bool {
    match best {
        None => true,
        Some(b) if a.wasted == b.wasted => a.far < b.far,
        Some(b) => b.wasted,
    }
}

fn among(from: Option<Account>, a: Account) -> bool {
    match from {
        Some(only) => a == only,
        None => true,
    }
}

pub(crate) fn larger(a: i128, b: i128) -> i128 {
    if a < b {
        b
    } else {
        a
    }
}

pub(crate) fn smaller(a: i128, b: i128) -> i128 {
    if a < b {
        a
    } else {
        b
    }
}

/// So much divided and rounded up, or 0 if it is below that.
fn up(n: i128, by: i128) -> i128 {
    if n <= 0 {
        0
    } else {
        (n - 1) / by + 1
    }
}

/// An amount, which may then be subtracted from.
fn int(n: u128) -> i128 {
    assert!(n <= i128::MAX as u128);
    n as i128
}
