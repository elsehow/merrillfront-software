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
#[derive(Clone)]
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
    r: &Rule,
    facts: &Facts,
    h: &Household,
    owed: &[Bill],
    spends: &[(Word, Asset, u128)],
) -> Vec<Trade> {
    let needs = [needs(owed, spends, DOLLAR), needs(owed, spends, LOONIE)];
    let mut now = start(r, h, needs);
    restore(r, facts, h, &mut now);
    let mut i = 0;
    while i < r.givers.len() {
        raise(r, facts, h, &mut now, r.givers[i], false);
        raise(r, facts, h, &mut now, r.givers[i], true);
        hand(r, h, &mut now, r.givers[i]);
        i += 1;
    }
    let mut i = 0;
    while i < r.accounts.len() {
        exchange(r, h, &mut now, r.accounts[i]);
        i += 1;
    }
    let mut i = 0;
    while i < r.accounts.len() {
        invest(r, h, &mut now, r.accounts[i]);
        i += 1;
    }
    now.trades
}

/// The cash the bank must keep; what the trades so far have changed; and those
/// trades.
struct Now {
    needs: [i128; 2],
    /// By account.
    dollars: Vec<i128>,
    loonies: Vec<i128>,
    /// By place in the household's lots.
    left: Vec<i128>,
    /// What all of its lots are worth, and its stocks.
    worth: i128,
    stocks: i128,
    trades: Vec<Trade>,
}

/// A lot that may be sold: its place, and how far it is from its cost.
#[derive(Clone, Copy)]
struct Offer {
    place: usize,
    far: i128,
}

fn start(r: &Rule, h: &Household, needs: [i128; 2]) -> Now {
    let mut now = Now {
        needs,
        dollars: Vec::with_capacity(h.owns.len()),
        loonies: Vec::with_capacity(h.owns.len()),
        left: Vec::with_capacity(h.lots.len()),
        worth: 0,
        stocks: 0,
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
        count(r, h, &mut now, h.lots[i].asset, int(h.lots[i].left));
        i += 1;
    }
    now
}

/// So many more shares of an asset, or below zero, fewer.
fn count(r: &Rule, h: &Household, now: &mut Now, x: Asset, shares: i128) {
    now.worth += shares * sell_price(h, x);
    if r.is_stock[x] {
        now.stocks += shares * sell_price(h, x);
    }
}

fn sell_price(h: &Household, x: Asset) -> i128 {
    int(h.market.sell[x])
}

fn buy_price(h: &Household, x: Asset) -> i128 {
    int(h.market.buy[x])
}

fn taxed(facts: &Facts, a: Account) -> bool {
    matches!(facts.wrapper[a], Wrapper::Ordinary)
}

fn spare(r: &Rule, h: &Household, now: &Now, a: Account) -> i128 {
    let cash = now.dollars[a] * CENT + now.loonies[a] * sell_price(h, LOONIE);
    if a == r.bank {
        cash - now.needs[DOLLAR] * CENT - now.needs[LOONIE] * buy_price(h, LOONIE)
    } else {
        cash
    }
}

/// What all of its accounts can spare.
fn spares(r: &Rule, h: &Household, now: &Now) -> i128 {
    let mut sum = 0;
    let mut i = 0;
    while i < r.accounts.len() {
        sum += spare(r, h, now, r.accounts[i]);
        i += 1;
    }
    sum
}

/// The cents the bank is short of, or 0.
fn short(r: &Rule, h: &Household, now: &Now) -> i128 {
    up(-spare(r, h, now, r.bank), CENT)
}

fn wealth(r: &Rule, h: &Household, now: &Now) -> i128 {
    now.worth + spares(r, h, now)
}

/// In millionths.
fn lacks(r: &Rule, h: &Household, now: &Now) -> i128 {
    r.target * wealth(r, h, now) - now.stocks * WHOLE
}

/// How far a lot is from its cost, in billionths of its price: what selling it
/// changes for tax. In a plan, nothing.
fn far(facts: &Facts, h: &Household, lot: &Lot) -> i128 {
    if !taxed(facts, lot.account) {
        return 0;
    }
    let worth = int(lot.bought) * sell_price(h, lot.asset);
    let cost = int(lot.cost) * CENT;
    larger(worth - cost, cost - worth) * BILLION / worth
}

/// The lots it may sell, of stocks or of the rest, and of one account or of all.
/// One that would fetch nothing is not sold.
fn offers(
    r: &Rule,
    facts: &Facts,
    h: &Household,
    now: &Now,
    from: Option<Account>,
    stocks: bool,
) -> Vec<Offer> {
    let mut all = Vec::with_capacity(now.left.len());
    let mut i = 0;
    while i < now.left.len() {
        let lot = &h.lots[i];
        if now.left[i] > 0
            && r.is_stock[lot.asset] == stocks
            && among(from, lot.account)
            && sell_price(h, lot.asset) > 0
        {
            all.push(Offer {
                place: i,
                far: far(facts, h, lot),
            });
        }
        i += 1;
    }
    all
}

/// **Sell what changes least for tax** (`Plan.sell`), until it fetches `enough`
/// cents.
fn sell(
    r: &Rule,
    facts: &Facts,
    h: &Household,
    now: &mut Now,
    mut enough: i128,
    from: Option<Account>,
    stocks: bool,
) {
    if enough <= 0 {
        return;
    }
    let offers = offers(r, facts, h, now, from, stocks);
    while enough > 0 {
        let Some(offer) = nearest(&offers, &now.left) else {
            return;
        };
        enough -= sell_lot(r, h, now, offer.place, enough);
    }
}

/// Sell of a lot what fetches `enough` cents, or all of it. What it fetched.
fn sell_lot(r: &Rule, h: &Household, now: &mut Now, place: usize, enough: i128) -> i128 {
    let lot = &h.lots[place];
    let price = sell_price(h, lot.asset);
    let shares = smaller(now.left[place], up(enough * CENT, price));
    let taken = shares * price / CENT;
    now.left[place] -= shares;
    count(r, h, now, lot.asset, -shares);
    now.dollars[lot.account] += taken;
    let a = lot.account;
    now.push(
        Word::Sell(lot.purchase),
        (a, lot.asset, shares),
        (a, DOLLAR, taken),
    );
    taken
}

fn restore(r: &Rule, facts: &Facts, h: &Household, now: &mut Now) {
    let lacks = lacks(r, h, now);
    if larger(lacks, -lacks) <= r.drift * wealth(r, h, now) {
        return;
    }
    if lacks < 0 {
        sell(r, facts, h, now, up(-lacks, CENT * WHOLE), None, true);
    } else {
        let short = lacks - spares(r, h, now) * WHOLE;
        sell(r, facts, h, now, up(short, CENT * WHOLE), None, false);
    }
}

fn raise(r: &Rule, facts: &Facts, h: &Household, now: &mut Now, a: Account, stocks: bool) {
    let has = if a == r.bank { 0 } else { now.dollars[a] };
    sell(r, facts, h, now, short(r, h, now) - has, Some(a), stocks);
}

fn hand(r: &Rule, h: &Household, now: &mut Now, a: Account) {
    if a != r.bank {
        let n = smaller(short(r, h, now), now.dollars[a]);
        now.swap(Word::Move, (a, DOLLAR, n), (r.bank, DOLLAR, n));
    }
}

fn exchange(r: &Rule, h: &Household, now: &mut Now, a: Account) {
    let keeps = if a == r.bank { now.needs[LOONIE] } else { 0 };
    let short = keeps - now.loonies[a];
    if short > 0 {
        let price = buy_price(h, LOONIE);
        let n = smaller(short, now.dollars[a] * CENT / price);
        now.swap(
            Word::Other(0),
            (a, DOLLAR, up(n * price, CENT)),
            (a, LOONIE, n),
        );
    } else {
        let taken = -short * sell_price(h, LOONIE) / CENT;
        now.swap(Word::Other(0), (a, LOONIE, -short), (a, DOLLAR, taken));
    }
}

fn invest(r: &Rule, h: &Household, now: &mut Now, a: Account) {
    let spare = spare(r, h, now, a) * WHOLE;
    let given = buy(r, h, now, a, r.stock, smaller(spare, lacks(r, h, now)));
    buy(r, h, now, a, r.bond, spare - given * CENT * WHOLE);
}

/// Buy what `money`, in millionths, pays for. What it cost.
fn buy(r: &Rule, h: &Household, now: &mut Now, a: Account, x: Asset, money: i128) -> i128 {
    if money <= 0 {
        return 0;
    }
    let price = buy_price(h, x);
    let n = money / (price * WHOLE);
    let given = up(n * price, CENT);
    count(r, h, now, x, n);
    now.dollars[a] -= given;
    now.push(Word::Buy, (a, DOLLAR, given), (a, x, n));
    given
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

/// The offer with shares left that is nearest its cost, and of those the oldest.
fn nearest(offers: &[Offer], left: &[i128]) -> Option<Offer> {
    let mut best: Option<Offer> = None;
    let mut i = 0;
    while i < offers.len() {
        if left[offers[i].place] > 0 && nearer(offers[i], best) {
            best = Some(offers[i]);
        }
        i += 1;
    }
    best
}

fn nearer(a: Offer, best: Option<Offer>) -> bool {
    match best {
        Some(b) => a.far < b.far,
        None => true,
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
