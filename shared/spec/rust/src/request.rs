//! What a month asks of the household's rule, built from the ledger itself.
//!
//! [`request`] reads the lots, the accounts, the quotes and the price level the
//! ledger holds, and states them to `decide` with the household's settings: no
//! figure of the household is told. A month that reviews the mix or is short of
//! cash offers every lot, each sleeve's in the order a walk reaches them; another
//! sells nothing, and offers none. No fund that a recent loss bars is bought. The
//! lots that a barred loss holds back are `answer`'s to take out.
//! `../Merrillfront/Simulator/Ledger/Request.lean` states what a request says of
//! the ledger and proves that this one says it.
//!
//! A pool of the ledger is a security here and an account keeps its place, the
//! taxable one as an account that holds nothing. The household's stock is of one
//! company, so the steps for companies have nothing to compare.
//!
//! No function here can panic or overflow while each sleeve's units fit.
#![allow(clippy::question_mark, clippy::ptr_arg, clippy::vec_init_then_push)]

use crate::basket::{is_related, near, Related, MILLION, REPLACEMENT_DAYS};
use crate::broker_cash::{limit_price, narrow, Charges, Quote};
use crate::choice::{rank, reached_before, up, Lot, Offer, Settings, Sheltered, CENT};
use crate::companies::{Companies, Terms as Review, WHOLE};
use crate::decide::Request;
use crate::ledger::{self, day_of, month_at, month_of, Ledger};
use crate::lots::{shard, total_units, Inherit, SaleDay, Scheduling, Sleeve, Terms as _, Ticket};
use crate::postings::{worth, Account, Fault, BOND, RATE, STOCK};
use crate::rounding::nearest;

/// The rule's share units in a share.
pub const SHARE: u64 = 1_000_000_000;
/// The rule's units in a ten-thousandth of a share, the least part of a share a
/// lot is stated in.
pub(crate) const LEAST: u64 = 100_000;
/// The decimal places of a share's price in dollars: a quote times the ticks of
/// its pool.
const PRICE_PLACES: u32 = 14;
/// The decimal places of a price level.
const LEVEL_PLACES: u32 = 12;
/// A cent in millionths of a dollar at a price level.
const LEVEL_CENT: u128 = 10_000 * RATE;
/// A millionth of a dollar at a price level, in the rule's unit of money.
const LEVEL_MONEY: u128 = 100_000;

/// The household's rule as its policy states it, in the dollars of the opening.
#[derive(Clone, Debug)]
pub struct Rule {
    /// Its band and target, its charges, whether it invests spare cash, and its
    /// orders of accounts, by their places in the ledger. A month gives `keep`.
    pub settings: Settings,
    /// The cash to keep and the least order, in millionths of a dollar.
    pub reserve: u64,
    pub order: u64,
    /// The most an excess sale may cost, the least part of it that is excess and
    /// the cost of trading, as `companies::Terms` has them.
    pub price: u64,
    pub floor: u64,
    pub trading: u64,
    /// A purchase's limit over its mark, and its decimal places.
    pub limit: u128,
    pub limit_scale: u32,
    /// The calendar months that review the mix, January first.
    pub review: [bool; 12],
    /// By pool, the ticks in a share: the ledger's units in a ten-thousandth of
    /// one.
    pub ticks: Vec<u64>,
    /// By account, the securities of its stock and bond funds. A pool is the
    /// security of its own number, and a fund that is no pool has a higher one.
    pub funds: Vec<[usize; 2]>,
    /// Which security replaces which: a loss on `a` bars a purchase of `b`.
    pub related: Vec<Related>,
}

/// `bound`, as far from `to` as it is from `from`, within 0 and one.
fn moved(bound: u32, from: u32, to: u32) -> u32 {
    let up = bound as u64 + to as u64;
    if up <= from as u64 {
        return 0;
    }
    let bound = up - from as u64;
    if bound < MILLION as u64 {
        bound as u32
    } else {
        MILLION
    }
}

/// The rule's settings in a month that aims at `target` and needs `needed`
/// cents beyond the reserve, at the price level `level`.
fn settings(rule: &Rule, level: u64, target: u32, needed: u64) -> Option<Settings> {
    let mut s = rule.settings.clone();
    let from = s.target;
    s.band = [
        moved(s.band[0], from, target),
        moved(s.band[1], from, target),
        moved(s.band[2], from, target),
        moved(s.band[3], from, target),
    ];
    s.target = target;
    let Some(reserve) = narrow(up(rule.reserve as u128 * level as u128, LEVEL_CENT)) else {
        return None;
    };
    let Some(keep) = reserve.checked_add(needed) else {
        return None;
    };
    s.keep = keep;
    let Some(minimum) = s.charges.minimum.checked_mul(level as u128) else {
        return None;
    };
    let Some(per_share) = s.charges.per_share.checked_mul(level as u128) else {
        return None;
    };
    let Some(fee_scale) = s.charges.fee_scale.checked_add(LEVEL_PLACES) else {
        return None;
    };
    s.charges = Charges {
        minimum,
        per_share,
        fee_scale,
        spread: s.charges.spread,
        spread_scale: s.charges.spread_scale,
        unit: SHARE,
    };
    Some(s)
}

/// What a lot of `units` that cost `cost` cents is as the rule reads it, at
/// `place` in its sleeve, when a share of its pool has `ticks`.
fn offer(
    t: &Ticket<Scheduling>,
    (units, cost): (u64, u64),
    ticks: u64,
    quote: u64,
    today: u64,
    place: usize,
) -> Option<Offer> {
    if ticks == 0 || units % ticks != 0 {
        return None;
    }
    let Some(units) = (units / ticks).checked_mul(LEAST) else {
        return None;
    };
    let Some(cost) = (cost as u128).checked_mul(CENT) else {
        return None;
    };
    let price = quote as u128 * ticks as u128;
    let lot = Lot {
        security: t.pool,
        bond: false,
        units,
        price,
        cost,
        short: !SaleDay(today).long(t.metadata.day),
        acquired: t.metadata.day,
    };
    match rank(lot, SHARE, place) {
        Some(rank) => Some(Offer {
            rank,
            security: t.pool,
            price,
            left: units,
            entire: true,
        }),
        None => None,
    }
}

/// The units both owners hold of a lot, and what they cost in US cents.
fn holds<S: Inherit>(records: &Vec<S>, t: &Ticket<Scheduling>) -> Option<(u64, u64)> {
    let book = &records[shard(t.pool)];
    let (first, paid) = book.lot_entry(0, t.holding, t.slot);
    let (second, more) = book.lot_entry(1, t.holding, t.slot);
    match (first.checked_add(second), paid.checked_add(more)) {
        (Some(units), Some(cost)) => Some((units, cost)),
        _ => None,
    }
}

/// Every lot of a sleeve, as the ledger lists them.
fn offers<S: Inherit>(
    sleeve: &Sleeve<S>,
    ticks: &Vec<u64>,
    quote: u64,
    today: u64,
) -> Option<Vec<Offer>> {
    let tickets = &sleeve.index.lots;
    let mut all: Vec<Offer> = Vec::with_capacity(tickets.len());
    let mut i = 0;
    while i < tickets.len() {
        let t = &tickets[i];
        if t.pool >= ticks.len() {
            return None;
        }
        let Some(held) = holds(&sleeve.shards, t) else {
            return None;
        };
        let Some(lot) = offer(t, held, ticks[t.pool], quote, today, i) else {
            return None;
        };
        all.push(lot);
        i += 1;
    }
    Some(all)
}

/// Whether the next lot is the one at `a`'s place `i` rather than at `b`'s `j`.
fn first(offers: &Vec<Offer>, a: &Vec<usize>, i: usize, b: &Vec<usize>, j: usize) -> bool {
    if i >= a.len() {
        false
    } else if j >= b.len() {
        true
    } else {
        reached_before(offers[a[i]].rank, offers[b[j]].rank)
    }
}

/// Two lists of places in the order of a walk, as one.
fn merged(offers: &Vec<Offer>, a: &Vec<usize>, b: &Vec<usize>) -> Vec<usize> {
    let count = a.len() + b.len();
    let mut all: Vec<usize> = Vec::with_capacity(count);
    let (mut i, mut j) = (0, 0);
    while i + j < count {
        if first(offers, a, i, b, j) {
            all.push(a[i]);
            i += 1;
        } else {
            all.push(b[j]);
            j += 1;
        }
    }
    all
}

/// The places `from` and the next of `offers`, in the order of a walk.
fn pair(offers: &Vec<Offer>, from: usize) -> Vec<usize> {
    let next = from + 1;
    let mut two = Vec::with_capacity(2);
    if reached_before(offers[from].rank, offers[next].rank) {
        two.push(from);
        two.push(next);
    } else {
        two.push(next);
        two.push(from);
    }
    two
}

/// The places of the `count` of `offers` from `from` on, in the order of a walk.
fn sorted(offers: &Vec<Offer>, from: usize, count: usize) -> Vec<usize> {
    if count == 0 {
        return Vec::new();
    }
    if count == 1 {
        let mut one = Vec::with_capacity(1);
        one.push(from);
        return one;
    }
    if count == 2 {
        return pair(offers, from);
    }
    let half = count / 2;
    merged(
        offers,
        &sorted(offers, from, half),
        &sorted(offers, from + half, count - half),
    )
}

/// The lots of `offers` at `places`.
fn placed(offers: &Vec<Offer>, places: &Vec<usize>) -> Vec<Offer> {
    let mut all: Vec<Offer> = Vec::with_capacity(places.len());
    let mut i = 0;
    while i < places.len() {
        all.push(offers[places[i]]);
        i += 1;
    }
    all
}

/// The lots of a sleeve in the order of a walk, or none in a month that `sells`
/// nothing.
fn offered<S: Inherit>(
    sleeve: &Sleeve<S>,
    ticks: &Vec<u64>,
    quote: u64,
    today: u64,
    sells: bool,
) -> Option<Vec<Offer>> {
    if !sells {
        return Some(Vec::new());
    }
    match offers(sleeve, ticks, quote, today) {
        Some(all) => Some(placed(&all, &sorted(&all, 0, all.len()))),
        None => None,
    }
}

/// Whether a pool whose last loss is in `losses`, by pool, bars a purchase of
/// `security` today: a loss within the days of a replacement, on the security or
/// on one that it replaces.
fn lost(losses: &Vec<Option<u64>>, related: &Vec<Related>, today: u64, security: usize) -> bool {
    let mut found = false;
    let mut p = 0;
    while p < losses.len() {
        if let Some(day) = losses[p] {
            if near(day, today, REPLACEMENT_DAYS)
                && (p == security || is_related(related, p, security))
            {
                found = true;
            }
        }
        p += 1;
    }
    found
}

/// Whether a recent loss leaves `security` open to purchase today.
fn open<S>(pair: &[Sleeve<S>; 2], rule: &Rule, today: u64, security: usize) -> bool {
    !lost(&pair[STOCK].losses, &rule.related, today, security)
        && !lost(&pair[BOND].losses, &rule.related, today, security)
}

/// An account as the rule reads it: its cash, its funds at the quotes, what is
/// withheld from what leaves it, and which of its funds are `open` to purchase.
/// The taxable account holds nothing here.
fn account(
    a: Account,
    withheld: u64,
    taxable: bool,
    quote: [u64; 2],
    open: (bool, bool),
) -> Option<Sheltered> {
    if taxable {
        return Some(Sheltered {
            cash: 0,
            stock: 0,
            bond: 0,
            withheld: 0,
            buys_stock: false,
            buys_bonds: false,
        });
    }
    match (
        worth(a.units[STOCK], quote[STOCK]),
        worth(a.units[BOND], quote[BOND]),
    ) {
        (Some(stock), Some(bond)) => Some(Sheltered {
            cash: a.cash,
            stock,
            bond,
            withheld,
            buys_stock: open.0,
            buys_bonds: open.1,
        }),
        _ => None,
    }
}

/// Every account, in its place.
fn accounts<S>(
    run: &Ledger<S>,
    terms: &ledger::Terms,
    rule: &Rule,
    today: u64,
) -> Option<Vec<Sheltered>> {
    let held = &run.state.cash.accounts;
    let pair = &run.held.pair;
    let mut all: Vec<Sheltered> = Vec::new();
    let mut a = 0;
    while a < held.len() {
        if a >= terms.withheld.len() || a >= rule.funds.len() {
            return None;
        }
        let [stock, bond] = rule.funds[a];
        let open = (
            open(pair, rule, today, stock),
            open(pair, rule, today, bond),
        );
        let (withheld, _) = terms.withheld[a];
        let Some(one) = account(held[a], withheld, a == terms.taxable, run.quote, open) else {
            return None;
        };
        all.push(one);
        a += 1;
    }
    Some(all)
}

/// The stock of the accounts and all they hold, on top of `stock` and `all`.
fn totals(accounts: &Vec<Sheltered>, stock: u64, all: u64) -> Option<(u64, u64)> {
    let (mut stocks, mut sum) = (stock as u128, all as u128);
    let mut a = 0;
    while a < accounts.len() {
        let one = accounts[a];
        let Some(more) = stocks.checked_add(one.stock as u128) else {
            return None;
        };
        stocks = more;
        let holds = one.cash as u128 + one.stock as u128 + one.bond as u128;
        let Some(more) = sum.checked_add(holds) else {
            return None;
        };
        sum = more;
        a += 1;
    }
    match (narrow(stocks), narrow(sum)) {
        (Some(stock), Some(all)) => Some((stock, all)),
        _ => None,
    }
}

/// The fund that the taxable account's purchases of a sleeve join, a share at
/// the pool's price, with the limit of an order.
fn fund(rule: &Rule, quote: u64, pool: usize) -> Option<Quote> {
    if pool >= rule.ticks.len() {
        return None;
    }
    let mark = quote as u128 * rule.ticks[pool] as u128;
    match limit_price(mark, PRICE_PLACES, rule.limit, rule.limit_scale) {
        Some(limit) => Some(Quote {
            security: 0,
            mark,
            mark_scale: PRICE_PLACES,
            limit,
            most: 0,
        }),
        None => None,
    }
}

/// The one company, wholly.
fn whole() -> Vec<u64> {
    let mut one = Vec::new();
    one.push(WHOLE);
    one
}

/// `count` holdings of the one company alone, none of them its own shares.
fn alike(count: usize) -> (Vec<Vec<u64>>, Vec<Option<usize>>) {
    let mut of: Vec<Vec<u64>> = Vec::new();
    let mut direct: Vec<Option<usize>> = Vec::new();
    let mut i = 0;
    while i < count {
        of.push(whole());
        direct.push(None);
        i += 1;
    }
    (of, direct)
}

/// A household whose stock, of `stock` cents, is of one company, and aims at
/// `target` of all it holds: `pools` securities, each of that company.
fn one_company(pools: usize, stock: u64, all: u64, target: u32) -> Option<Companies> {
    let Some(policy) = nearest(all as u128 * target as u128, MILLION as u128) else {
        return None;
    };
    let Some(policy) = narrow(policy) else {
        return None;
    };
    let (of, direct) = alike(pools);
    let mut has = Vec::new();
    has.push(stock as u128 * WHOLE as u128);
    Some(Companies {
        of,
        direct,
        benchmark: whole(),
        has,
        stock,
        policy,
    })
}

/// The fund of a sleeve for a run that `buys`: none that a recent loss bars.
fn bought<S>(
    run: &Ledger<S>,
    rule: &Rule,
    today: u64,
    sleeve: usize,
    buys: bool,
) -> Option<Option<Quote>> {
    let pool = run.held.pair[sleeve].index.purchase_pool;
    if !buys || !open(&run.held.pair, rule, today, pool) {
        return Some(None);
    }
    match fund(rule, run.quote[sleeve], pool) {
        Some(fund) => Some(Some(fund)),
        None => None,
    }
}

/// Whether a month sells of its lots and whether its taxable account buys: a
/// review does both; another sells when it is short of the cash to `keep`, and
/// buys when it `invests` what is beyond that.
fn turns(review: bool, invests: bool, cash: u64, keep: u64) -> (bool, bool) {
    if review {
        return (true, true);
    }
    (cash < keep, invests && cash > keep)
}

/// [`request`], or nothing when a figure does not fit.
fn ask<S: Inherit>(
    run: &Ledger<S>,
    terms: &ledger::Terms,
    rule: &Rule,
    today: u64,
    target: u32,
    needed: u64,
) -> Option<Request> {
    let (st, quote) = (&run.state, run.quote);
    let (stock, bond) = (&run.held.pair[STOCK], &run.held.pair[BOND]);
    let level = run.level;
    let Some(settings) = settings(rule, level, target, needed) else {
        return None;
    };
    let Some(accounts) = accounts(run, terms, rule, today) else {
        return None;
    };
    let cash = st.cash.accounts[terms.taxable].cash;
    let Some(stocks) = worth(total_units(&stock.index), quote[STOCK]) else {
        return None;
    };
    let Some(bonds) = worth(total_units(&bond.index), quote[BOND]) else {
        return None;
    };
    let Some(taxable) = narrow(cash as u128 + stocks as u128 + bonds as u128) else {
        return None;
    };
    let Some((held, household)) = totals(&accounts, stocks, taxable) else {
        return None;
    };
    let review = rule.review[(month_of(&terms.calendar, month_at(&st.who)) - 1) as usize];
    let (sells, buys) = turns(review, settings.invest_cash, cash, settings.keep);
    let Some(stocks) = offered(stock, &rule.ticks, quote[STOCK], today, sells) else {
        return None;
    };
    let Some(bonds) = offered(bond, &rule.ticks, quote[BOND], today, sells) else {
        return None;
    };
    let Some(stock_fund) = bought(run, rule, today, STOCK, buys) else {
        return None;
    };
    let Some(bond_fund) = bought(run, rule, today, BOND, buys) else {
        return None;
    };
    let (account_funds, _) = alike(accounts.len());
    let Some(companies) = one_company(rule.ticks.len(), held, household, target) else {
        return None;
    };
    let Some(order) = (rule.order as u128 * level as u128).checked_mul(LEVEL_MONEY) else {
        return None;
    };
    Some(Request {
        unit: SHARE,
        settings,
        household,
        stock: held,
        cash,
        review,
        account_funds,
        accounts,
        bonds,
        stocks,
        terms: Review {
            price: rule.price,
            floor: rule.floor,
            trading: rule.trading,
            order,
            cap: None,
            buys: stock_fund.is_some(),
        },
        companies,
        stock_fund,
        bond_fund,
    })
}

/// The first day of the month the ledger is at.
pub(crate) fn today<S>(run: &Ledger<S>, terms: &ledger::Terms) -> Result<u64, Fault> {
    let day = day_of(&terms.calendar, month_at(&run.state.who));
    ledger::first_of(day.year, day.month)
}

/// **What the household asks of its rule in the month the ledger is at**, when
/// it aims at `target` millionths of stock and needs `needed` cents beyond its
/// reserve: its own lots, accounts and cash at the last close's quotes, and its
/// settings at the last close's price level. `today` is the month's first day.
pub fn request<S: Inherit>(
    run: &Ledger<S>,
    terms: &ledger::Terms,
    rule: &Rule,
    today: u64,
    target: u32,
    needed: u64,
) -> Result<Request, Fault> {
    match ask(run, terms, rule, today, target, needed) {
        Some(request) => Ok(request),
        None => Err(Fault::Range),
    }
}
