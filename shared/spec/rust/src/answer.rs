//! The household's whole answer to one request: its basket, once the lots that
//! could only be sold at a loss the wash-sale rules bar are held back.
//!
//! [`answer`] first holds back the lots that could be at such a loss even when
//! their order's minimum commission falls on others, and asks `decide`. When a
//! sale of that basket would still be at one, it holds back every lot that
//! could be when its smallest sale bears the whole minimum, and asks again: no
//! sale can then be. `../Merrillfront/Simulator/Funding/HouseholdAnswer.lean`
//! proves both.
//!
//! No function here can panic or overflow.

use crate::basket::{bars, near, Bought, HeldLot, Related};
use crate::broker_cash::{self, Charges};
use crate::choice::{could_lose, Offer, Sold};
use crate::decide::{decide, orders, Answer, Decision, Request};

/// What the wash-sale rules read of a lot that may be sold: its security and
/// pool as they number them, and the cents its smallest sale is to bring after
/// its charges for no sale of it to be at a loss, in US dollars and in Canadian.
#[derive(Clone, Copy)]
pub struct Watched {
    pub lot: HeldLot,
    pub needs: (u64, u64),
}

/// What bars a loss.
pub struct Gate {
    /// Each lot of the request's sleeves, in its order.
    pub bonds: Vec<Watched>,
    pub stocks: Vec<Watched>,
    /// The household's lots, or those acquired near today, and which security
    /// replaces which.
    pub near: Vec<HeldLot>,
    pub related: Vec<Related>,
    pub today: u64,
    pub window: u64,
    /// The two funds of the taxable account, and what the sheltered accounts
    /// buy.
    pub stock_fund: Bought,
    pub bond_fund: Bought,
    pub sheltered: Vec<Bought>,
}

/// A basket, and for each lot whether what it sells of it could be at a loss,
/// in US dollars and in Canadian.
pub struct Chosen {
    pub decision: Decision,
    pub bonds: Vec<(bool, bool)>,
    pub stocks: Vec<(bool, bool)>,
}

/// The answer: a basket, with the one refused before it if any; or why there is
/// none (`decide::Answer`).
pub enum Answered {
    Basket(Chosen, Option<Chosen>),
    Unfit,
    Charges,
    TooLarge,
}

/// The answer to one asking: the request as it was, what was chosen, and
/// whether a sale of it is at a barred loss.
enum Asking {
    Basket(Request, Chosen, bool),
    Unfit,
    Charges,
    TooLarge,
}

/// What this run buys, or may buy: the sheltered accounts' purchases, and each
/// fund of the taxable account that is `bought`.
pub(crate) fn buys(gate: &Gate, stock: bool, bonds: bool) -> Vec<Bought> {
    let mut all: Vec<Bought> = Vec::new();
    let mut i = 0;
    while i < gate.sheltered.len() {
        all.push(gate.sheltered[i]);
        i += 1;
    }
    if stock {
        all.push(gate.stock_fund);
    }
    if bonds {
        all.push(gate.bond_fund);
    }
    all
}

/// The units of the smallest sale of a lot: one share, or all of it when it has
/// less.
fn smallest(unit: u64, left: u64) -> u64 {
    if left < unit {
        left
    } else {
        unit
    }
}

/// Whether some sale of a lot of `left` units at `price` could be at a loss,
/// its smallest one of `pieces` such in its order; or bearing none of the
/// minimum commission, when `pieces` is none.
fn loses(
    charges: &Charges,
    price: u128,
    left: u64,
    needs: (u64, u64),
    pieces: Option<u64>,
) -> (bool, bool) {
    let units = smallest(charges.unit, left);
    match price.checked_mul(units as u128) {
        Some(worth) => could_lose(Sold { units, worth }, pieces, charges, needs),
        None => (true, true),
    }
}

/// Whether a loss on the lot, in either country, is barred beside `buys`.
fn barred(gate: &Gate, buys: &[Bought], lot: HeldLot, lost: (bool, bool)) -> bool {
    (lost.0 || lost.1)
        && bars(
            lot,
            lost.1,
            &gate.near,
            buys,
            &gate.related,
            gate.today,
            gate.window,
        )
}

/// Whether a lot of `left` units at `price` is held back: some sale of it could
/// be at a loss that is barred beside what this run `may` buy, its smallest
/// bearing the whole minimum commission `alone` or none of it.
pub fn held_back(
    charges: &Charges,
    gate: &Gate,
    may: &[Bought],
    price: u128,
    left: u64,
    watched: Watched,
    alone: bool,
) -> bool {
    let pieces = if alone { Some(1) } else { None };
    let lost = loses(charges, price, left, watched.needs, pieces);
    barred(gate, may, watched.lot, lost)
}

/// `size`, or the size of a list that has a place `at`.
fn reaching(size: usize, at: usize) -> usize {
    if at < size || at == usize::MAX {
        size
    } else {
        at + 1
    }
}

/// The sizes of a list by security and of one by pool that have places for the
/// `watched` lots.
fn sizes(watched: &[Watched]) -> (usize, usize) {
    let (mut securities, mut pools) = (0, 0);
    let mut i = 0;
    while i < watched.len() {
        securities = reaching(securities, watched[i].lot.security);
        pools = reaching(pools, watched[i].lot.pool);
        i += 1;
    }
    (securities, pools)
}

/// Whether a loss in Canada on a lot of `pool` is barred by the pool alone: by a
/// purchase of it beside `buys`, or by a lot of it acquired near today.
fn pool_barred(gate: &Gate, buys: &[Bought], pool: usize) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < buys.len() {
        if buys[i].pool == pool {
            found = true;
        }
        i += 1;
    }
    let mut j = 0;
    while j < gate.near.len() {
        let lot = gate.near[j];
        if lot.pool == pool && near(lot.day, gate.today, gate.window) {
            found = true;
        }
        j += 1;
    }
    found
}

/// Whether a loss is barred beside `buys` by a lot's security, for each of
/// `count` securities.
fn securities_barred(gate: &Gate, buys: &[Bought], count: usize) -> Vec<bool> {
    let mut all: Vec<bool> = Vec::with_capacity(count);
    let mut security = 0;
    while security < count {
        let lot = HeldLot {
            security,
            pool: 0,
            day: gate.today,
        };
        let bar = bars(
            lot,
            false,
            &gate.near,
            buys,
            &gate.related,
            gate.today,
            gate.window,
        );
        all.push(bar);
        security += 1;
    }
    all
}

/// Whether a loss is barred beside `buys` by a lot's pool, for each of `count`
/// pools.
fn pools_barred(gate: &Gate, buys: &[Bought], count: usize) -> Vec<bool> {
    let mut all: Vec<bool> = Vec::with_capacity(count);
    let mut pool = 0;
    while pool < count {
        all.push(pool_barred(gate, buys, pool));
        pool += 1;
    }
    all
}

/// Whether `list` says that nothing at `at` is barred.
fn clear(list: &[bool], at: usize) -> bool {
    at < list.len() && !list[at]
}

/// `offers` with nothing left of each lot held back, which so keeps its security
/// from being sold entire.
fn held(
    charges: &Charges,
    gate: &Gate,
    may: &[Bought],
    offers: &[Offer],
    watched: &[Watched],
    alone: bool,
) -> Option<Vec<Offer>> {
    if watched.len() != offers.len() {
        return None;
    }
    // What bars a loss is asked once a security and once a pool, not once a lot.
    let (count, pools) = sizes(watched);
    let securities = securities_barred(gate, may, count);
    let pools = pools_barred(gate, may, pools);
    let mut all: Vec<Offer> = Vec::with_capacity(offers.len());
    let mut i = 0;
    while i < offers.len() {
        let lot = offers[i];
        let of = watched[i].lot;
        let free = clear(&securities, of.security) && clear(&pools, of.pool);
        let offer =
            if !free && held_back(charges, gate, may, lot.price, lot.left, watched[i], alone) {
                Offer {
                    left: 0,
                    entire: false,
                    ..lot
                }
            } else {
                lot
            };
        all.push(offer);
        i += 1;
    }
    Some(all)
}

/// How many of its smallest sales the order of a sold lot comes to, at the
/// least; one, when it is to bear the whole minimum `alone`.
fn pieces(unit: u64, lot: Offer, orders: &[Sold], alone: bool) -> Option<u64> {
    if alone {
        return Some(1);
    }
    let piece = smallest(unit, lot.left);
    if piece == 0 || lot.security >= orders.len() {
        return Some(0);
    }
    Some(orders[lot.security].units / piece)
}

/// Whether the `sold` units of a lot, in those `orders`, could be at a loss.
fn risk(
    charges: &Charges,
    lot: Offer,
    needs: (u64, u64),
    sold: u64,
    orders: &[Sold],
    alone: bool,
) -> (bool, bool) {
    if sold == 0 {
        return (false, false);
    }
    let pieces = pieces(charges.unit, lot, orders, alone);
    loses(charges, lot.price, lot.left, needs, pieces)
}

/// Whether what is `sold` of each lot could be at a loss (`risk`).
fn risks(
    charges: &Charges,
    offers: &[Offer],
    watched: &[Watched],
    sold: &[u64],
    orders: &[Sold],
    alone: bool,
) -> Option<Vec<(bool, bool)>> {
    if watched.len() != offers.len() || sold.len() != offers.len() {
        return None;
    }
    let mut all: Vec<(bool, bool)> = Vec::with_capacity(offers.len());
    let mut i = 0;
    while i < offers.len() {
        all.push(risk(
            charges,
            offers[i],
            watched[i].needs,
            sold[i],
            orders,
            alone,
        ));
        i += 1;
    }
    Some(all)
}

/// Whether some lot is at a loss that is barred beside `buys`.
fn refused(gate: &Gate, buys: &[Bought], watched: &[Watched], lost: &[(bool, bool)]) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < watched.len() && i < lost.len() {
        if barred(gate, buys, watched[i].lot, lost[i]) {
            found = true;
        }
        i += 1;
    }
    found
}

/// Whether a fund that has a quote is bought.
pub(crate) fn buys_some(
    quote: Option<broker_cash::Quote>,
    bought: Option<broker_cash::Bought>,
) -> bool {
    match bought {
        Some(bought) => quote.is_some() && bought.shares > 0,
        None => false,
    }
}

/// What was decided of `r`, with the losses it could make, and whether one is
/// barred.
fn checked(r: &Request, gate: &Gate, decision: Decision, alone: bool) -> Option<(Chosen, bool)> {
    let cash = &decision.cash;
    let Some(orders) = orders(r, &cash.sold_bonds, &cash.sold_stocks) else {
        return None;
    };
    let sold = &cash.sold_bonds;
    let Some(bonds) = risks(
        &r.settings.charges,
        &r.bonds,
        &gate.bonds,
        sold,
        &orders,
        alone,
    ) else {
        return None;
    };
    let sold = &cash.sold_stocks;
    let Some(stocks) = risks(
        &r.settings.charges,
        &r.stocks,
        &gate.stocks,
        sold,
        &orders,
        alone,
    ) else {
        return None;
    };
    let bills = &decision.purchases.bills;
    let stock = buys_some(r.stock_fund, bills.stock);
    let bond = buys_some(r.bond_fund, bills.bonds);
    let bought = buys(gate, stock, bond);
    let bad = refused(gate, &bought, &gate.bonds, &bonds)
        || refused(gate, &bought, &gate.stocks, &stocks);
    let chosen = Chosen {
        decision,
        bonds,
        stocks,
    };
    Some((chosen, bad))
}

/// `r` with other lots, and those it had.
fn exchanged(
    r: Request,
    bonds: Vec<Offer>,
    stocks: Vec<Offer>,
) -> (Request, Vec<Offer>, Vec<Offer>) {
    let mut r = r;
    let had_bonds = r.bonds;
    let had_stocks = r.stocks;
    r.bonds = bonds;
    r.stocks = stocks;
    (r, had_bonds, had_stocks)
}

/// The basket once the lots are held back that could be at a barred loss, their
/// smallest sale bearing the whole minimum commission `alone` or none of it.
fn ask(r: Request, gate: &Gate, alone: bool) -> Asking {
    let charges = &r.settings.charges;
    let may = buys(gate, r.stock_fund.is_some(), r.bond_fund.is_some());
    let Some(bonds) = held(charges, gate, &may, &r.bonds, &gate.bonds, alone) else {
        return Asking::TooLarge;
    };
    let Some(stocks) = held(charges, gate, &may, &r.stocks, &gate.stocks, alone) else {
        return Asking::TooLarge;
    };
    let (r, bonds, stocks) = exchanged(r, bonds, stocks);
    match decide(r) {
        Answer::Basket(r, decision) => match checked(&r, gate, decision, alone) {
            Some((chosen, bad)) => {
                let (r, _, _) = exchanged(r, bonds, stocks);
                Asking::Basket(r, chosen, bad)
            }
            None => Asking::TooLarge,
        },
        Answer::Unfit => Asking::Unfit,
        Answer::Charges => Asking::Charges,
        Answer::TooLarge => Asking::TooLarge,
    }
}

/// The answer, when the basket `first` was refused.
fn again(r: Request, gate: &Gate, first: Chosen) -> Answered {
    match ask(r, gate, true) {
        Asking::Basket(_, chosen, _) => Answered::Basket(chosen, Some(first)),
        Asking::Unfit => Answered::Unfit,
        Asking::Charges => Answered::Charges,
        Asking::TooLarge => Answered::TooLarge,
    }
}

/// The household's answer to `request`.
pub fn answer(request: Request, gate: &Gate) -> Answered {
    match ask(request, gate, false) {
        Asking::Basket(r, chosen, bad) => {
            if bad {
                again(r, gate, chosen)
            } else {
                Answered::Basket(chosen, None)
            }
        }
        Asking::Unfit => Answered::Unfit,
        Asking::Charges => Answered::Charges,
        Asking::TooLarge => Answered::TooLarge,
    }
}
