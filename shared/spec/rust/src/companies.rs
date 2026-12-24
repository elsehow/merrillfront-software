//! What a review sells of its stock when the household's stock is of several
//! companies, each with a target: its part of the benchmark fund.
//!
//! Every step sells one lot, the cheapest there is: the least distance from its
//! cost, with a cost of trading, for each dollar the sale moves the company, or
//! the companies, meant. The band takes no more than it needs, whatever the
//! price, and past the last such lot the lots nearest their cost. Then excess is
//! sold while it is within the price. Whatever is sold of a security for less
//! than an order is worth is then left out, once. What the band is short of
//! after that it sells of the securities still in the basket, in the same way;
//! and only when those run out, of one more, the one that brings the most of
//! what is missing. Last, the companies past their cap are brought back to it,
//! the furthest first, and one that no sale can move is named.
//! `../Merrillfront/Household/OneBasketCompanies.lean` states each step, proves
//! that there is one answer, and that these functions give it.
//!
//! No function here can panic or overflow: one that meets a figure too large
//! gives nothing.

use crate::broker_cash::narrow;
use crate::choice::{joined, sell_down, units_sold, up, Offer, Sold, CENT};

/// The parts in which a weight, a price and a cost of trading state a dollar.
pub const WHOLE: u64 = 1_000_000_000_000;

/// What the household's stock is made of, in cents and in parts of [`WHOLE`].
pub struct Companies {
    /// What a dollar of each security holds of each company.
    pub of: Vec<Vec<u64>>,
    /// The company that a directly held security is; none for a fund.
    pub direct: Vec<Option<usize>>,
    /// The company weights of the benchmark, which the stock fund follows.
    pub benchmark: Vec<u64>,
    /// What the household has of each company before the taxable account sells
    /// stock, in cents times [`WHOLE`].
    pub has: Vec<u128>,
    /// Its stock then, and the stock its policy aims at.
    pub stock: u64,
    pub policy: u64,
}

/// The household's settings for these steps.
#[derive(Clone, Copy)]
pub struct Terms {
    /// The most a sale may cost for each dollar of excess it removes, the least
    /// part of a dollar that must be excess, and the cost of trading a dollar,
    /// in parts of [`WHOLE`].
    pub price: u64,
    pub floor: u64,
    pub trading: u64,
    /// The least worth of an order.
    pub order: u128,
    /// How far from its policy target a company may stay, in cents.
    pub cap: Option<u64>,
    /// Whether the stock fund can be bought: if not, nothing is sold to buy it.
    pub buys: bool,
}

/// What a review sells of each lot, in share units: for the band at first; with
/// what it chose for excess; without the securities of which that is less than
/// an order; with what the band then sells instead; and in all. Then the
/// companies no sale could bring back to the cap.
pub struct Trimmed {
    pub band: Vec<u64>,
    pub chosen: Vec<u64>,
    pub excess: Vec<u64>,
    pub enough: Vec<u64>,
    pub sold: Vec<u64>,
    pub beyond: Vec<bool>,
}

/// `offers` once `sold` units of each are gone.
pub(crate) fn remaining(offers: &[Offer], sold: &[u64]) -> Option<Vec<Offer>> {
    if sold.len() != offers.len() {
        return None;
    }
    let mut left: Vec<Offer> = Vec::new();
    let mut i = 0;
    while i < offers.len() {
        let offer = offers[i];
        let Some(rest) = offer.left.checked_sub(sold[i]) else {
            return None;
        };
        left.push(Offer {
            rank: offer.rank,
            security: offer.security,
            price: offer.price,
            left: rest,
            entire: offer.entire,
        });
        i += 1;
    }
    Some(left)
}

/// `sold` and `more`, lot by lot.
pub(crate) fn with(sold: &[u64], more: &[u64]) -> Option<Vec<u64>> {
    if sold.len() != more.len() {
        return None;
    }
    let mut all: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < sold.len() {
        let Some(units) = sold[i].checked_add(more[i]) else {
            return None;
        };
        all.push(units);
        i += 1;
    }
    Some(all)
}

/// What `sold` units of the lots of each of the first `securities` are, in one
/// order a security.
fn by_security(offers: &[Offer], sold: &[u64], securities: usize) -> Option<Vec<Sold>> {
    if sold.len() != offers.len() {
        return None;
    }
    joined(offers, sold, &vec![Sold { units: 0, worth: 0 }; securities])
}

/// What is sold of each of the first `securities`, in cents rounded down, and
/// of all of them.
fn cents_sold(offers: &[Offer], sold: &[u64], securities: usize) -> Option<(Vec<u64>, u64)> {
    let Some(orders) = by_security(offers, sold, securities) else {
        return None;
    };
    let mut found: Vec<u64> = Vec::new();
    let mut total = 0u64;
    let mut s = 0;
    while s < orders.len() {
        let Some(cents) = narrow(orders[s].worth / CENT) else {
            return None;
        };
        let Some(sum) = total.checked_add(cents) else {
            return None;
        };
        found.push(cents);
        total = sum;
        s += 1;
    }
    Some((found, total))
}

/// What a dollar of `security` holds of `company`.
fn weight_of(c: &Companies, security: usize, company: usize) -> Option<u64> {
    if security >= c.of.len() {
        return None;
    }
    let weights = &c.of[security];
    if company >= weights.len() {
        return None;
    }
    Some(weights[company])
}

/// `sum` and `cents` times `weight`.
pub(crate) fn add_part(sum: u128, cents: u64, weight: u64) -> Option<u128> {
    sum.checked_add(cents as u128 * weight as u128)
}

/// What `cents` of each security hold of `company`, in cents times [`WHOLE`],
/// and `start`.
fn holds(c: &Companies, cents: &[u64], company: usize, start: u128) -> Option<u128> {
    let mut sum = start;
    let mut s = 0;
    while s < cents.len() {
        let Some(weight) = weight_of(c, s, company) else {
            return None;
        };
        let Some(more) = add_part(sum, cents[s], weight) else {
            return None;
        };
        sum = more;
        s += 1;
    }
    Some(sum)
}

/// What the household has of `company` when `gone` of each security, `total` in
/// all, has been sold for the stock fund or for bonds, and what it is due with
/// `aim` cents of stock, each with what is gone added: in cents times
/// [`WHOLE`].
fn standing(
    c: &Companies,
    gone: &[u64],
    total: u64,
    aim: u64,
    company: usize,
) -> Option<(u128, u128)> {
    if company >= c.benchmark.len() || company >= c.has.len() {
        return None;
    }
    let weight = c.benchmark[company];
    let Some(has) = add_part(c.has[company], total, weight) else {
        return None;
    };
    match holds(c, gone, company, aim as u128 * weight as u128) {
        Some(due) => Some((has, due)),
        None => None,
    }
}

/// [`standing`] of every company, once `sold` units of each lot are gone.
fn standings(c: &Companies, offers: &[Offer], sold: &[u64], aim: u64) -> Option<Vec<(u128, u128)>> {
    let Some((gone, total)) = cents_sold(offers, sold, c.of.len()) else {
        return None;
    };
    let mut found: Vec<(u128, u128)> = Vec::new();
    let mut k = 0;
    while k < c.benchmark.len() {
        let Some(one) = standing(c, &gone, total, aim, k) else {
            return None;
        };
        found.push(one);
        k += 1;
    }
    Some(found)
}

/// What part of a dollar held in `weights` is of companies above their targets.
fn share_over(weights: &[u64], standings: &[(u128, u128)]) -> Option<u64> {
    if weights.len() != standings.len() {
        return None;
    }
    let mut sum = 0u64;
    let mut k = 0;
    while k < weights.len() {
        let (has, due) = standings[k];
        if due < has {
            let Some(more) = sum.checked_add(weights[k]) else {
                return None;
            };
            sum = more;
        }
        k += 1;
    }
    Some(sum)
}

/// How much excess a dollar of each security removes when the stock fund is
/// bought with it.
fn excess_moved(c: &Companies, standings: &[(u128, u128)]) -> Option<Vec<u64>> {
    let replaced = share_over(&c.benchmark, standings);
    let Some(replaced) = replaced else {
        return None;
    };
    let mut moves: Vec<u64> = Vec::new();
    let mut s = 0;
    while s < c.of.len() {
        let share = share_over(&c.of[s], standings);
        let Some(share) = share else {
            return None;
        };
        moves.push(share.saturating_sub(replaced));
        s += 1;
    }
    Some(moves)
}

/// How far a dollar that holds `share` of a company moves it, down when it is
/// `above`, when a dollar that holds `replaced` is bought with it.
fn toward(share: u64, replaced: u64, above: bool) -> u64 {
    if above {
        share.saturating_sub(replaced)
    } else {
        replaced.saturating_sub(share)
    }
}

/// How far a dollar of each security moves `company` toward its target, down
/// from above it or up from below, when the stock fund is bought with it.
fn company_moved(c: &Companies, company: usize, above: bool) -> Option<Vec<u64>> {
    if company >= c.benchmark.len() {
        return None;
    }
    let replaced = c.benchmark[company];
    let mut moves: Vec<u64> = Vec::new();
    let mut s = 0;
    while s < c.of.len() {
        let Some(share) = weight_of(c, s, company) else {
            return None;
        };
        moves.push(toward(share, replaced, above));
        s += 1;
    }
    Some(moves)
}

/// What a dollar of `offer` costs to sell and how far it moves what is meant,
/// when it can be sold for that: it has a whole share, and moves `floor` or
/// more. One that costs more than some ten million times its worth cannot.
fn candidate(
    offer: Offer,
    unit: u64,
    moves: &[u64],
    floor: u64,
    trading: u64,
) -> Option<(u64, u64)> {
    if offer.left < unit || offer.security >= moves.len() {
        return None;
    }
    let moved = moves[offer.security];
    if moved == 0 || moved < floor {
        return None;
    }
    let Some(cost) = offer.rank.distance.checked_add(trading as u128) else {
        return None;
    };
    match narrow(cost) {
        Some(cost) => Some((cost, moved)),
        None => None,
    }
}

/// The cheaper for what it moves of `best`, a lot with its cost and its move,
/// and the lot at `at` when it can be sold: `best` when they cost the same.
fn cheaper(
    best: Option<(usize, u64, u64)>,
    at: usize,
    found: Option<(u64, u64)>,
) -> Option<(usize, u64, u64)> {
    let Some((cost, moved)) = found else {
        return best;
    };
    let Some((first, least, by)) = best else {
        return Some((at, cost, moved));
    };
    if cost as u128 * (by as u128) < least as u128 * moved as u128 {
        Some((at, cost, moved))
    } else {
        Some((first, least, by))
    }
}

/// The lot that costs least for what it moves, the first of those that cost the
/// same, with that cost and that move.
fn cheapest(
    offers: &[Offer],
    unit: u64,
    moves: &[u64],
    floor: u64,
    trading: u64,
) -> Option<(usize, u64, u64)> {
    let mut best = None;
    let mut i = 0;
    while i < offers.len() {
        let found = candidate(offers[i], unit, moves, floor, trading);
        best = cheaper(best, i, found);
        i += 1;
    }
    best
}

/// The fewest whole shares of `lot` that are worth `worth`, or all it has.
fn shares_worth(lot: Offer, unit: u64, worth: u128) -> Option<u64> {
    if unit == 0 {
        return None;
    }
    let Some(each) = lot.price.checked_mul(unit as u128) else {
        return None;
    };
    if each == 0 {
        return None;
    }
    let all = lot.left / unit;
    let least = up(worth, each);
    Some(if least < all as u128 {
        least as u64
    } else {
        all
    })
}

/// `sold` with as many shares of the lot at `at` of those `left` as are worth
/// `worth`, and what they bring along. None when that is no share.
fn sell_one(left: &[Offer], unit: u64, sold: &[u64], at: usize, worth: u128) -> Option<Vec<u64>> {
    if at >= left.len() {
        return None;
    }
    let Some(count) = shares_worth(left[at], unit, worth) else {
        return None;
    };
    if count == 0 {
        return None;
    }
    let mut taken = vec![0u64; left.len()];
    taken[at] = count;
    let Some(more) = units_sold(left, unit, &taken) else {
        return None;
    };
    with(sold, &more)
}

/// Whether a lot that costs `cost` for `moved` is within `price`, if there is
/// one.
fn within(cost: u64, moved: u64, price: Option<u64>) -> bool {
    match price {
        Some(price) => cost as u128 * WHOLE as u128 <= price as u128 * moved as u128,
        None => true,
    }
}

/// The worth of `sold` units of every lot.
pub(crate) fn worth_all(offers: &[Offer], sold: &[u64]) -> Option<u128> {
    if sold.len() != offers.len() {
        return None;
    }
    let mut sum = 0u128;
    let mut i = 0;
    while i < offers.len() {
        let Some(more) = offers[i].price.checked_mul(sold[i] as u128) else {
            return None;
        };
        let Some(next) = sum.checked_add(more) else {
            return None;
        };
        sum = next;
        i += 1;
    }
    Some(sum)
}

/// The worth that may be sold of a lot of `security` to remove excess: of a
/// directly held one no more than its company's excess, to the cent above.
fn excess_worth(c: &Companies, security: usize, standings: &[(u128, u128)]) -> Option<u128> {
    if security >= c.direct.len() {
        return None;
    }
    let Some(company) = c.direct[security] else {
        return Some(u128::MAX);
    };
    if company >= standings.len() {
        return None;
    }
    let (has, due) = standings[company];
    up(has.saturating_sub(due), WHOLE as u128).checked_mul(CENT)
}

/// What is sold once the cheapest lot for excess has gone too, or that there is
/// no such sale: all that `goal.0` asks is sold, no lot removes excess, or the
/// cheapest is not within `goal.1`. It is sold for as much as is still needed.
fn excess_step(
    c: &Companies,
    t: &Terms,
    offers: &[Offer],
    unit: u64,
    goal: (u128, Option<u64>),
    sold: &[u64],
) -> Option<Option<Vec<u64>>> {
    let (need, price) = goal;
    let Some(worth) = worth_all(offers, sold) else {
        return None;
    };
    if need <= worth {
        return Some(None);
    }
    let wanted = need - worth;
    let Some(left) = remaining(offers, sold) else {
        return None;
    };
    let Some(standings) = standings(c, offers, sold, c.stock) else {
        return None;
    };
    let Some(moves) = excess_moved(c, &standings) else {
        return None;
    };
    let Some((at, cost, moved)) = cheapest(&left, unit, &moves, t.floor, t.trading) else {
        return Some(None);
    };
    if !within(cost, moved, price) {
        return Some(None);
    }
    let Some(most) = excess_worth(c, left[at].security, &standings) else {
        return None;
    };
    let worth = if most < wanted { most } else { wanted };
    match sell_one(&left, unit, sold, at, worth) {
        Some(sold) => Some(Some(sold)),
        None => None,
    }
}

/// Sell for excess, step by step, until [`excess_step`] has no more.
fn sell_excess(
    c: &Companies,
    t: &Terms,
    offers: &[Offer],
    unit: u64,
    goal: (u128, Option<u64>),
    start: Vec<u64>,
) -> Option<Vec<u64>> {
    let mut sold = start;
    loop {
        match excess_step(c, t, offers, unit, goal, &sold) {
            Some(Some(more)) => sold = more,
            Some(None) => return Some(sold),
            None => return None,
        }
    }
}

/// `start`, and what the band sells of `offers` for it to reach `need`: for
/// excess first, then the lots nearest their cost.
fn sell_band(
    c: &Companies,
    t: &Terms,
    offers: &[Offer],
    unit: u64,
    need: u128,
    start: Vec<u64>,
) -> Option<Vec<u64>> {
    let Some(sold) = sell_excess(c, t, offers, unit, (need, None), start) else {
        return None;
    };
    let Some(worth) = worth_all(offers, &sold) else {
        return None;
    };
    if need <= worth {
        return Some(sold);
    }
    let Some(left) = remaining(offers, &sold) else {
        return None;
    };
    let Some(more) = sell_down(&left, unit, need - worth) else {
        return None;
    };
    with(&sold, &more)
}

/// What stays sold of the lot at `at`: nothing when what is sold of its
/// security, its worth in `worths`, is less than `order`.
fn kept(offers: &[Offer], sold: &[u64], worths: &[u128], order: u128, at: usize) -> Option<u64> {
    if at >= offers.len() || at >= sold.len() {
        return None;
    }
    let security = offers[at].security;
    if security >= worths.len() {
        return None;
    }
    Some(if worths[security] < order {
        0
    } else {
        sold[at]
    })
}

/// `sold` without the securities, of the first `securities`, of which it is
/// worth less than `order`.
fn without_small(
    offers: &[Offer],
    sold: &[u64],
    order: u128,
    securities: usize,
) -> Option<Vec<u64>> {
    let Some(worths) = worths(offers, sold, securities) else {
        return None;
    };
    let mut all: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < offers.len() {
        let Some(units) = kept(offers, sold, &worths, order, i) else {
            return None;
        };
        all.push(units);
        i += 1;
    }
    Some(all)
}

/// The worth of `sold` units of the lots of each of the first `securities`.
fn worths(offers: &[Offer], sold: &[u64], securities: usize) -> Option<Vec<u128>> {
    let Some(orders) = by_security(offers, sold, securities) else {
        return None;
    };
    let mut all: Vec<u128> = Vec::new();
    let mut s = 0;
    while s < orders.len() {
        all.push(orders[s].worth);
        s += 1;
    }
    Some(all)
}

/// `offer` with nothing left unless it is to `stay`.
fn stays(offer: Offer, stay: bool) -> Offer {
    Offer {
        rank: offer.rank,
        security: offer.security,
        price: offer.price,
        left: if stay { offer.left } else { 0 },
        entire: offer.entire,
    }
}

/// `offers` with nothing left of the securities that have no worth in `worths`.
fn only(offers: &[Offer], worths: &[u128]) -> Option<Vec<Offer>> {
    let mut all: Vec<Offer> = Vec::new();
    let mut i = 0;
    while i < offers.len() {
        let offer = offers[i];
        if offer.security >= worths.len() {
            return None;
        }
        all.push(stays(offer, worths[offer.security] > 0));
        i += 1;
    }
    Some(all)
}

/// The units left of each of `offers`.
fn lefts(offers: &[Offer]) -> Vec<u64> {
    let mut all: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < offers.len() {
        all.push(offers[i].left);
        i += 1;
    }
    all
}

/// Of `best`, a security with what it brings, and `security`, which brings
/// `brings`: the one that brings more, `best` when they bring as much.
fn more_of(best: Option<(usize, u128)>, security: usize, brings: u128) -> Option<(usize, u128)> {
    let most = match best {
        Some((_, most)) => most,
        None => 0,
    };
    if most < brings {
        Some((security, brings))
    } else {
        best
    }
}

/// What a security of worth `all`, of which `gone` is sold, brings of `need`:
/// nothing when some of it is sold.
fn brings(all: u128, gone: u128, need: u128) -> u128 {
    if gone > 0 {
        0
    } else if all < need {
        all
    } else {
        need
    }
}

/// The security of `offers` that brings the most of `need`, of those of which
/// nothing is `gone`, given what each has in `all`; of those that bring as
/// much, the one with the lot nearest its cost that has something left.
fn brings_most(offers: &[Offer], all: &[u128], gone: &[u128], need: u128) -> Option<(usize, u128)> {
    let mut best = None;
    let mut i = 0;
    while i < offers.len() {
        let lot = offers[i];
        let security = lot.security;
        if lot.left > 0 && security < all.len() && security < gone.len() {
            best = more_of(best, security, brings(all[security], gone[security], need));
        }
        i += 1;
    }
    best
}

/// `sold`, and what one more security brings for it to reach `need`, if any
/// does. `gone` is what is sold of each.
fn sell_other(
    offers: &[Offer],
    unit: u64,
    need: u128,
    gone: &[u128],
    sold: Vec<u64>,
) -> Option<Vec<u64>> {
    let Some(worth) = worth_all(offers, &sold) else {
        return None;
    };
    if need <= worth {
        return Some(sold);
    }
    let Some(all) = worths(offers, &lefts(offers), gone.len()) else {
        return None;
    };
    let Some((security, _)) = brings_most(offers, &all, gone, need - worth) else {
        return Some(sold);
    };
    if security >= gone.len() {
        return None;
    }
    let mut one = vec![0u128; gone.len()];
    one[security] = 1;
    let Some(lots) = only(offers, &one) else {
        return None;
    };
    let Some(more) = sell_down(&lots, unit, need - worth) else {
        return None;
    };
    with(&sold, &more)
}

/// `excess`, and what the band then sells for `need`: of the securities in it,
/// then of one other.
fn sell_enough(
    c: &Companies,
    t: &Terms,
    offers: &[Offer],
    unit: u64,
    need: u128,
    excess: &[u64],
) -> Option<Vec<u64>> {
    let Some(worths) = worths(offers, excess, c.of.len()) else {
        return None;
    };
    let Some(basket) = only(offers, &worths) else {
        return None;
    };
    let nothing = vec![0u64; offers.len()];
    let Some(start) = with(excess, &nothing) else {
        return None;
    };
    let Some(sold) = sell_band(c, t, &basket, unit, need, start) else {
        return None;
    };
    sell_other(offers, unit, need, &worths, sold)
}

/// How far a company must be from its target to be further than `found`.
fn farthest(found: Option<(usize, u128)>, cap: u128) -> u128 {
    match found {
        Some((_, most)) => most,
        None => cap,
    }
}

/// Of `found`, a company and how far it is from its target, and the company at
/// `at` whose [`standing`] is given: the further, `found` when they are as far;
/// and not the one at `at` if it is `beyond` help or not past `cap`.
fn further(
    found: Option<(usize, u128)>,
    at: usize,
    standing: (u128, u128),
    beyond: bool,
    cap: u128,
) -> Option<(usize, u128)> {
    let (has, due) = standing;
    let off = if due < has { has - due } else { due - has };
    if !beyond && farthest(found, cap) < off {
        Some((at, off))
    } else {
        found
    }
}

/// The company furthest from its target, up or down, of those past `cap` and
/// not `beyond` help, the first of those as far; and how far that is.
fn furthest(standings: &[(u128, u128)], beyond: &[bool], cap: u128) -> Option<(usize, u128)> {
    let mut found = None;
    let mut k = 0;
    while k < standings.len() && k < beyond.len() {
        found = further(found, k, standings[k], beyond[k], cap);
        k += 1;
    }
    found
}

/// A step for the cap: none is left, what is sold after a sale, or a company no
/// sale can move.
enum Step {
    Done,
    Sold(Vec<u64>),
    Beyond(usize),
}

/// The next step for the cap, `limit.0` cents from the targets that `limit.1`
/// cents of stock give, after `sold`: for the company furthest past it, the
/// fewest shares of the cheapest lot that bring it back, if a lot does.
fn cap_step(
    c: &Companies,
    t: &Terms,
    offers: &[Offer],
    unit: u64,
    limit: (u64, u64),
    sold: &[u64],
    beyond: &[bool],
) -> Option<Step> {
    let (cap, aim) = limit;
    let Some(left) = remaining(offers, sold) else {
        return None;
    };
    let Some(standings) = standings(c, offers, sold, aim) else {
        return None;
    };
    let cap = cap as u128 * WHOLE as u128;
    let Some((company, off)) = furthest(&standings, beyond, cap) else {
        return Some(Step::Done);
    };
    let (has, due) = standings[company];
    let Some(moves) = company_moved(c, company, due < has) else {
        return None;
    };
    if !t.buys {
        return Some(Step::Beyond(company));
    }
    let Some((at, _, moved)) = cheapest(&left, unit, &moves, 0, t.trading) else {
        return Some(Step::Beyond(company));
    };
    if moved == 0 {
        return None;
    }
    let Some(worth) = up(off.saturating_sub(cap), moved as u128).checked_mul(CENT) else {
        return None;
    };
    match sell_one(&left, unit, sold, at, worth) {
        Some(sold) => Some(Step::Sold(sold)),
        None => None,
    }
}

/// Bring the companies back to the cap, step by step.
fn sell_cap(
    c: &Companies,
    t: &Terms,
    offers: &[Offer],
    unit: u64,
    limit: (u64, u64),
    start: Vec<u64>,
) -> Option<(Vec<u64>, Vec<bool>)> {
    let mut sold = start;
    let mut beyond = vec![false; c.benchmark.len()];
    loop {
        match cap_step(c, t, offers, unit, limit, &sold, &beyond) {
            Some(Step::Sold(more)) => sold = more,
            Some(Step::Beyond(company)) => {
                if company >= beyond.len() || beyond[company] {
                    return None;
                }
                beyond[company] = true;
            }
            Some(Step::Done) => return Some((sold, beyond)),
            None => return None,
        }
    }
}

/// What the band sold and the lots within the price that are chosen for excess.
fn sell_over(
    c: &Companies,
    t: &Terms,
    offers: &[Offer],
    unit: u64,
    band: &[u64],
) -> Option<Vec<u64>> {
    let nothing = vec![0u64; offers.len()];
    let Some(start) = with(band, &nothing) else {
        return None;
    };
    if !t.buys {
        return Some(start);
    }
    // As much as there is.
    sell_excess(c, t, offers, unit, (u128::MAX, Some(t.price)), start)
}

/// What the band and the excess sold, and what is sold for the cap: how far a
/// company may stay from its part of the policy's stock. The stock sold for
/// bonds is not bought again, so that much less is due.
fn sell_limit(
    c: &Companies,
    t: &Terms,
    offers: &[Offer],
    unit: u64,
    for_bonds: u128,
    sold: &[u64],
) -> Option<(Vec<u64>, Vec<bool>)> {
    let nothing = vec![0u64; offers.len()];
    let Some(start) = with(sold, &nothing) else {
        return None;
    };
    let Some(cap) = t.cap else {
        return Some((start, Vec::new()));
    };
    let Some(cents) = narrow(for_bonds / CENT) else {
        return None;
    };
    let Some(aim) = c.policy.checked_add(cents) else {
        return None;
    };
    sell_cap(c, t, offers, unit, (cap, aim), start)
}

/// What a review sells of its stock, of which the band needs `need` cents: the
/// band's part, then excess; without the orders that are too small, and with
/// what the band sells instead; then what the cap asks.
pub fn trim(c: &Companies, t: &Terms, offers: &[Offer], unit: u64, need: u64) -> Option<Trimmed> {
    let Some(wanted) = (need as u128).checked_mul(CENT) else {
        return None;
    };
    let nothing = vec![0u64; offers.len()];
    let Some(band) = sell_band(c, t, offers, unit, wanted, nothing) else {
        return None;
    };
    let Some(chosen) = sell_over(c, t, offers, unit, &band) else {
        return None;
    };
    let Some(excess) = without_small(offers, &chosen, t.order, c.of.len()) else {
        return None;
    };
    let Some(enough) = sell_enough(c, t, offers, unit, wanted, &excess) else {
        return None;
    };
    let Some(worth) = worth_all(offers, &enough) else {
        return None;
    };
    let for_bonds = if worth < wanted { worth } else { wanted };
    let Some((sold, beyond)) = sell_limit(c, t, offers, unit, for_bonds, &enough) else {
        return None;
    };
    Some(Trimmed {
        band,
        chosen,
        excess,
        enough,
        sold,
        beyond,
    })
}
