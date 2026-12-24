//! What the ledger states to the household's rebalancing rule: the facts of
//! [`rebalance::rule::PooledHousehold`] that come from the book, read at the
//! start of a month before any trade, and the window of taxable lots offered.
//!
//! - Each taxable lot is a lot of the security named by its Canadian pool.
//!   A share of a pool holds its opening price in ticks, hundredths of a
//!   cent, times `UNITS_PER_TICK` of its sleeve's units. A lot's quantity is
//!   its units over that, exact to the ten-thousandth of a share as the
//!   opening states it; its price is the sleeve's integer quote times those
//!   units, exact: the
//!   pool's opening price carried by its sleeve's returns. Its basis is its
//!   US cost in cents; it was acquired, and its holding period starts, on the
//!   day its ticket carries (the day a whole step-up restarts it at).
//! - Of each lot it states whether some sale could be recorded at a loss for
//!   one of its owners, in US dollars and in Canadian dollars, at the month's
//!   quotes, charges and exchange rate (`Ledger::could_lose`): the rule's gate
//!   reads that before anything is chosen.
//! - The taxable stock and bonds are each sleeve's share units at the quote,
//!   rounded once, offered or not. The lots not offered that were acquired
//!   within the order review's screening days are stated as other
//!   acquisitions; the rule reads no other.
//! - Recent losses are each pool's last loss day, from the listed sales the
//!   ledger executed, when it is within the replacement days of the order: no
//!   older loss refuses a purchase. Each sheltered account is stated with its
//!   name, its two funds' values at the quotes, its cash, the last day it
//!   bought each, and the withholding rate the ledger's withdrawal from it
//!   takes: its plan's for a pretax account, none for another.
//!
//! # The window
//!
//! A lot's distance is how far its US cost per unit lies from its sleeve's
//! price per unit. Offered `n` lots of a sleeve, the ledger offers every lot of
//! at least a whole share no further than the `n`th nearest such lot, and the
//! lots under one share of each pool whose lots with a whole share are all
//! among them; offered none, it reads none of the sleeve's lots but the recent
//! ones; offered all it can sell, it offers every lot. The rule, for a
//! household whose stock is one pooled company, sells a sleeve's lots in the
//! order of that distance: bonds by their gain or loss per dollar, stock by its
//! gain or loss per share over the price, which order the lots the same way
//! since every unit of a sleeve has one price. A walk reaches the lots under
//! one share only after every lot with a whole share, passes over the lots the
//! wash-sale gate holds back, and stops when it has what it wants; the rule
//! says when a walk reached the end of the offered lots while it still wanted
//! one (`Basket::exhausted`).
//!
//! The rule exits a pool, selling every lot of it in full, parts of a share
//! included, when a sale leaves it only parts of a share, unless a lot of it
//! is among the other acquisitions. A window names one lot not offered of each
//! pool with a lot of a whole share it does not offer, so the rule exits a
//! pool only when the window holds every lot of it. Over every lot, the rule
//! exits a pool only once it has sold every lot of it with a whole share, so
//! in a window that stands, only a pool it holds whole. A lot under one share
//! is sold only in an exit, so its distance is not held to the window's edge.
//!
//! The gate holds a lot back before any step, on the lot's own facts, which the
//! books state whatever is offered, and the acquisitions near the order, which
//! are the same in both requests: the lots outside the window that the gate
//! could count are among the other acquisitions. The rule says whether a walk
//! ran out. So a windowed basket is the one the full list gives when, in each
//! sleeve not offered whole, no walk ran out and every lot sold is nearer than
//! the window's edge by a margin far above the rounding of either side's
//! arithmetic: every walk stopped where it would have stopped over every lot,
//! before any lot outside the window. A walk over a
//! window that reaches the lots under one share has sold its `n`th nearest
//! lot, or run out, so its window does not stand: a pool held only in lots
//! under one share is offered only with the whole sleeve.
//!
//! The first request offers the nearest lots whose whole shares are worth half
//! again the cash the month needs beyond the taxable account's cash: of the
//! bond lots, which the rule sells for cash first, and of the stock lots, for
//! what all the bond lots would not raise; at least [`FIRST_WINDOW`] of them,
//! and none of a sleeve that need raise nothing.
//! A sleeve whose window does not stand is offered, beyond its window, the
//! next lots whose whole shares are worth half again the most a walk over it
//! still wanted when it ran out, and never fewer than twice as many lots as
//! before; when the rule trades nothing for a reason it gives
//! ([`rebalance::rule::NoTrade`]) the request is asked again with every lot. Only a
//! sleeve that does not stand is widened: one offered whole stands. Each
//! sleeve's lots are put in order of their distance once
//! a month, the first time a window needs them.
use super::holdings::{LotView, Reads};
use super::{BOND, Date, Ledger, Opening, STOCK, Treatment, UNITS_PER_TICK, rate_of};
use crate::portfolio_state::proved::date_of;
use books::basket::{REPLACEMENT_DAYS, SCREENING_DAYS, near};
use books::choice::{Holding, could_lose};
use books::postings::{RATE, worth};
use chrono::NaiveDate;
use rebalance::policy::{RebalancingRule, TAXABLE};
use rebalance::rule::{
    self, Acquisition, Answer, Basket, LastBought, Lot, NoTrade, PooledHousehold, Position, Quote,
    ShelteredAccount,
};
use rust_decimal::Decimal;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// The decimal places of a lot's share count.
const SHARE_DIGITS: u32 = super::SHARE_PLACES;
/// An integer quote times a pool's opening price in ticks is the pool's
/// price in dollars times ten to this: a quote is a hundred million units'
/// price times 1e10, and a share holds the ticks times 1e4 units.
const PRICE_DIGITS: u32 = 14;

/// The dollar price of one share of `pool` at the sleeve's integer `quote`,
/// as the rule is told it.
pub(super) fn pool_price(share_ticks: &[u64], quote: u64, pool: usize) -> Decimal {
    let scaled = i128::from(quote) * i128::from(share_ticks[pool]);
    Decimal::from_i128_with_scale(scaled, PRICE_DIGITS).normalize()
}

/// What the household states of its accounts that the book does not hold:
/// each account's name, and the two funds each sheltered account holds.
#[derive(Clone, Debug)]
pub(crate) struct Stated {
    names: Vec<String>,
    funds: Vec<Option<[String; 2]>>,
}

impl Stated {
    /// Refused unless every account has a name of its own, and every
    /// sheltered account and no other names its stock and bond funds, two
    /// different ones.
    pub(crate) fn new(
        accounts: &[Treatment],
        taxable: usize,
        names: Vec<String>,
        funds: Vec<Option<[String; 2]>>,
    ) -> Result<Self, String> {
        let n = accounts.len();
        let mut seen: Vec<&String> = names.iter().collect();
        seen.sort();
        seen.dedup();
        if names.len() != n || seen.len() != n || names.iter().any(String::is_empty) {
            return Err("name every account once, each with a name of its own".into());
        }
        let named = |a: usize| match &funds[a] {
            Some([stock, bond]) => !stock.is_empty() && !bond.is_empty() && stock != bond,
            None => false,
        };
        if funds.len() != n
            || (0..n).any(|a| (a == taxable) == funds[a].is_some() || (a != taxable && !named(a)))
        {
            return Err(
                "name the two different funds of each sheltered account, and no other".into(),
            );
        }
        Ok(Self { names, funds })
    }
}

/// The section's cash order as account indices, the taxable account named
/// [`TAXABLE`]; refused unless the taxable account is named so, no other is,
/// and every account the section's orders name is one of the household's.
pub(crate) fn accounts_named(
    opening: &Opening,
    taxable: usize,
    section: &RebalancingRule,
) -> Result<Vec<usize>, String> {
    let names = &opening.account_names;
    if names.get(taxable).map(String::as_str) != Some(TAXABLE)
        || names.iter().filter(|name| *name == TAXABLE).count() != 1
    {
        return Err(format!(
            "name the taxable account {TAXABLE:?}, and no other"
        ));
    }
    let index = |name: &String| {
        names
            .iter()
            .position(|n| n == name)
            .ok_or_else(|| format!("the rebalancing rule names an unknown account {name:?}"))
    };
    for name in section
        .sheltered
        .buy_stock_order
        .iter()
        .chain(&section.sheltered.sell_stock_order)
    {
        index(name)?;
    }
    section.cash_order.iter().map(index).collect()
}

/// How many lots of each sleeve to offer: `None` offers all of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Offer(pub(crate) [Option<usize>; 2]);

impl Offer {
    pub(crate) const ALL: Offer = Offer([None; 2]);
}

/// The reference of the lot at `place` in `sleeve`'s sale order. It follows
/// the place within a sleeve, so offered lots keep the full list's order.
pub(crate) fn reference(sleeve: usize, place: usize) -> usize {
    2 * place + sleeve
}

/// The sleeve and place a reference names.
pub(crate) fn place_of(reference: usize) -> (usize, usize) {
    (reference % 2, reference / 2)
}

/// A taxable lot as it stands, its distance, and its whole shares' worth in
/// dollars at the quote.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Near {
    view: LotView,
    distance: f64,
    whole_usd: f64,
}

/// A sleeve's lots of at least a whole share, nearest first and then by
/// place; and by pool, the number of them and the lots under one share.
#[derive(Debug)]
pub(crate) struct Nearest {
    lots: Vec<Near>,
    pools: BTreeMap<usize, (usize, Vec<LotView>)>,
}

/// Each sleeve's [`Nearest`], made the first time a window of the sleeve
/// needs it.
pub(crate) type Sorted = [Option<Nearest>; 2];

/// What a basket must show for the window it was chosen from to stand.
#[derive(Clone, Debug)]
pub(crate) struct Window {
    /// For each sleeve not offered whole, the distance every sold lot must be
    /// nearer than.
    edges: [Option<f64>; 2],
    /// Each offered lot's distance, by reference, in the sleeves not offered
    /// whole.
    offered: BTreeMap<usize, f64>,
}

impl Window {
    /// For each sleeve, whether the full list would give the same sales.
    pub(crate) fn holds(&self, basket: &Basket) -> [bool; 2] {
        let ran_out = [basket.exhausted.stock, basket.exhausted.bonds];
        [STOCK, BOND].map(|sleeve| {
            let Some(edge) = self.edges[sleeve] else {
                return true;
            };
            !ran_out[sleeve]
                && basket
                    .sells
                    .iter()
                    .map(|sale| sale.lot)
                    .filter(|lot| place_of(*lot).0 == sleeve)
                    .all(|lot| self.offered.get(&lot).is_some_and(|d| *d < edge))
        })
    }
}

/// The facts of a month's request that come from the book.
pub(crate) struct Facts {
    pub(crate) as_of: NaiveDate,
    pub(crate) taxable_usd: [Decimal; 2],
    pub(crate) lots: Vec<Lot>,
    pub(crate) other_acquisitions: Vec<Acquisition>,
    pub(crate) recent_losses: BTreeMap<String, Vec<NaiveDate>>,
    pub(crate) sheltered: Vec<ShelteredAccount>,
    pub(crate) stock_buy: Quote,
    pub(crate) bond_buy: Quote,
    pub(crate) cash_usd: Decimal,
    pub(crate) window: Window,
}

impl Facts {
    /// The household for the rule, with what the caller decides, and the
    /// window its basket is to be checked against.
    pub(crate) fn household(
        self,
        rebalancing_rule: RebalancingRule,
        price_level: Decimal,
        month_target: Decimal,
        cash_needed_usd: Decimal,
        review: bool,
    ) -> (PooledHousehold, Window) {
        let household = PooledHousehold {
            as_of: self.as_of,
            rebalancing_rule,
            price_level,
            month_target,
            taxable_stock_usd: self.taxable_usd[STOCK],
            taxable_bonds_usd: self.taxable_usd[BOND],
            lots: self.lots,
            other_acquisitions: self.other_acquisitions,
            recent_losses: self.recent_losses,
            sheltered: self.sheltered,
            stock_buy: self.stock_buy,
            bond_buy: self.bond_buy,
            cash_usd: self.cash_usd,
            cash_needed_usd,
            review,
        };
        (household, self.window)
    }
}

/// How a windowed proposal went: the requests decided, the windows widened,
/// whether a request offered every lot of a household holding more than a
/// first window of them, and whether a windowed request the rule had a reason
/// not to trade on was asked again with every lot.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Windowing {
    pub(crate) calls: u32,
    pub(crate) widened: u32,
    pub(crate) fallback: bool,
    pub(crate) refused: bool,
}

/// The fewest lots a window offers when it offers any.
pub(crate) const FIRST_WINDOW: usize = 16;

/// A window covers half again the dollars it is sized for.
const MARGIN: f64 = 1.5;

/// The rule's basket, or its reason to trade nothing, for the household `ask`
/// gives for an offer: first with
/// the `first` nearest lots of each sleeve, then, for each sleeve whose window
/// did not stand, with as many as `reach` gives for it, its lots offered and
/// the most a walk over it still wanted, and at least twice as many, and with
/// every lot after a reason to trade nothing. A fault, of any request, is an
/// error. `lots` is each sleeve's number of lots; a window
/// that reaches it is the full list.
pub(crate) fn propose_windowed(
    lots: [usize; 2],
    first: [usize; 2],
    mut ask: impl FnMut(Offer) -> Result<(PooledHousehold, Window), String>,
    mut reach: impl FnMut(usize, usize, f64) -> usize,
) -> Result<(Result<Basket, NoTrade>, Windowing), String> {
    let mut how = Windowing::default();
    let many = lots[STOCK] + lots[BOND] > FIRST_WINDOW;
    let mut decide = |offer: Offer, how: &mut Windowing| {
        how.calls += 1;
        how.fallback |= many && offer == Offer::ALL;
        let (household, window) = ask(offer)?;
        let answer = rule::answer(rule::Request::single_company(household)?)?;
        Ok::<_, String>((answer, window))
    };
    let whole = |n: usize, k: usize| (n < lots[k]).then_some(n);
    let mut sizes = [whole(first[STOCK], STOCK), whole(first[BOND], BOND)];
    loop {
        let offer = Offer(sizes);
        let (basket, window) = match decide(offer, &mut how)? {
            (Answer::Basket(basket, _), window) => (basket, window),
            (Answer::NoTrade(_), _) if offer != Offer::ALL => {
                how.refused = true;
                sizes = [None; 2];
                continue;
            }
            (Answer::NoTrade(reason), _) => return Ok((Err(reason), how)),
        };
        let holds = window.holds(&basket);
        if holds == [true; 2] {
            return Ok((Ok(*basket), how));
        }
        how.widened += 1;
        let wanted = [basket.exhausted.stock_usd, basket.exhausted.bonds_usd];
        for k in [STOCK, BOND] {
            if !holds[k] {
                sizes[k] = sizes[k].and_then(|n| {
                    let wanted = f64::try_from(wanted[k]).unwrap_or(f64::INFINITY);
                    let more = reach(k, n, wanted);
                    whole(more.max(n.saturating_mul(2)).max(FIRST_WINDOW), k)
                });
            }
        }
    }
}

fn naive(date: Date) -> NaiveDate {
    NaiveDate::from_ymd_opt(date.year(), date.month(), date.day()).expect("a calendar date")
}

fn dollars(cents: u64) -> Decimal {
    Decimal::from_i128_with_scale(i128::from(cents), 2)
}

impl Ledger {
    /// The rule's basket for `month` at the exchange level `level`, offered
    /// windows of the taxable lots as [`propose_windowed`] widens them, the
    /// first sized for `raise` dollars of sales, with `household` making the
    /// request of each offer's facts.
    pub(crate) fn propose_month(
        &self,
        month: usize,
        level: f64,
        raise: f64,
        household: impl Fn(Facts) -> (PooledHousehold, Window),
    ) -> Result<(Result<Basket, NoTrade>, Windowing), String> {
        let sorted: RefCell<Sorted> = RefCell::new([None, None]);
        let reach = |k: usize, from: usize, dollars: f64| {
            self.reach(k, &mut sorted.borrow_mut(), from, dollars)
        };
        // The rule raises cash from the bond lots first, then from stock.
        let bonds = self.whole_worth(BOND, &mut sorted.borrow_mut());
        let first = [(STOCK, raise - bonds), (BOND, raise)].map(|(k, dollars)| {
            if dollars > 0. {
                reach(k, 0, dollars).max(FIRST_WINDOW)
            } else {
                0
            }
        });
        let ask = |offer: Offer| {
            let facts =
                self.rule_facts(month, level, &self.stated, offer, &mut sorted.borrow_mut())?;
            Ok(household(facts))
        };
        propose_windowed(self.sellable(), first, ask, reach)
    }

    /// Each sleeve's number of lots of at least a whole share.
    pub(crate) fn sellable(&self) -> [usize; 2] {
        [STOCK, BOND].map(|k| {
            self.books.pair[k]
                .lot_views()
                .filter(|v| v.units[0] + v.units[1] >= self.share_ticks[v.pool] * UNITS_PER_TICK)
                .count()
        })
    }

    /// The number of `k`'s nearest lots that reach, beyond the first `from`,
    /// lots whose whole shares are worth half again `dollars`, or all of them.
    pub(crate) fn reach(&self, k: usize, sorted: &mut Sorted, from: usize, dollars: f64) -> usize {
        if dollars <= 0. {
            return from;
        }
        let near = &sorted[k].get_or_insert_with(|| self.near_lots(k)).lots;
        let (mut n, mut worth) = (from, 0.);
        while n < near.len() && worth < MARGIN * dollars {
            worth += near[n].whole_usd;
            n += 1;
        }
        n
    }

    /// The worth in dollars of the whole shares of a sleeve's lots.
    fn whole_worth(&self, k: usize, sorted: &mut Sorted) -> f64 {
        let near = &sorted[k].get_or_insert_with(|| self.near_lots(k)).lots;
        near.iter().map(|lot| lot.whole_usd).sum()
    }

    /// A sleeve's lots of at least a whole share, nearest their cost first and
    /// then by place, and each pool's number of them and lots under one share.
    fn near_lots(&self, k: usize) -> Nearest {
        let quote = self.quotes()[k];
        // The sleeve's price, in cents per share unit.
        let price = quote as f64 / 1e16;
        let mut pools: BTreeMap<usize, (usize, Vec<LotView>)> = BTreeMap::new();
        let mut lots = vec![];
        for view in self.books.pair[k].lot_views() {
            let units = view.units[0] + view.units[1];
            let share = self.share_ticks[view.pool] * UNITS_PER_TICK;
            let pool = pools.entry(view.pool).or_default();
            // A walk reaches a lot under one share only after every lot with a
            // whole share: the nearest lots are those with one.
            if units < share {
                pool.1.push(view);
                continue;
            }
            pool.0 += 1;
            let cost = (view.basis[0] + view.basis[1]) as f64 / units as f64;
            lots.push(Near {
                distance: (cost - price).abs(),
                whole_usd: (units - units % share) as f64 * price / 100.,
                view,
            });
        }
        lots.sort_by(|a, b| {
            a.distance
                .total_cmp(&b.distance)
                .then(a.view.place.cmp(&b.view.place))
        });
        Nearest { lots, pools }
    }

    /// The price of a share of `pool` at its sleeve's `quote`, exact.
    fn pool_price(&self, quote: u64, pool: usize) -> Decimal {
        pool_price(&self.share_ticks, quote, pool)
    }

    /// Whether some sale of a sleeve's lot could be recorded at a loss for one
    /// of its owners, in US dollars against their cost of the lot and in
    /// Canadian dollars against their cost of its pool, at the exchange level
    /// `level` (the proved `choice::could_lose` of the smallest sale: one
    /// share, or the whole lot when it holds less).
    #[allow(clippy::type_complexity)]
    pub(super) fn could_lose(
        &self,
        level: f64,
    ) -> Result<impl FnMut(usize, &LotView) -> Result<[bool; 2], String> + '_, String> {
        let charge = self.charge()?;
        let (quotes, fx) = (self.quotes(), rate_of(self.usd_per_cad * level));
        let lots_of = self.books.pair.each_ref().map(|book| {
            let mut lots = vec![0u64; book.index.pools.len()];
            for ticket in &book.index.lots {
                lots[ticket.pool] += 1;
            }
            lots
        });
        // What the last piece asked about brings: a pool's lots share it.
        let mut last = None;
        Ok(move |k: usize, lot: &LotView| {
            let ticks = self.share_ticks[lot.pool];
            let units = lot.units[0] + lot.units[1];
            let piece = units.min(ticks * UNITS_PER_TICK);
            let asked = (k, lot.pool, piece);
            let brings = match last {
                Some((before, cents)) if before == asked => cents,
                _ => {
                    let shares =
                        Decimal::from_i128_with_scale(i128::from(piece / ticks), SHARE_DIGITS);
                    let worth = worth(piece, quotes[k]).ok_or("a share's worth is out of range")?;
                    worth.saturating_sub(charge(k, lot.pool, shares)?)
                }
            };
            last = Some((asked, brings));
            // Each owner's part, as the books divide a sale.
            let divided = |whole: u64| {
                let first = u128::from(whole) * u128::from(lot.units[0]) / u128::from(units);
                [first as u64, whole - first as u64]
            };
            let (pieces, cents) = (divided(piece), divided(brings));
            let mut lost = [false; 2];
            for owner in (0..2).filter(|owner| lot.units[*owner] > 0) {
                let own = Holding {
                    units: lot.units[owner],
                    cost: lot.basis[owner],
                    lots: 1,
                };
                let (units, cost) = self.books.pair[k].index.pools[lot.pool][owner];
                let pool = Holding {
                    units,
                    cost,
                    lots: lots_of[k][lot.pool],
                };
                lost[0] |= could_lose(cents[owner], RATE as u64, pieces[owner], own);
                lost[1] |= could_lose(cents[owner], fx, pieces[owner], pool);
            }
            Ok(lost)
        })
    }

    /// Each sleeve's number of taxable lots.
    #[cfg(test)]
    pub(crate) fn lot_counts(&self) -> [usize; 2] {
        self.books.pair.each_ref().map(|h| h.index.lots.len())
    }

    /// The facts of `month`'s request from the book as it stands, with `level`
    /// the exchange level, `stated` what the household names, `offer` the
    /// taxable lots offered for sale, and `sorted` each sleeve's lots in order
    /// of their distance once a window has needed them.
    pub(crate) fn rule_facts(
        &self,
        month: usize,
        level: f64,
        stated: &Stated,
        offer: Offer,
        sorted: &mut Sorted,
    ) -> Result<Facts, String> {
        let date = self.date(month);
        let today = crate::portfolio_state::proved::day(date);
        let as_of = naive(date);
        let quotes = self.quotes();
        let worth_of = |units: u64, k: usize| {
            worth(units, quotes[k]).ok_or_else(|| "a holding's worth is out of range".to_string())
        };
        let name = |pool: usize| self.pool_names[pool].clone();
        let mut could_lose = self.could_lose(level)?;

        let mut taxable_usd = [Decimal::ZERO; 2];
        let (mut lots, mut other_acquisitions) = (vec![], vec![]);
        let mut window = Window {
            edges: [None; 2],
            offered: BTreeMap::new(),
        };
        for k in [STOCK, BOND] {
            let book = &self.books.pair[k];
            taxable_usd[k] = dollars(worth_of(book.total_units(), k)?);
            // The sleeve's price, in cents per share unit.
            let price = quotes[k] as f64 / 1e16;
            // The views offered, the window's edge, and the pools it offers in
            // part.
            let (views, edge, partial) = match offer.0[k] {
                None => (book.lot_views().collect(), None, BTreeSet::new()),
                Some(0) => (vec![], Some(f64::NEG_INFINITY), BTreeSet::new()),
                Some(n) => {
                    let near = sorted[k].get_or_insert_with(|| self.near_lots(k));
                    // Offered every lot it can sell, the sleeve is whole.
                    if n >= near.lots.len() {
                        (book.lot_views().collect(), None, BTreeSet::new())
                    } else {
                        let nth = near.lots[n - 1].distance;
                        let nearest = near.lots.iter().take_while(|lot| lot.distance <= nth);
                        let mut offered: BTreeMap<usize, (LotView, f64)> = nearest
                            .map(|lot| (lot.view.place, (lot.view, lot.distance)))
                            .collect();
                        let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
                        for (view, _) in offered.values() {
                            *counts.entry(view.pool).or_default() += 1;
                        }
                        // A pool whose lots with a whole share are all offered
                        // is offered whole: its lots under one share too, which
                        // only an exit sells, so no distance keeps them from a
                        // sale. Another is offered in part.
                        let mut partial = BTreeSet::new();
                        for (pool, count) in counts {
                            let (whole, under) = &near.pools[&pool];
                            if count < *whole {
                                partial.insert(pool);
                                continue;
                            }
                            for view in under {
                                offered.insert(view.place, (*view, f64::NEG_INFINITY));
                            }
                        }
                        for (place, (_, distance)) in &offered {
                            window.offered.insert(reference(k, *place), *distance);
                        }
                        // A sold lot must be nearer than the edge by a margin
                        // many orders of magnitude above the rounding of a
                        // distance in floating point or in the rule's
                        // decimals, and far below any two costs that differ.
                        let edge = nth - 1e-9 * (nth + price);
                        (
                            offered.into_values().map(|(view, _)| view).collect(),
                            Some(edge),
                            partial,
                        )
                    }
                }
            };
            window.edges[k] = edge;
            // The lots not offered that the gate could count, those acquired
            // near the order, and one of each pool offered in part, so that
            // the rule does not exit it.
            let offered: BTreeSet<usize> = views.iter().map(|v| v.place).collect();
            let mut named = BTreeSet::new();
            for (place, ticket) in book.index.lots.iter().enumerate() {
                if offered.contains(&place) {
                    continue;
                }
                let in_part = partial.contains(&ticket.pool) && named.insert(ticket.pool);
                if near(ticket.metadata.day, today, SCREENING_DAYS) || in_part {
                    other_acquisitions.push(Acquisition {
                        symbol: name(ticket.pool),
                        pool: Some(name(ticket.pool)),
                        acquired: naive(date_of(ticket.metadata.day)),
                    });
                }
            }
            for v in &views {
                let units = v.units[0] + v.units[1];
                let ticks = self.share_ticks[v.pool];
                if units % ticks != 0 {
                    return Err(format!(
                        "a lot of {} is not a whole number of ten-thousandths of a share",
                        name(v.pool)
                    ));
                }
                // Inherited: dated at the death (26 U.S.C. 1014); 1091(a) counts only purchases.
                let acquired = naive(date_of(v.day));
                let [us_loss, canadian_loss] = could_lose(k, v)?;
                lots.push(Lot {
                    lot: reference(k, v.place),
                    symbol: name(v.pool),
                    quantity: Decimal::from_i128_with_scale(
                        i128::from(units / ticks),
                        SHARE_DIGITS,
                    ),
                    price_usd: self.pool_price(quotes[k], v.pool),
                    basis_usd: dollars(v.basis[0] + v.basis[1]),
                    holding_started: acquired,
                    acquired,
                    pool: Some(name(v.pool)),
                    canadian_loss,
                    us_loss,
                    bond: k == BOND,
                });
            }
        }

        let mut recent_losses: BTreeMap<String, Vec<NaiveDate>> = BTreeMap::new();
        for book in &self.books.pair {
            for (pool, day) in book.last_losses() {
                if today.saturating_sub(day) <= REPLACEMENT_DAYS {
                    recent_losses.insert(name(pool), vec![naive(date_of(day))]);
                }
            }
        }

        let mut sheltered = vec![];
        for (a, account) in self.state.cash.accounts.iter().enumerate() {
            if a == self.taxable {
                continue;
            }
            let [stock, bond] = stated.funds[a]
                .clone()
                .expect("a sheltered account's funds are named");
            let bought = |k: usize| self.books.bought[a][k].map(|day| naive(date_of(day)));
            sheltered.push(ShelteredAccount {
                account: a,
                name: stated.names[a].clone(),
                stock: Position {
                    symbol: stock,
                    value_usd: dollars(worth_of(account.units[STOCK], STOCK)?),
                },
                bond: Position {
                    symbol: bond,
                    value_usd: dollars(worth_of(account.units[BOND], BOND)?),
                },
                cash_usd: dollars(account.cash),
                last_bought: LastBought {
                    stock: bought(STOCK),
                    bond: bought(BOND),
                },
                withholding_rate: if self.pretax[a] {
                    Decimal::from_i128_with_scale(i128::from(self.withheld[a].0), 12)
                } else {
                    Decimal::ZERO
                },
            });
        }

        let quote = |k: usize| Quote {
            mark: self.pool_price(quotes[k], self.books.pair[k].purchase_pool()),
            pool: Some(name(self.books.pair[k].purchase_pool())),
        };
        Ok(Facts {
            as_of,
            taxable_usd,
            lots,
            other_acquisitions,
            recent_losses,
            sheltered,
            stock_buy: quote(STOCK),
            bond_buy: quote(BOND),
            cash_usd: dollars(self.state.cash.accounts[self.taxable].cash),
            window,
        })
    }
}
