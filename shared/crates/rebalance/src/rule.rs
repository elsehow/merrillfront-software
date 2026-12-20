//! One basket by rule, with no search.
//!
//! Every company has one target: its weight in the benchmark fund times the
//! household's stock total, read through the same fund look-through as the
//! company review. What the household holds above a target is that company's
//! excess, and drift is the sum of the excesses.
//!
//! The rule sells in three steps:
//!
//! 1. Band. When stock is outside its band the household trades to the
//!    destination. Above the band it sells stock and buys the bond fund; below
//!    it sells bonds and buys the benchmark fund.
//! 2. Company limit. A company further from its policy target than the limit,
//!    above or below, is brought back to the limit whatever the gain. This is
//!    the company review's own measure, so a basket that leaves no company
//!    outside the limit here passes that review at the marks.
//! 3. Excess. More stock is sold, and the benchmark fund bought, only while a
//!    sale carries no more gain or loss per dollar of excess it removes than
//!    the stated price.
//!
//! Stock sales are ordered by gain or loss per dollar of excess removed,
//! lowest first, so lots near their cost in the holdings furthest above target
//! go first. A fund is sold lot by lot. A directly held stock is sold as one
//! piece, its cheapest lots up to its company's excess, and only when the
//! piece is worth an order. Shares are whole.
//!
//! A directly held stock waits for the long-term rate: a gain lot that is not
//! yet long-term is not sold, and no gain lot is sold while the stock's last
//! one turns long-term by December 31. Funds do not wait.
//!
//! The rule knows no more about tax than that. The `proposal` module books the
//! basket and prices it with the tax engine.
use crate::cash_rows::{self, Opening, Schedule, Sold, cents, dollars, limit_cents, sale_rows};
use books::broker_cash as cash;
use chrono::{Datelike, Days, NaiveDate};
use domain::AssetClass;
use domain::currency::Currency;
use domain::symbol::Symbol;
use portfolio::units::{exact_units, from_cents};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tax::us::cap_gains::long_term_anniversary;
use tax_optimize::composition::{MarkedHolding, ProjectionRequest, project};

#[cfg(test)]
mod tests;

pub(crate) const RANGE: &str = "a purchase exceeds the cent book";

/// Company weights of one dollar, by company index.
type Weights = Vec<(usize, Decimal)>;

/// Stock as a share of the household: trade when outside the triggers, to the
/// nearer destination.
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Band {
    lower_trigger: Decimal,
    lower_destination: Decimal,
    upper_destination: Decimal,
    upper_trigger: Decimal,
}

impl Band {
    /// The four bounds as millionths of the household, in the order lower
    /// trigger, lower destination, upper destination, upper trigger; none when a
    /// bound is not a whole number of millionths, or is out of range.
    fn millionths(&self) -> Option<[u32; 4]> {
        let bound = |v: Decimal| exact_units(v, 6).and_then(|units| u32::try_from(units).ok());
        Some([
            bound(self.lower_trigger)?,
            bound(self.lower_destination)?,
            bound(self.upper_destination)?,
            bound(self.upper_trigger)?,
        ])
    }
}

/// What the broker charges, as the books post it: a commission on
/// each symbol's order and a spread on every traded dollar.
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fees {
    pub(crate) commission_per_share: Decimal,
    pub(crate) min_commission: Decimal,
    pub(crate) spread_rate: Decimal,
    /// How far above its mark a purchase's limit price is set.
    pub(crate) limit_buffer: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Quote {
    pub(crate) symbol: String,
    pub(crate) mark: Decimal,
}

/// A lot the caller offers for sale. The caller has already left out lots
/// that may not be sold (replacement-window losses, non-tradable positions).
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Lot {
    /// The caller's reference, returned unchanged.
    pub(crate) lot: usize,
    pub(crate) symbol: String,
    pub(crate) quantity: Decimal,
    pub(crate) price_usd: Decimal,
    pub(crate) basis_usd: Decimal,
    pub(crate) holding_started: NaiveDate,
    #[serde(default)]
    pub(crate) bond: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub(crate) schema_version: u32,
    pub(crate) as_of: NaiveDate,
    /// The look-through request with every marked holding of the household.
    pub(crate) projection: ProjectionRequest,
    pub(crate) lots: Vec<Lot>,
    pub(crate) band: Band,
    /// Most gain or loss, per dollar of excess removed, an excess sale may carry.
    pub(crate) max_gain_per_excess: Decimal,
    /// Least share of a sold dollar that must be excess for a holding to be
    /// sold for its excess.
    pub(crate) min_excess_share: Decimal,
    /// Allowance for spread and commission per dollar sold. It keeps lots at
    /// cost in holdings that are barely above target from being churned.
    pub(crate) trading_cost: Decimal,
    /// Least dollars of one symbol an excess sale may total.
    pub(crate) min_order_usd: Decimal,
    /// Furthest one company may stay from its policy target, above or below,
    /// as a share of the household: the company review's own limit.
    #[serde(default)]
    pub(crate) max_company_drift_weight: Option<Decimal>,
    pub(crate) stock_buy: Quote,
    pub(crate) bond_buy: Quote,
    pub(crate) fees: Fees,
    /// The USD cash in the account, and the least the household keeps. The
    /// cash beyond the reserve, with the proceeds, pays the fees and covers
    /// limit prices above the marks.
    pub(crate) cash_usd: Decimal,
    pub(crate) min_cash_reserve: Decimal,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Reason {
    Band,
    CompanyLimit,
    Excess,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Sale {
    pub lot: usize,
    pub symbol: String,
    pub shares: Decimal,
    pub value_usd: Decimal,
    pub gain_usd: Decimal,
    pub reason: Reason,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Purchase {
    pub symbol: String,
    pub shares: Decimal,
    pub mark: Decimal,
    pub limit: Decimal,
    /// The booked amounts, in whole cents: the shares at the mark and at the
    /// limit price, this order's commission and its spread allowance.
    pub mark_value_usd: Decimal,
    pub limit_value_usd: Decimal,
    pub commission_usd: Decimal,
    pub spread_usd: Decimal,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Excess {
    pub company: String,
    pub usd: Decimal,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Measures {
    pub household_usd: Decimal,
    pub stock_before_usd: Decimal,
    /// At the marks, after the whole-share purchases.
    pub stock_after_usd: Decimal,
    pub drift_before_usd: Decimal,
    /// As if every sale dollar were reinvested; whole shares leave a little cash.
    pub drift_after_usd: Decimal,
    pub largest_excess_before: Option<Excess>,
    pub largest_excess_after: Option<Excess>,
    /// Dollars the band asked to move.
    pub band_usd: Decimal,
    /// How far stock ends outside the band that applies after trading, in
    /// dollars: the destinations when stock opened outside the triggers, the
    /// triggers otherwise. Zero when it ends inside. Stock before and after (at
    /// the marks, after the whole-share purchases) and the household are rounded
    /// to whole cents, and the distance is the least amount in cents to add or
    /// remove to be inside.
    pub band_shortfall_usd: Decimal,
    pub sold_usd: Decimal,
    pub estimated_fees_usd: Decimal,
    pub gains_usd: Decimal,
    pub losses_usd: Decimal,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Basket {
    pub schema_version: u32,
    pub sells: Vec<Sale>,
    pub buys: Vec<Purchase>,
    pub measures: Measures,
    /// Symbols whose excess sales fell short of the minimum and were left out.
    pub below_minimum: Vec<String>,
    /// Companies still outside the limit because no offered lot moves them.
    pub outside_company_limit: Vec<String>,
    /// Stocks whose gain lots all wait for the long-term rate.
    pub held_back: Vec<HeldBack>,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct HeldBack {
    pub symbol: String,
    pub long_term_on: NaiveDate,
}

struct Held {
    lot: usize,
    symbol: Symbol,
    whole: Decimal,
    price: Decimal,
    gain_per_share: Decimal,
    /// Gain or loss per dollar sold, unsigned.
    cost: Decimal,
    /// The company of a directly held stock.
    company: Option<usize>,
}

struct Look {
    names: Vec<String>,
    by_symbol: BTreeMap<Symbol, Weights>,
    /// The benchmark's weights per dollar of stock.
    target: Weights,
}

fn require(ok: bool, reason: &str) -> Result<(), String> {
    if ok { Ok(()) } else { Err(reason.into()) }
}

/// Company weights of one dollar of each symbol, and the target's, from the
/// look-through itself, so the rule and the company review cannot disagree.
fn look(projection: &ProjectionRequest, symbols: &BTreeSet<Symbol>) -> Result<Look, String> {
    let equity = projection.allocation.equity.value();
    require(equity > Decimal::ZERO, "the allocation holds no stock")?;
    let mut unit = projection.clone();
    let mut index: BTreeMap<String, usize> = BTreeMap::new();
    let mut found = Look {
        names: vec![],
        by_symbol: BTreeMap::new(),
        target: vec![],
    };
    for (count, symbol) in symbols.iter().enumerate() {
        unit.holdings = vec![MarkedHolding {
            symbol: symbol.clone(),
            asset_class: AssetClass::Equity,
            value_usd: Currency::new(Decimal::ONE),
        }];
        let one = project(&unit).map_err(|e| e.to_string())?;
        let mut weights = vec![];
        for (company, row) in &one.companies {
            let at = *index.entry(company.clone()).or_insert_with(|| {
                found.names.push(company.clone());
                found.names.len() - 1
            });
            if row.actual_usd.amount() != Decimal::ZERO {
                weights.push((at, row.actual_usd.amount()));
            }
            if count == 0 && row.target_usd.amount() != Decimal::ZERO {
                found.target.push((at, row.target_usd.amount() / equity));
            }
        }
        found.by_symbol.insert(symbol.clone(), weights);
    }
    Ok(found)
}

/// The gain lots of directly held stocks that wait for the long-term rate, by
/// the caller's reference, and the stocks held back whole.
fn waiting(request: &Request) -> Result<(BTreeSet<usize>, Vec<HeldBack>), String> {
    let as_of = request.as_of;
    let year_end = NaiveDate::from_ymd_opt(as_of.year(), 12, 31).ok_or("as_of is out of range")?;
    let mut wait = BTreeSet::new();
    let mut stocks: BTreeMap<&str, (Vec<usize>, Option<NaiveDate>)> = BTreeMap::new();
    for lot in &request.lots {
        let direct = request
            .projection
            .book
            .direct
            .contains_key(&Symbol::new(lot.symbol.as_str()));
        if lot.bond || !direct || lot.quantity * lot.price_usd < lot.basis_usd {
            continue;
        }
        let (gains, latest) = stocks.entry(lot.symbol.as_str()).or_default();
        gains.push(lot.lot);
        let anniversary = long_term_anniversary(lot.holding_started);
        if as_of <= anniversary {
            wait.insert(lot.lot);
            let first = anniversary
                .checked_add_days(Days::new(1))
                .ok_or("a first long-term day is out of range")?;
            *latest = Some(latest.map_or(first, |day| day.max(first)));
        }
    }
    let mut held_back = vec![];
    for (symbol, (gains, latest)) in stocks {
        if let Some(long_term_on) = latest.filter(|day| *day <= year_end) {
            wait.extend(gains);
            held_back.push(HeldBack {
                symbol: symbol.into(),
                long_term_on,
            });
        }
    }
    Ok((wait, held_back))
}

fn drift(gap: &[Decimal]) -> Decimal {
    gap.iter().filter(|g| **g > Decimal::ZERO).sum()
}

fn largest(gap: &[Decimal], names: &[String]) -> Option<Excess> {
    let (at, usd) = gap
        .iter()
        .enumerate()
        .filter(|(_, g)| **g > Decimal::ZERO)
        .max_by(|a, b| a.1.cmp(b.1).then(b.0.cmp(&a.0)))?;
    Some(Excess {
        company: names[at].clone(),
        usd: *usd,
    })
}

/// One row a lot: a lot sold in two steps keeps the first step's reason.
fn merged(sales: impl Iterator<Item = Sale>) -> Vec<Sale> {
    let mut place: BTreeMap<usize, usize> = BTreeMap::new();
    let mut rows: Vec<Sale> = vec![];
    for sale in sales {
        if let Some(at) = place.get(&sale.lot) {
            rows[*at].shares += sale.shares;
            rows[*at].value_usd += sale.value_usd;
            rows[*at].gain_usd += sale.gain_usd;
        } else {
            place.insert(sale.lot, rows.len());
            rows.push(sale);
        }
    }
    rows
}

fn weight_of(weights: &Weights, company: usize) -> Decimal {
    weights
        .iter()
        .find(|(at, _)| *at == company)
        .map_or(Decimal::ZERO, |(_, w)| *w)
}

/// Whole shares that cover `dollars` at `price`, at most `available`.
fn shares_for(dollars: Decimal, price: Decimal, available: Decimal) -> Decimal {
    (dollars / price).ceil().max(Decimal::ZERO).min(available)
}

struct Run<'a> {
    request: &'a Request,
    look: &'a Look,
    held: &'a [Held],
    /// Positions in `held` of each direct stock's lots, closest to cost first.
    direct: &'a BTreeMap<Symbol, Vec<usize>>,
    /// Positions in `held` of each fund's lots (stocks that are not held
    /// directly), in ascending order.
    funds: &'a BTreeMap<Symbol, Vec<usize>>,
    buy: &'a Weights,
    household: Decimal,
    /// Stock dollars the band asks to sell (above the band).
    need: Decimal,
    gap: Vec<Decimal>,
    /// The benchmark's weight in each company, by company index.
    target: &'a [Decimal],
    /// Stock dollars above the policy's share of the household. A company's
    /// gap plus this much of its target is its distance from the policy target.
    above_policy: Decimal,
    sold: Decimal,
    /// Whole shares still unsold, by position in `held`.
    left: BTreeMap<usize, Decimal>,
    /// Direct stocks not yet sold as a piece.
    pieces: BTreeSet<Symbol>,
    sales: Vec<Sale>,
    unreachable: BTreeSet<usize>,
}

enum Pick {
    Lot(usize),
    Piece(Symbol, Vec<(usize, Decimal)>),
}

struct Candidate {
    key: Decimal,
    value: Decimal,
    order: usize,
    pick: Pick,
}

impl<'a> Run<'a> {
    /// Proceeds go to bonds until the band is met, then to the benchmark fund.
    fn against(&self) -> &'a Weights {
        if self.sold < self.need {
            &self.look.target
        } else {
            self.buy
        }
    }

    fn sell(&mut self, at: usize, shares: Decimal, reason: Reason) {
        if shares > Decimal::ZERO {
            let (look, held) = (self.look, &self.held[at]);
            let value = shares * held.price;
            for (company, weight) in &look.by_symbol[&held.symbol] {
                self.gap[*company] -= value * weight;
            }
            let to_bonds = value.min((self.need - self.sold).max(Decimal::ZERO));
            for (company, weight) in &look.target {
                self.gap[*company] += to_bonds * weight;
            }
            for (company, weight) in self.buy {
                self.gap[*company] += (value - to_bonds) * weight;
            }
            self.sold += value;
            self.above_policy -= to_bonds;
            self.sales.push(Sale {
                lot: held.lot,
                symbol: held.symbol.as_str().into(),
                shares,
                value_usd: value,
                gain_usd: shares * held.gain_per_share,
                reason,
            });
        }
        let rest = self.left[&at] - shares;
        if rest > Decimal::ZERO {
            self.left.insert(at, rest);
        } else {
            self.left.remove(&at);
        }
    }

    /// The cheapest unsold lots of one direct stock that cover `excess`, with
    /// their value and their gain or loss per dollar.
    fn piece(&self, symbol: &Symbol, excess: Decimal) -> (Vec<(usize, Decimal)>, Decimal, Decimal) {
        let (mut picks, mut value, mut cost) = (vec![], Decimal::ZERO, Decimal::ZERO);
        for at in &self.direct[symbol] {
            if value >= excess {
                break;
            }
            let Some(available) = self.left.get(at) else {
                continue;
            };
            let held = &self.held[*at];
            let shares = shares_for(excess - value, held.price, *available);
            if shares > Decimal::ZERO {
                picks.push((*at, shares));
                value += shares * held.price;
                cost += shares * held.price * held.cost;
            }
        }
        let rate = if value > Decimal::ZERO {
            cost / value
        } else {
            Decimal::ZERO
        };
        (picks, value, rate)
    }

    /// Sales that remove excess: each fund lot, and one piece per direct stock.
    fn candidates(&self) -> Vec<Candidate> {
        let (held, look, against) = (self.held, self.look, self.against());
        let over: Vec<bool> = self.gap.iter().map(|g| *g > Decimal::ZERO).collect();
        let excess_in = |weights: &Weights| -> Decimal {
            weights
                .iter()
                .filter(|(company, _)| over[*company])
                .map(|(_, weight)| *weight)
                .sum()
        };
        let replaced = excess_in(against);
        let rate = |symbol: &Symbol| excess_in(&look.by_symbol[symbol]) - replaced;
        let floor = self.request.min_excess_share;
        let trading = self.request.trading_cost;
        let mut found = vec![];
        // Only the lots of a fund whose rate reaches the floor are visited. No
        // two candidates tie on the whole of `cheapest`'s order, so the order
        // they are found in does not matter.
        for (symbol, lots) in self.funds {
            let removes = rate(symbol);
            if removes < floor {
                continue;
            }
            for at in lots {
                let Some(shares) = self.left.get(at) else {
                    continue;
                };
                let lot = &held[*at];
                found.push(Candidate {
                    key: (lot.cost + trading) / removes,
                    value: *shares * lot.price,
                    order: *at,
                    pick: Pick::Lot(*at),
                });
            }
        }
        for symbol in &self.pieces {
            let Some(first) = self.direct[symbol]
                .iter()
                .find(|at| self.left.contains_key(at))
            else {
                continue;
            };
            let company = held[*first].company.expect("pieces are direct stocks");
            let (excess, removes) = (self.gap[company], rate(symbol));
            if excess <= Decimal::ZERO || removes < floor {
                continue;
            }
            let (picks, value, cost) = self.piece(symbol, excess);
            if value > Decimal::ZERO && value >= self.request.min_order_usd {
                found.push(Candidate {
                    key: (cost + trading) / removes,
                    value,
                    order: *first,
                    pick: Pick::Piece(symbol.clone(), picks),
                });
            }
        }
        found
    }

    fn cheapest(found: Vec<Candidate>) -> Option<Candidate> {
        found.into_iter().min_by(|a, b| {
            a.key
                .cmp(&b.key)
                .then(b.value.cmp(&a.value))
                .then(a.order.cmp(&b.order))
        })
    }

    /// Take a candidate whole, or only as much as the band still needs.
    fn take(&mut self, candidate: Candidate, whole: bool, reason: Reason) {
        let picks = match candidate.pick {
            Pick::Lot(at) => vec![(at, self.left[&at])],
            Pick::Piece(symbol, picks) => {
                self.pieces.remove(&symbol);
                picks
            }
        };
        for (at, offered) in picks {
            let shares = if whole {
                offered
            } else {
                shares_for(self.need - self.sold, self.held[at].price, offered)
            };
            self.sell(at, shares, reason);
        }
    }

    /// Step 1 above the band: the cheapest excess first, then any stock lot
    /// closest to its cost.
    fn band(&mut self) {
        let mut walk: Option<(Vec<usize>, usize)> = None;
        while self.sold < self.need {
            if let Some(candidate) = Self::cheapest(self.candidates()) {
                let cheap = candidate.key <= self.request.max_gain_per_excess;
                self.take(candidate, cheap, Reason::Band);
                continue;
            }
            let held = self.held;
            // The lots by cost, then position, once. `left` only shrinks, so the
            // first one still unsold is the cheapest of those left.
            let walk = walk.get_or_insert_with(|| {
                let mut order: Vec<usize> = (0..held.len()).collect();
                order.sort_by(|a, b| held[*a].cost.cmp(&held[*b].cost).then(a.cmp(b)));
                (order, 0)
            });
            while walk.1 < walk.0.len() && !self.left.contains_key(&walk.0[walk.1]) {
                walk.1 += 1;
            }
            let Some(at) = walk.0.get(walk.1).copied() else {
                break;
            };
            let shares = shares_for(self.need - self.sold, held[at].price, self.left[&at]);
            self.sell(at, shares, Reason::Band);
        }
    }

    /// Step 2: bring every company within the limit as the company review
    /// measures it, against the policy's stock share of the household. A
    /// company above is reduced by selling the lots that hold it. A company
    /// below is raised by selling what holds least of it for the benchmark fund.
    fn company_limit(&mut self) {
        let Some(weight) = self.request.max_company_drift_weight else {
            return;
        };
        let (held, look, trading) = (self.held, self.look, self.request.trading_cost);
        let limit = weight * self.household;
        loop {
            let furthest = (0..self.gap.len())
                .filter(|at| !self.unreachable.contains(at))
                .map(|at| (at, self.gap[at] + self.above_policy * self.target[at]))
                .filter(|(_, off)| off.abs() > limit)
                .max_by(|a, b| a.1.abs().cmp(&b.1.abs()).then(b.0.cmp(&a.0)));
            let Some((company, off)) = furthest else {
                return;
            };
            let replaced = if self.sold < self.need {
                Decimal::ZERO
            } else {
                weight_of(self.buy, company)
            };
            let choice = self
                .left
                .keys()
                .copied()
                .filter_map(|at| {
                    let lot = &held[at];
                    let removes = weight_of(&look.by_symbol[&lot.symbol], company) - replaced;
                    let moves = if off > Decimal::ZERO {
                        removes
                    } else {
                        -removes
                    };
                    (moves > Decimal::ZERO).then(|| ((lot.cost + trading) / moves, at, moves))
                })
                .min_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
            let Some((_, at, moves)) = choice else {
                self.unreachable.insert(company);
                continue;
            };
            let shares = shares_for((off.abs() - limit) / moves, held[at].price, self.left[&at]);
            self.sell(at, shares, Reason::CompanyLimit);
        }
    }

    /// Step 3: excess within the price, cheapest first.
    fn excess(&mut self) {
        while let Some(candidate) = Self::cheapest(self.candidates()) {
            if candidate.key > self.request.max_gain_per_excess {
                break;
            }
            self.take(candidate, true, Reason::Excess);
        }
    }
}

fn validate(request: &Request) -> Result<(), String> {
    require(request.schema_version == 1, "unsupported schema")?;
    require(
        (1..=9999).contains(&request.as_of.year()),
        "as_of is outside years 1 to 9999",
    )?;
    let band = &request.band;
    require(
        Decimal::ZERO <= band.lower_trigger
            && band.lower_trigger <= band.lower_destination
            && band.lower_destination <= band.upper_destination
            && band.upper_destination <= band.upper_trigger
            && band.upper_trigger <= Decimal::ONE,
        "the band's triggers and destinations are out of order",
    )?;
    require(
        band.millionths().is_some(),
        "a band bound is not a whole number of millionths",
    )?;
    require(
        request.max_gain_per_excess >= Decimal::ZERO
            && request.trading_cost >= Decimal::ZERO
            && request.min_order_usd >= Decimal::ZERO
            && request.cash_usd >= Decimal::ZERO
            && request.min_cash_reserve >= Decimal::ZERO
            && request.fees.commission_per_share >= Decimal::ZERO
            && request.fees.min_commission >= Decimal::ZERO
            && (Decimal::ZERO..=Decimal::ONE).contains(&request.fees.spread_rate)
            && (Decimal::ZERO..=Decimal::ONE).contains(&request.fees.limit_buffer)
            && request.min_excess_share > Decimal::ZERO
            && request.min_excess_share <= Decimal::ONE,
        "a rule setting is out of range",
    )?;
    require(
        request
            .max_company_drift_weight
            .is_none_or(|w| w > Decimal::ZERO && w <= Decimal::ONE),
        "the company limit is out of range",
    )?;
    for quote in [&request.stock_buy, &request.bond_buy] {
        require(
            !quote.symbol.is_empty() && quote.mark > Decimal::ZERO,
            "a purchase needs a symbol and a positive mark",
        )?;
    }
    require(
        request.stock_buy.symbol != request.bond_buy.symbol,
        "the stock and bond purchases are the same symbol",
    )?;
    let mut seen = BTreeSet::new();
    for lot in &request.lots {
        require(
            !lot.symbol.is_empty()
                && lot.quantity > Decimal::ZERO
                && lot.price_usd > Decimal::ZERO
                && lot.basis_usd >= Decimal::ZERO
                && (1..=9999).contains(&lot.holding_started.year())
                && seen.insert(lot.lot),
            "a lot is unnamed, empty, unpriced, misdated or listed twice",
        )?;
    }
    Ok(())
}

pub fn propose(request: Request) -> Result<Basket, String> {
    validate(&request)?;
    let (mut household, mut stock) = (Decimal::ZERO, Decimal::ZERO);
    let mut stock_held: BTreeMap<Symbol, Decimal> = BTreeMap::new();
    for holding in &request.projection.holdings {
        let value = holding.value_usd.amount();
        household += value;
        if matches!(holding.asset_class, AssetClass::Equity | AssetClass::Reit) {
            stock += value;
            *stock_held.entry(holding.symbol.clone()).or_default() += value;
        }
    }
    require(household > Decimal::ZERO, "the household holds nothing")?;
    let buy_symbol = Symbol::new(request.stock_buy.symbol.as_str());
    let mut symbols: BTreeSet<Symbol> = stock_held.keys().cloned().collect();
    symbols.insert(buy_symbol.clone());
    for lot in request.lots.iter().filter(|lot| !lot.bond) {
        symbols.insert(Symbol::new(lot.symbol.as_str()));
    }
    let look = look(&request.projection, &symbols)?;
    let buy = &look.by_symbol[&buy_symbol];
    require(!buy.is_empty(), "the stock purchase has no look-through")?;

    let mut gap = vec![Decimal::ZERO; look.names.len()];
    for (symbol, value) in &stock_held {
        for (company, weight) in &look.by_symbol[symbol] {
            gap[*company] += value * weight;
        }
    }
    for (company, weight) in &look.target {
        gap[*company] -= stock * weight;
    }
    let drift_before = drift(&gap);
    let largest_before = largest(&gap, &look.names);

    let band = &request.band;
    let need = if stock > band.upper_trigger * household {
        stock - band.upper_destination * household
    } else {
        Decimal::ZERO
    };
    let short = if stock < band.lower_trigger * household {
        band.lower_destination * household - stock
    } else {
        Decimal::ZERO
    };

    // Step 1 below the band: bonds closest to their cost pay for the benchmark fund.
    let mut bond_sales = vec![];
    let mut bonds_sold = Decimal::ZERO;
    let mut bonds: Vec<&Lot> = request.lots.iter().filter(|lot| lot.bond).collect();
    let unsigned = |lot: &Lot| {
        let value = lot.quantity * lot.price_usd;
        (value - lot.basis_usd).abs() / value
    };
    bonds.sort_by(|a, b| unsigned(a).cmp(&unsigned(b)).then(a.lot.cmp(&b.lot)));
    for lot in bonds {
        if bonds_sold >= short {
            break;
        }
        let shares = shares_for(short - bonds_sold, lot.price_usd, lot.quantity.floor());
        if shares <= Decimal::ZERO {
            continue;
        }
        let value = shares * lot.price_usd;
        bonds_sold += value;
        bond_sales.push(Sale {
            lot: lot.lot,
            symbol: lot.symbol.clone(),
            shares,
            value_usd: value,
            gain_usd: value - lot.basis_usd * shares / lot.quantity,
            reason: Reason::Band,
        });
    }
    for (company, weight) in buy {
        gap[*company] += bonds_sold * weight;
    }
    for (company, weight) in &look.target {
        gap[*company] -= bonds_sold * weight;
    }

    let (wait, held_back) = waiting(&request)?;
    let held: Vec<Held> = request
        .lots
        .iter()
        .filter(|lot| !lot.bond && lot.quantity.floor() > Decimal::ZERO && !wait.contains(&lot.lot))
        .map(|lot| {
            let symbol = Symbol::new(lot.symbol.as_str());
            let gain_per_share = lot.price_usd - lot.basis_usd / lot.quantity;
            let company = request
                .projection
                .book
                .direct
                .get(&symbol)
                .and_then(|_| look.by_symbol[&symbol].first().map(|(at, _)| *at));
            Held {
                lot: lot.lot,
                whole: lot.quantity.floor(),
                price: lot.price_usd,
                gain_per_share,
                cost: gain_per_share.abs() / lot.price_usd,
                company,
                symbol,
            }
        })
        .collect();

    let mut direct: BTreeMap<Symbol, Vec<usize>> = BTreeMap::new();
    for (at, lot) in held.iter().enumerate() {
        if lot.company.is_some() {
            direct.entry(lot.symbol.clone()).or_default().push(at);
        }
    }
    for lots in direct.values_mut() {
        lots.sort_by(|a, b| held[*a].cost.cmp(&held[*b].cost).then(a.cmp(b)));
    }
    let mut funds: BTreeMap<Symbol, Vec<usize>> = BTreeMap::new();
    for (at, lot) in held.iter().enumerate() {
        if lot.company.is_none() {
            funds.entry(lot.symbol.clone()).or_default().push(at);
        }
    }

    let mut target = vec![Decimal::ZERO; look.names.len()];
    for (company, weight) in &look.target {
        target[*company] = *weight;
    }
    let equity = request.projection.allocation.equity.value();
    let mut skipped: BTreeSet<Symbol> = BTreeSet::new();
    let run = loop {
        let mut run = Run {
            request: &request,
            look: &look,
            held: &held,
            direct: &direct,
            funds: &funds,
            buy,
            household,
            need,
            gap: gap.clone(),
            target: &target,
            above_policy: stock + bonds_sold - equity * household,
            sold: Decimal::ZERO,
            left: held
                .iter()
                .enumerate()
                .filter(|(_, lot)| !skipped.contains(&lot.symbol))
                .map(|(at, lot)| (at, lot.whole))
                .collect(),
            pieces: held
                .iter()
                .filter(|lot| lot.company.is_some() && !skipped.contains(&lot.symbol))
                .map(|lot| lot.symbol.clone())
                .collect(),
            sales: vec![],
            unreachable: BTreeSet::new(),
        };
        run.band();
        run.company_limit();
        run.excess();
        // Selling excess for the benchmark fund moves every company a little:
        // look again so that none is left outside the limit.
        run.company_limit();
        // An excess sale below the minimum is not worth an order: leave the
        // symbol out and build again. Band and limit sales are never dropped.
        let mut totals: BTreeMap<&str, (Decimal, bool)> = BTreeMap::new();
        for sale in &run.sales {
            let entry = totals
                .entry(sale.symbol.as_str())
                .or_insert((Decimal::ZERO, true));
            entry.0 += sale.value_usd;
            entry.1 &= sale.reason == Reason::Excess;
        }
        let small: Vec<Symbol> = totals
            .iter()
            .filter(|(_, (value, excess_only))| *excess_only && *value < request.min_order_usd)
            .map(|(symbol, _)| Symbol::new(*symbol))
            .collect();
        if small.is_empty() {
            break run;
        }
        skipped.extend(small);
    };

    let stock_sold = run.sold;
    let sells = merged(bond_sales.into_iter().chain(run.sales));
    // Purchases at their limit prices, with every order's fees, are sized by
    // the proved cent arithmetic on the rows the verifier will book, so that
    // after every sale and purchase the closing cash stays at or above the
    // reserve. Bonds come first, up to the band's need.
    let lots: BTreeMap<usize, &Lot> = request.lots.iter().map(|lot| (lot.lot, lot)).collect();
    let sold: Vec<Sold> = sells
        .iter()
        .map(|sale| Sold {
            slot: sale.lot,
            symbol: &sale.symbol,
            held: lots[&sale.lot].quantity,
            quantity: sale.shares,
            price: lots[&sale.lot].price_usd,
        })
        .collect();
    let schedule = Schedule {
        min_commission: request.fees.min_commission,
        commission_per_share: request.fees.commission_per_share,
        spread_rate: request.fees.spread_rate,
    };
    let charges = schedule.charges()?;
    let sale_book = sale_rows(&sold, &schedule)?;
    let thresholds = Opening::new(request.cash_usd, request.min_cash_reserve)?;
    let sale_spread = cents(sale_book.spread)?;
    // With nothing sold nothing is bought, and the opening cash is not spent.
    let power = if sells.is_empty() {
        0
    } else {
        cash::buying_power(
            thresholds.opening,
            thresholds.protected(),
            &sale_book.rows,
            sale_spread,
        )
        .ok_or(
            "the sales' fees and the cash to keep exceed the opening cash and the sale proceeds, \
             or an amount exceeds the cent book",
        )?
    };
    let mut fees_cents = sale_spread;
    for row in &sale_book.rows {
        fees_cents += row.commission;
    }
    let mut power = power;
    let mut unspent = stock_sold + bonds_sold;
    let mut buys = vec![];
    let mut stock_shares = Decimal::ZERO;
    for (quote, is_stock) in [(&request.bond_buy, false), (&request.stock_buy, true)] {
        // The bond fund takes the band's need; the stock fund what the sales
        // raised at the marks less the bond purchase.
        let wanted = if is_stock {
            unspent
        } else {
            stock_sold.min(need)
        };
        let most = (wanted / quote.mark)
            .floor()
            .max(Decimal::ZERO)
            .to_u64()
            .ok_or("a purchase exceeds the share book")?;
        let limit = limit_cents(quote.mark, request.fees.limit_buffer)?;
        let priced = cash_rows::quote(0, quote.mark, limit, most)?;
        let bought = cash::size(power, &priced, &charges).ok_or(RANGE)?;
        power = cash::remaining(power, &bought).ok_or(RANGE)?;
        if bought.shares == 0 {
            continue;
        }
        let shares = Decimal::from(bought.shares);
        fees_cents += bought.row.commission + bought.spread;
        unspent -= shares * quote.mark;
        if is_stock {
            stock_shares = shares;
        }
        buys.push(Purchase {
            symbol: quote.symbol.clone(),
            shares,
            mark: quote.mark,
            limit: dollars(limit),
            mark_value_usd: dollars(bought.row.marked),
            limit_value_usd: dollars(bought.row.limit),
            commission_usd: dollars(bought.row.commission),
            spread_usd: dollars(bought.spread),
        });
    }
    let fees = dollars(fees_cents);
    let outside_company_limit = run
        .unreachable
        .iter()
        .map(|at| look.names[*at].clone())
        .collect();
    let gains = |positive: bool| -> Decimal {
        sells
            .iter()
            .map(|s| s.gain_usd)
            .filter(|g| (*g > Decimal::ZERO) == positive)
            .sum()
    };
    let stock_after = stock - stock_sold + stock_shares * request.stock_buy.mark;
    let [
        lower_trigger,
        lower_destination,
        upper_destination,
        upper_trigger,
    ] = request
        .band
        .millionths()
        .ok_or("a band bound is not a whole number of millionths")?;
    let band_shortfall = books::basket::band_shortfall(
        cents(household)?,
        cents(stock)?,
        cents(stock_after)?,
        lower_trigger,
        lower_destination,
        upper_destination,
        upper_trigger,
    );
    let measures = Measures {
        household_usd: household,
        stock_before_usd: stock,
        stock_after_usd: stock_after,
        drift_before_usd: drift_before,
        drift_after_usd: drift(&run.gap),
        largest_excess_before: largest_before,
        largest_excess_after: largest(&run.gap, &look.names),
        band_usd: need + short,
        band_shortfall_usd: from_cents(band_shortfall),
        sold_usd: stock_sold + bonds_sold,
        estimated_fees_usd: fees,
        gains_usd: gains(true),
        losses_usd: gains(false),
    };
    Ok(Basket {
        schema_version: 1,
        sells,
        buys,
        measures,
        below_minimum: skipped.iter().map(|s| s.as_str().into()).collect(),
        outside_company_limit,
        held_back,
    })
}
