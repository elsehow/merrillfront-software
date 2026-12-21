//! What the ledger states to the household's rebalancing rule: the facts of
//! [`rebalance::rule::PooledHousehold`] that come from the book, read at the
//! start of a month before any trade, and the window of taxable lots offered.
//!
//! - Each taxable lot is a lot of the security named by its Canadian pool.
//!   Its quantity is in rule shares: one rule share is `rule_share_usd`
//!   synthetic shares of its sleeve, that is `rule_share_usd * 1e8` share
//!   units, so a rule share is priced like a real fund's. Its price is exact,
//!   that number of synthetic shares at the integer quote; its basis is its US
//!   cost in cents; it was acquired, and its holding period starts, on the day
//!   its ticket carries (the day a whole step-up restarts it at).
//! - A lot is a Canadian loss when its proceeds at the mark, converted at the
//!   month's exchange rate, are below its owners' shares of their pooled
//!   Canadian cost, each to the cent.
//! - Each security's value is its pool's share units at the quote, rounded
//!   once, offered or not. The lots not offered that were acquired within the
//!   order review's screening days are stated as other acquisitions; the rule
//!   reads no other.
//! - Recent losses are each pool's last loss day, from the listed sales the
//!   ledger executed. Each sheltered account is stated with its name, its two
//!   funds' values at the quotes, its cash and the last day it bought each.
//!
//! # The window
//!
//! A lot's distance is how far its US cost per unit lies from its sleeve's
//! price per unit. Offered `n` lots of a sleeve, the ledger offers every lot
//! no further than the `n`th nearest. The rule, for a household whose stock is
//! one pooled company, sells a sleeve's lots in the order of that distance:
//! bonds by their gain or loss per dollar, stock by its gain or loss per share
//! over the price, which order the lots the same way since every lot of a
//! sleeve has one price. It skips only lots of no whole share and lots the
//! wash-sale gate holds back, which are loss lots; a walk stops when it has
//! what it wants or the lots run out. So a windowed basket is the one the full
//! list gives when, in each sleeve not offered whole,
//!
//! - every lot it sells is nearer than the window's edge by a margin far above
//!   the rounding of either side's arithmetic, so no lot outside comes first,
//!   and
//! - a lot it sold from, or an offered lot that is a loss in neither country,
//!   still has a whole share unsold, so the walk stopped because it had what
//!   it wanted.
//!
//! A sleeve the basket sells nothing of whose window holds only loss lots
//! is widened: without the gate's own list of the lots it held back, nothing
//! shows that the walk did not find them all held back.
//!
//! Otherwise the window of that sleeve is doubled, and a refused windowed
//! request is asked again with every lot. The lots outside the window that
//! the gate could count are among the other acquisitions in both requests.
use super::holdings::LotView;
use super::{BOND, Date, Ledger, STOCK, rate_of};
use crate::realization::date_of;
use books::basket::{SCREENING_DAYS, near};
use books::postings::{convert, worth};
use chrono::NaiveDate;
use rebalance::policy::RebalancingRule;
use rebalance::rule::{
    self, Acquisition, Basket, Holding, LastBought, Lot, PooledHousehold, Position, Quote,
    ShelteredAccount,
};
use rust_decimal::Decimal;
use std::collections::BTreeMap;

/// Share units in one synthetic share.
const SHARE: u64 = books::ledger::WHOLE;
/// An integer quote is a dollar price times ten to this.
const QUOTE_DIGITS: u32 = 10;

/// What the household states of its accounts that the book does not hold:
/// each account's name, the two funds each sheltered account holds, and the
/// synthetic shares of each sleeve in one rule share.
#[derive(Clone, Debug)]
pub(crate) struct Stated {
    names: Vec<String>,
    funds: Vec<Option<[String; 2]>>,
    rule_share_usd: [u32; 2],
}

impl Stated {
    /// Refused unless every account has a name of its own, every sheltered
    /// account and no other names its stock and bond funds, two different
    /// ones, and a rule share is a whole number of synthetic shares whose only
    /// prime factors are 2 and 5, so that every quantity is an exact decimal.
    pub(crate) fn new(
        ledger: &Ledger,
        names: Vec<String>,
        funds: Vec<Option<[String; 2]>>,
        rule_share_usd: [u32; 2],
    ) -> Result<Self, String> {
        let n = ledger.treatments.len();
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
            || (0..n).any(|a| {
                (a == ledger.taxable) == funds[a].is_some() || (a != ledger.taxable && !named(a))
            })
        {
            return Err(
                "name the two different funds of each sheltered account, and no other".into(),
            );
        }
        let decimal = |k: u32| {
            let mut k = k;
            for p in [2, 5] {
                while k > 0 && k % p == 0 {
                    k /= p;
                }
            }
            k == 1
        };
        if !rule_share_usd.into_iter().all(decimal) {
            return Err(
                "a rule share is a whole number of synthetic shares of the form 2^a 5^b".into(),
            );
        }
        Ok(Self {
            names,
            funds,
            rule_share_usd,
        })
    }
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

/// An offered lot as the window reads it.
#[derive(Clone, Copy, Debug)]
struct Offered {
    sleeve: usize,
    distance: f64,
    /// At a loss in neither country, so the gate never holds it back.
    gain: bool,
    whole: Decimal,
}

/// What a basket must show for the window it was chosen from to stand.
#[derive(Clone, Debug)]
pub(crate) struct Window {
    /// For each sleeve not offered whole, the distance every sold lot must be
    /// nearer than.
    edges: [Option<f64>; 2],
    offered: BTreeMap<usize, Offered>,
}

impl Window {
    /// For each sleeve, whether the full list would give the same sales.
    pub(crate) fn holds(&self, basket: &Basket) -> [bool; 2] {
        let mut sold: BTreeMap<usize, Decimal> = BTreeMap::new();
        for sale in &basket.sells {
            *sold.entry(sale.lot).or_default() += sale.shares;
        }
        [STOCK, BOND].map(|sleeve| {
            let Some(edge) = self.edges[sleeve] else {
                return true;
            };
            let inside = basket.sells.iter().all(|sale| {
                self.offered
                    .get(&sale.lot)
                    .is_some_and(|lot| lot.sleeve != sleeve || lot.distance < edge)
            });
            // A walk stops with a whole share left in a lot it sold from, or
            // in a lot the gate cannot hold back, only when it has what it
            // wants; a later walk of the sleeve starts from the same order.
            let satisfied = self.offered.iter().any(|(reference, lot)| {
                let sold = sold.get(reference).copied();
                lot.sleeve == sleeve
                    && (lot.gain || sold.is_some())
                    && lot.whole - sold.unwrap_or_default() >= Decimal::ONE
            });
            inside && satisfied
        })
    }
}

/// The facts of a month's request that come from the book.
pub(crate) struct Facts {
    pub(crate) as_of: NaiveDate,
    pub(crate) taxable: Vec<Holding>,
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
        month_target: Decimal,
        cash_needed_usd: Decimal,
        review: bool,
    ) -> (PooledHousehold, Window) {
        let household = PooledHousehold {
            as_of: self.as_of,
            rebalancing_rule,
            month_target,
            taxable: self.taxable,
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
/// whether a sleeve's window was widened to every lot, and whether a refused
/// windowed request was asked again with every lot.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Windowing {
    pub(crate) calls: u32,
    pub(crate) widened: u32,
    pub(crate) fallback: bool,
    pub(crate) refused: bool,
}

/// The lots offered at first in each sleeve.
pub(crate) const FIRST_WINDOW: usize = 16;

/// The rule's basket for the household `ask` gives for an offer, from a window
/// of `first` lots a sleeve: widened by doubling until the window stands, and
/// asked with every lot after a refusal. `lots` is each sleeve's number of
/// lots; a window that reaches it is the full list.
pub(crate) fn propose_windowed(
    first: usize,
    lots: [usize; 2],
    mut ask: impl FnMut(Offer) -> Result<(PooledHousehold, Window), String>,
) -> (Result<Basket, String>, Windowing) {
    let mut how = Windowing::default();
    let mut decide = |offer: Offer, how: &mut Windowing| {
        how.calls += 1;
        let (household, window) = ask(offer)?;
        Ok::<_, String>((
            rule::propose(rule::Request::single_company(household)?)?,
            window,
        ))
    };
    let whole = |n: usize, k: usize| (n < lots[k]).then_some(n);
    let mut sizes = [whole(first, STOCK), whole(first, BOND)];
    loop {
        let offer = Offer(sizes);
        let (basket, window) = match decide(offer, &mut how) {
            Ok(decided) => decided,
            Err(_) if offer != Offer::ALL => {
                how.refused = true;
                let full = decide(Offer::ALL, &mut how).map(|(basket, _)| basket);
                return (full, how);
            }
            Err(refusal) => return (Err(refusal), how),
        };
        let holds = window.holds(&basket);
        if holds == [true; 2] {
            return (Ok(basket), how);
        }
        how.widened += 1;
        for k in [STOCK, BOND] {
            if !holds[k] {
                sizes[k] = sizes[k].and_then(|n| whole(n.saturating_mul(2), k));
                how.fallback |= sizes[k].is_none();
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

/// `a * b / c` to the nearest whole number, halves up.
fn scaled(a: u64, b: u64, c: u64) -> u128 {
    (u128::from(a) * u128::from(b) + u128::from(c) / 2) / u128::from(c)
}

impl Ledger {
    /// Each sleeve's number of taxable lots.
    pub(crate) fn lot_counts(&self) -> [usize; 2] {
        self.books.each_ref().map(|h| h.index.lots.len())
    }

    /// The facts of `month`'s request from the book as it stands, with `level`
    /// the exchange level, `stated` what the household names, and `offer` the
    /// taxable lots offered for sale.
    pub(crate) fn rule_facts(
        &self,
        month: usize,
        level: f64,
        stated: &Stated,
        offer: Offer,
    ) -> Result<Facts, String> {
        let date = self.date(month);
        let today = crate::portfolio_state::proved::day(date);
        let as_of = naive(date);
        let fx = rate_of(self.usd_per_cad * level);
        let quotes = self.quotes();
        let worth_of = |units: u64, k: usize| {
            worth(units, quotes[k]).ok_or_else(|| "a holding's worth is out of range".to_string())
        };
        let name = |pool: usize| self.pool_names[pool].clone();

        let mut taxable = vec![];
        let (mut lots, mut other_acquisitions) = (vec![], vec![]);
        let mut window = Window {
            edges: [None; 2],
            offered: BTreeMap::new(),
        };
        for k in [STOCK, BOND] {
            let book = &self.books[k];
            let pools: std::collections::BTreeSet<usize> =
                book.index.lots.iter().map(|t| t.pool).collect();
            for pool in pools {
                let [first, second] = book.pool_entries(pool);
                taxable.push(Holding {
                    symbol: name(pool),
                    bond: k == BOND,
                    value_usd: dollars(worth_of(first.0 + second.0, k)?),
                });
            }
            let views: Vec<LotView> = book.lot_views().collect();
            // The sleeve's price and each lot's cost, in cents per share unit.
            let price = quotes[k] as f64 / 1e16;
            let distance = |v: &LotView| {
                let cost = (v.basis[0] + v.basis[1]) as f64 / (v.units[0] + v.units[1]) as f64;
                (cost - price).abs()
            };
            let distances: Vec<f64> = views.iter().map(distance).collect();
            let edge = match offer.0[k] {
                Some(n) if n < views.len() => {
                    let mut sorted = distances.clone();
                    let nth = n.saturating_sub(1);
                    sorted.select_nth_unstable_by(nth, f64::total_cmp);
                    Some(sorted[nth])
                }
                _ => None,
            };
            // A lot no further than the edge is offered; a sold lot must be
            // nearer than it by a margin many orders of magnitude above the
            // rounding of a distance in floating point or in the rule's
            // decimals, and far below any two costs that differ.
            window.edges[k] = edge.map(|r| r - 1e-9 * (r + price));
            let k_units = u64::from(stated.rule_share_usd[k]) * SHARE;
            let share_price = Decimal::from_i128_with_scale(
                i128::from(quotes[k]) * i128::from(stated.rule_share_usd[k]),
                QUOTE_DIGITS,
            );
            for (v, d) in views.iter().zip(&distances) {
                let units = v.units[0] + v.units[1];
                let acquired = naive(date_of(v.day));
                if edge.is_some_and(|r| *d > r) {
                    if near(v.day, today, SCREENING_DAYS) {
                        other_acquisitions.push(Acquisition {
                            symbol: name(v.pool),
                            pool: Some(name(v.pool)),
                            acquired,
                        });
                    }
                    continue;
                }
                let entries = book.pool_entries(v.pool);
                let canadian_cost: u128 = (0..2)
                    .filter(|&i| entries[i].0 > 0)
                    .map(|i| scaled(entries[i].1, v.units[i], entries[i].0))
                    .sum();
                let proceeds = worth_of(units, k)?;
                let canadian = convert(proceeds, fx).unwrap_or(u64::MAX);
                let reference = reference(k, v.place);
                let lot = Lot {
                    lot: reference,
                    symbol: name(v.pool),
                    quantity: Decimal::from(units) / Decimal::from(k_units),
                    price_usd: share_price,
                    basis_usd: dollars(v.basis[0] + v.basis[1]),
                    holding_started: acquired,
                    acquired,
                    pool: Some(name(v.pool)),
                    canadian_loss: u128::from(canadian) < canadian_cost,
                    bond: k == BOND,
                };
                window.offered.insert(
                    reference,
                    Offered {
                        sleeve: k,
                        distance: *d,
                        // The gate's own reading of a US loss at the marks.
                        gain: lot.quantity * lot.price_usd >= lot.basis_usd && !lot.canadian_loss,
                        whole: lot.quantity.floor(),
                    },
                );
                lots.push(lot);
            }
        }

        let mut recent_losses: BTreeMap<String, Vec<NaiveDate>> = BTreeMap::new();
        for book in &self.books {
            for (pool, day) in book.last_losses() {
                recent_losses.insert(name(pool), vec![naive(date_of(day))]);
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
            let bought = |k: usize| self.last_bought[a][k].map(|day| naive(date_of(day)));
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
            });
        }

        let quote = |k: usize| Quote {
            mark: Decimal::from_i128_with_scale(
                i128::from(quotes[k]) * i128::from(stated.rule_share_usd[k]),
                QUOTE_DIGITS,
            ),
            pool: Some(name(self.books[k].purchase_pool())),
        };
        Ok(Facts {
            as_of,
            taxable,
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
