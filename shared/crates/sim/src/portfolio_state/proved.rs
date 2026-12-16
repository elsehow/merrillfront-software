//! The simulator's lots on the proved books, beside the floating-point
//! book: roadmap item 12 (`shared/spec/README.md`), "the simulator's
//! accounting on the proved books". Every path keeps them by default,
//! realizing, as its cost book; a path whose opening installs a pooled cost
//! book keeps none, and a runner may keep none for comparison
//! ([`crate::MCRunner::without_proved_books`]) or only watch
//! ([`crate::MCRunner::with_proved_books`]).
//!
//! The books proved against `shared/spec` (`books::Books`), with two
//! countries, hold every lot of every account in whole cents and
//! hundred-millionths of a share, each account opened with its owners and
//! their weights, as the replacement journal last bound them. The US keeps
//! each owner's cost by lot; Canada keeps it by the security's pool in every
//! account it does not shelter (ITA s. 47(1), `portfolio::shelters::canada`)
//! and by lot elsewhere, as the holdings projection does. A security is its
//! symbol: the household names identical properties by one security, and a
//! custody opening names each security one property, of its own. Market maths stays
//! in floating point: returns and prices. Which lots a sale takes and how
//! much of each are the books' choice. What a sale realizes is the books': each
//! lot sold is sold once, its shares rounded to a hundred-millionth, at the
//! day's quote in whole cents a share (the price the month's level gives a
//! share, rounded to the nearest cent), its proceeds rounded to a cent, and
//! the cost each owner's record gives up is its share of their entry's cost
//! rounded down (`Lot.basisOf`): the lot's in the US, the pool's in Canada
//! where it pools. A purchase the books take in is paid at the day's quote
//! too. The gain each country's tax reads, the sale's proceeds in that
//! country's currency less that cost, and the loss the wash-sale journal
//! records, are what the books report.
//!
//! The books keep nominal cents, as tax law does. Under nominal accounting
//! the floating-point book re-expresses each lot's cost in each month's
//! purchasing power; the books never see that as a change of cost. Each
//! amount crossing to them is multiplied by the price level it is in (the
//! state's, or a sale's own: a spending sale's receipt is emitted after the
//! month's growth, at the sale point's level), and each crossing back divided
//! by it.
//!
//! A match is taken on the books as it is made ([`ProvedBooks::matched`]):
//! the replacement journal works out each matched loss in cents from the
//! books' sale, and the books split the matched shares off their lot
//! (`split`) and defer the loss into them (`defer`), each owner their part,
//! before any later trade.
//!
//! What the books cannot do, or what the simulator still decides in floating
//! point, is adopted from the floating-point book when the books sync: once a
//! turn's deaths are drawn, before the turn's spending is folded, and at the
//! turn's end. A lot the books have not seen is taken in at its cost rounded
//! to a cent; a purchase found there refuses the path, since every purchase
//! is taken in as it is settled ([`ProvedBooks::buy`], at the day's quote,
//! the journal handing each to the books with its matches). A rise in basis
//! outside a death is a deferral (`defer`)
//! into the entry the lot's shares are under, each owner their part, and a
//! fall a rebase. A part a matched loss split off that the books did not take
//! as the match was made is split there. Each is counted in [`ProvedStats`],
//! so the measurement says how much the books did themselves and how much
//! they took from the floating-point book.
//!
//! A death is the books' own ([`ProvedBooks::die`]), as
//! `Simulator/Death/Spec.lean` runs it: each country's rule on the shares
//! that stay, then the passing. In every account a country does not shelter
//! and whose share it does not carry over, a survivor's shares of each block
//! it counts as the dead owner's (`Passing.counted`, as §2040(b) counts
//! one-half of spouses' joint interest) are added up under the key their
//! record keeps them under and given their value in one step-up or deemed
//! sale (`rebase`). Then each block passes to whoever takes the dead owner's
//! share of its account (`pass`): their shares leave their record at their
//! cost, a pool's average where Canada pools, and go at the value the
//! country's rule gives those it counts as theirs, the rest at that cost, so
//! a spouse's rollover joins the dead spouse's pool to the survivor's at its
//! cost while a child deemed to acquire another account's shares takes them
//! at their value; and the account is retitled. A deemed sale's gain is
//! recorded on the day in the block's account. Each block is valued at its
//! whole-cent quote in its account on the day. When the books realize, the
//! floating-point book takes their costs.
//!
//! Every share that leaves an account leaves through the books as it leaves:
//! a sale, wherever it is taxed or in an account both countries shelter
//! (the rebalance's turnover, spending, a tax payment, the last death's
//! tax, a premium's pro-rata sale), or a gift in kind ([`ProvedBooks::give`]),
//! which realizes nothing. Which lots a sale takes, and how many
//! hundred-millionths of a share of each, the books choose
//! ([`ProvedBooks::choose`], through a [`Chooser`]): the same part of every
//! lot of a security, or its lots of the highest US cost a share first, from
//! what each holds on the books; the floating-point book only prices the
//! sale and keeps what it leaves. A gift in kind's lots are the books' choice
//! too ([`ProvedBooks::gift`]): those of the least US cost a dollar of value
//! first. A sync that finds a lot changed outside
//! the books (shrunk, gone, grown or moved) refuses the path: there is no
//! fallback.
//!
//! When the books realize, each lot's Canadian cost per share in the
//! floating-point book is the books' once synced: where Canada pools, its
//! owners' pools' average, so every decision and every later sale reads one
//! cost for a security's shares; and Canada's deemed sale at a death is of
//! the value less the cost the books hold. The US cost per share stays the
//! floating-point book's, which the books follow to the cent.
//!
//! Beside the proved books these keep a register of each lot as acquired (its
//! account, slot, security, date and shares) and each country's record of
//! the gains realized, by date and account, as `Simulator/Lots/Spec.lean`
//! keeps them. Gains on one date in one account are added together: what a
//! country taxes is a sum, so that changes nothing it reads.

use super::wash_sale::BookMatch;
use super::{RuntimeAccount, RuntimeLot};
use crate::realization::{IncomeLine, Realization};
use books::{Books, Key, Part};
use cashflow::TaxFacet;
use domain::id::{AccountId, LotId, MemberId};
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Date;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};

/// Hundred-millionths of a share in one share, as `portfolio::units` counts.
pub(crate) const SHARE_UNITS: f64 = 1e8;
/// Each country's books, the US first.
const COUNTRIES: usize = 2;
pub(crate) const US: usize = 0;
pub(crate) const CANADA: usize = 1;
/// Quantities this close are the same lot, unchanged: a tax payment keeps a
/// fraction of each lot, which floating point does not subtract back exactly.
const SAME_QUANTITY: f64 = 1e-9;
/// The person who owns an account no owner has been bound for.
const NOBODY: usize = 0;

/// What a path keeps beside its portfolio state for the measurement: the
/// proved books, if the runner asked for them, and the census of its lots.
/// Every clone of the state in a path shares one set of books; the runner
/// folds each turn into a clone and keeps it, and gives each path books of
/// its own when it starts.
#[derive(Clone, Default)]
pub(crate) struct Beside {
    books: Option<Arc<Mutex<ProvedBooks>>>,
    pub(crate) census: LotCensus,
    /// For a path opened from custody on these books
    /// (`opening_sales::CustodyBooks::Proved`), the
    /// property each security held or bought is, as the opening declares it:
    /// these books are its cost book, and realize unless its runner says
    /// otherwise. Securities declared one property are one security on the
    /// books. None for any other path.
    pub(crate) custody: Option<Arc<BTreeMap<Symbol, String>>>,
}

impl super::PortfolioState {
    /// US basis in cents across the live slots represented by a runtime lot.
    pub(crate) fn lot_us_basis(&self, id: LotId) -> Option<u64> {
        self.proved.with(|books| books.lot_us_basis(id)).flatten()
    }
}

/// Measurement is not part of the state: two states are equal whatever
/// their books and census, so an archive restored without them compares as it did.
impl PartialEq for Beside {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl std::fmt::Debug for Beside {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Beside")
            .field("books", &self.books.is_some())
            .field("census", &self.census)
            .finish()
    }
}

/// Whether a runner keeps the proved books on each path, and whether they
/// realize: by default every path keeps them, realizing, as its cost book.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum BooksChoice {
    #[default]
    Default,
    /// None, whatever the opening (for comparison only).
    Off,
    /// Kept, realizing or only watching.
    Keep { realize: bool },
}

impl BooksChoice {
    /// Whether a path from `state` keeps the books, and if so whether they
    /// realize.
    pub(crate) fn for_state(self, _state: &super::PortfolioState) -> Option<bool> {
        match self {
            BooksChoice::Default => Some(true),
            BooksChoice::Off => None,
            BooksChoice::Keep { realize } => Some(realize),
        }
    }
}

/// The most lots a path held at a turn's end, in one account and in all.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LotCensus {
    pub peak_in_account: usize,
    pub peak_total: usize,
}

/// What the proved books did over a path. Money in dollars unless named in
/// cents; each pair is the US's, then Canada's.
#[derive(Debug, Clone, Copy, Default, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ProvedStats {
    /// Lots sold through the books.
    pub sales: u64,
    /// Sales of less than a hundred-millionth of a share: the books sell
    /// nothing, and the floating-point book sells this much value.
    pub slivers: u64,
    pub sliver_value: f64,
    /// Lots sold before the books had seen them, priced from the sale line.
    pub unseen_sales: u64,
    /// Purchases the books took in as they were made, at the day's quote.
    #[serde(default)]
    pub bought: u64,
    /// Lots taken in at their cost (purchases, parts of split lots, merged
    /// lots, opening lots), and lots of less than a hundred-millionth of a
    /// share, which the books cannot hold.
    pub acquired: u64,
    pub sub_unit: u64,
    /// Lots given away in kind through the books, realizing nothing.
    pub given: u64,
    /// Sales whose lots the books chose.
    pub chosen: u64,
    /// Lots a strategy's scalar balance cleared before they were sold,
    /// taken off the books at their cost, realizing nothing.
    pub cleared: u64,
    /// Parts of lots a matched loss split off that the books split only
    /// when they synced, not as the match was made.
    pub split: u64,
    /// Parts of lots split on the books as a match was made, and the loss
    /// deferred into the parts then, in cents.
    pub matched: u64,
    pub matched_cents: [i64; COUNTRIES],
    /// Changes of basis taken from the floating-point book at a sync:
    /// deferrals, and rebases (any fall in basis).
    pub deferred: u64,
    pub deferred_cents: [i64; COUNTRIES],
    pub rebased: u64,
    /// Step-ups and deemed sales the books made at deaths, and the gains the
    /// deemed sales realized, in cents, each country's.
    #[serde(default)]
    pub died: u64,
    #[serde(default)]
    pub died_cents: [i64; COUNTRIES],
    /// Accounts whose dead owners' shares the books passed at a death, and
    /// accounts retitled.
    pub passed: u64,
    pub retitled: u64,
    /// The books' gain less the floating-point book's, added over every
    /// sale; its absolute value added up; the largest on one lot.
    pub gain_shift: [f64; COUNTRIES],
    pub gain_shift_abs: [f64; COUNTRIES],
    pub gain_shift_max: [f64; COUNTRIES],
    /// What the books hold at the path's end: slots ever used, lots held,
    /// acquisitions in the register and entries in each record.
    pub slots: u64,
    pub live: u64,
    pub register: u64,
    pub record: [u64; COUNTRIES],
}

/// A lot as the books last saw it in the floating-point book.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
struct Seen {
    account: u32,
    /// None for a lot of less than a hundred-millionth of a share.
    slot: Option<u32>,
    security: u32,
    quantity: f64,
    per_unit: [f64; COUNTRIES],
    generation: u32,
}

/// A lot as acquired, beside the books (`Acquisition`).
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
struct Acquired {
    #[allow(dead_code)]
    account: u32,
    #[allow(dead_code)]
    slot: u32,
    #[allow(dead_code)]
    security: u32,
    #[allow(dead_code)]
    acquired: Date,
    #[allow(dead_code)]
    shares: u64,
}

/// Gains realized on one date in one account, in cents (`Realized`).
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
struct Realized {
    date: Date,
    account: u32,
    gain: i64,
}

/// Why the books sync: after a death the books pass the dead owners' shares
/// and take no change of basis from the floating-point book, whose death
/// they made themselves ([`ProvedBooks::die`]); otherwise a rise is a
/// deferral.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Cause {
    Turn,
    Death,
}

/// An account as the books opened it: its index, and its owners as they
/// were bound when it was opened or last retitled.
#[derive(Debug, Clone)]
struct Opened {
    index: u32,
    owners: Option<TaxAttribution>,
}

/// What a country's rule at a death gives some of the dead owner's shares of
/// a block as they pass (the spec's `Valued`): how many, their value in that country's
/// cents, whether the difference from their cost is realized, and the key
/// their record holds them under.
#[derive(Debug, Clone, Copy)]
struct Valued {
    shares: u64,
    cents: u64,
    realized: bool,
    key: Key,
}

/// What a dead owner's `shares` of a block, which left their record at
/// `cost`, carry to their successors (`Valued.carry`, as the books' `pass`
/// works it out): the value a country's rule gives those it reaches, in
/// place of their part of the cost.
fn carry(cost: u64, shares: u64, value: &Valued) -> u64 {
    if 0 < value.shares && value.shares <= shares {
        cost - basis_of(cost, value.shares, shares) + value.cents
    } else {
        cost
    }
}

/// An amount in US cents in `country`'s cents, at `cad_to_usd`.
fn in_currency(country: usize, us: u64, cad_to_usd: f64) -> u64 {
    if country == CANADA {
        to_cents(us as f64 / 100. / cad_to_usd)
    } else {
        us
    }
}

/// Whom a dead owner's share of an account passes to, each with a weight
/// (`TaxAttribution::takers`), and how the account is held after.
#[derive(Debug, Clone)]
pub(crate) struct Taken {
    pub(crate) by: Vec<(MemberId, Decimal)>,
    pub(crate) after: TaxAttribution,
}

/// The security the simulated shares represent. The plan's own funds and
/// credited contracts have separate prices and separate Canadian pools.
/// Synthetic index shares in all other accounts share both.
#[derive(Default)]
struct Securities {
    shared: HashMap<Symbol, u32>,
    routed: HashMap<(u32, Symbol), u32>,
}

impl Securities {
    fn next(&self) -> u32 {
        u32::try_from(self.shared.len() + self.routed.len()).expect("security index fits")
    }

    fn index(&mut self, account: u32, symbol: &Symbol) -> u32 {
        if !self.routed.is_empty()
            && let Some(&security) = self.routed.get(&(account, symbol.clone()))
        {
            return security;
        }
        let next = self.next();
        *self.shared.entry(symbol.clone()).or_insert(next)
    }
}

pub(crate) struct ProvedBooks {
    books: Books,
    accounts: HashMap<AccountId, Opened>,
    /// Each member's number in the books; [`NOBODY`] is no one's.
    people: HashMap<MemberId, usize>,
    lots: HashMap<LotId, Seen>,
    /// The other slots a lot stands for on the books: lots the
    /// floating-point book merged into it, each kept in its own slot with
    /// its own cost, since a merge is no trade (`ProvedBooks::merge`).
    merged: HashMap<LotId, Vec<u32>>,
    /// Each slot a split made, by account and slot, and the slot it was
    /// split off: its security and acquisition are that slot's.
    splits: HashMap<(u32, u32), u32>,
    securities: Securities,
    register: Vec<Acquired>,
    record: [Vec<Realized>; COUNTRIES],
    generation: u32,
    /// Whether the books are taking in the path's opening lots.
    opening: bool,
    /// The price level the floating-point book's dollars are in at this
    /// call: its costs and proceeds are re-expressed in today's purchasing
    /// power under nominal accounting, while the books keep nominal cents, as
    /// tax law does. Each amount crossing to the books is multiplied by it,
    /// and each crossing back divided, so no re-expression reaches the books.
    pub(crate) level: f64,
    stats: ProvedStats,
    /// Accounts whose lots' US cost a death on the books changed, which the
    /// floating-point book takes at the next sync, when the books realize.
    stepped: Vec<u32>,
    /// Whether a sale's lines take the books' gains, each lot's Canadian
    /// cost is its pool's and a deemed sale's cost is theirs; otherwise the
    /// books only watch, and measure what they would have changed.
    pub(crate) realize: bool,
}

/// A date as the proved books count it: days from 1 January of year 0.
pub(crate) fn day(date: Date) -> u64 {
    let first = Date::from_ymd(1, 1, 1).expect("1 January of year 1");
    // Year 0 is a leap year: 1 January of year 1 is its day 366.
    u64::try_from(first.days_until(&date) + 366).unwrap_or(0)
}

/// Whole hundred-millionths of a share, rounded to the nearest.
pub(crate) fn to_units(quantity: f64) -> u64 {
    if quantity.is_finite() && quantity > 0. {
        (quantity * SHARE_UNITS).round() as u64
    } else {
        0
    }
}

/// Whole cents, rounded to the nearest; nothing below zero.
pub(crate) fn to_cents(dollars: f64) -> u64 {
    if dollars.is_finite() && dollars > 0. {
        (dollars * 100.).round() as u64
    } else {
        0
    }
}

/// A quote per share in whole cents: the price the month's level gives a
/// share, rounded to the nearest cent, as a trade is priced from the day's
/// quote (`Step.priced`).
fn quote(price: f64) -> u64 {
    to_cents(price)
}

/// What `units` hundred-millionths of a share come to at `quote` cents a
/// share, rounded to the nearest cent.
fn priced(units: u64, quote: u64) -> u64 {
    let units_per_share = SHARE_UNITS as u128;
    ((u128::from(units) * u128::from(quote) + units_per_share / 2) / units_per_share) as u64
}

/// Whether the books take a lot they have not seen as bought at the day's
/// quote: a purchase, its shares acquired the day they were bought, after the
/// books opened. Anything else (the opening, a lot moved or merged) is taken
/// in at the cost the floating-point book gives it.
fn bought(lot: &RuntimeLot, opening: bool) -> bool {
    !opening && lot.purchased_at == Some(lot.acquired_at)
}

/// The basis `units` of a lot of `held` take out of `basis`, as the books
/// work it out (`Lot.basisOf`).
fn basis_of(basis: u64, units: u64, held: u64) -> u64 {
    (u128::from(basis) * u128::from(units) / u128::from(held)) as u64
}

/// A member's number in the books, given the next free one if new.
fn person(people: &mut HashMap<MemberId, usize>, member: MemberId) -> usize {
    let next = people.len() + 1;
    *people.entry(member).or_insert(next)
}

/// An account's owners as the books hold them: each with their weight as a
/// whole number, their share scaled by the same power of ten, at most a
/// billion, as the holdings projection does. No owner bound, or none with
/// any weight, is [`NOBODY`]'s.
fn owner_parts(
    people: &mut HashMap<MemberId, usize>,
    owners: Option<&TaxAttribution>,
) -> Vec<Part> {
    let Some(owners) = owners else {
        return vec![Part {
            person: NOBODY,
            shares: 1,
        }];
    };
    weighted_parts(people, &owners.weights())
}

/// People with weights, each weight a whole number scaled by the same power
/// of ten, as [`owner_parts`] scales an account's owners. None with any
/// weight is [`NOBODY`]'s.
fn weighted_parts(
    people: &mut HashMap<MemberId, usize>,
    weights: &[(MemberId, Decimal)],
) -> Vec<Part> {
    let scale = weights
        .iter()
        .map(|(_, weight)| weight.scale())
        .max()
        .unwrap_or(0)
        .min(9);
    let unit = Decimal::from(10u64.pow(scale));
    let parts: Vec<Part> = weights
        .iter()
        .map(|&(member, weight)| Part {
            person: person(people, member),
            shares: (weight * unit)
                .round_dp_with_strategy(0, rust_decimal::RoundingStrategy::MidpointNearestEven)
                .to_u64()
                .unwrap_or(0),
        })
        .collect();
    if parts.iter().any(|part| part.shares > 0) {
        parts
    } else {
        vec![Part {
            person: NOBODY,
            shares: 1,
        }]
    }
}

/// The key a country keeps a lot's cost under: its security's pool where the
/// country pools in the account, the lot itself elsewhere (`Key.of`).
fn key(books: &Books, country: usize, account: usize, slot: usize, security: u32) -> Key {
    if books.pooled(country, account) {
        Key::Pool(security as usize)
    } else {
        Key::Lot(account, slot)
    }
}

/// Each owner of the block in an account's slot, with their shares of it.
fn holders<'a>(
    books: &'a Books,
    account: usize,
    slot: usize,
    people: &HashMap<MemberId, usize>,
) -> impl Iterator<Item = Part> + 'a {
    (0..=people.len())
        .map(move |person| Part {
            person,
            shares: books.owner_shares(account, slot, person),
        })
        .filter(|part| part.shares > 0)
}

/// The cost, in cents, the owners' records in a country hold for the block in
/// an account's slot: their entries under the lot, or, where the country
/// pools, each owner's shares of it at their pool's cost per share.
fn lot_cost(
    books: &Books,
    country: usize,
    account: usize,
    slot: usize,
    security: u32,
    holders: impl Iterator<Item = Part>,
) -> f64 {
    let key = key(books, country, account, slot, security);
    holders
        .map(|holder| {
            let (shares, cost) = books.entry(country, holder.person, key);
            match key {
                Key::Lot(..) => cost as f64,
                Key::Pool(_) if shares > 0 => cost as f64 * holder.shares as f64 / shares as f64,
                Key::Pool(_) => 0.,
            }
        })
        .sum()
}

impl ProvedBooks {
    /// Empty books. `properties`: the property each security is, where one
    /// is declared; securities declared one property share its index, so
    /// Canada pools their shares as one (ITA s. 47(1)).
    fn new(realize: bool, properties: Option<&BTreeMap<Symbol, String>>) -> Self {
        let mut securities = Securities::default();
        let mut named: BTreeMap<&str, u32> = BTreeMap::new();
        for (symbol, property) in properties.into_iter().flatten() {
            // Every index is less than the number of securities, so the
            // next new security's (that number) is never one taken.
            let next = u32::try_from(named.len()).expect("security index fits");
            let index = *named.entry(property.as_str()).or_insert(next);
            securities.shared.insert(symbol.clone(), index);
        }
        Self {
            realize,
            books: Books::new(COUNTRIES),
            accounts: HashMap::new(),
            people: HashMap::new(),
            lots: HashMap::new(),
            merged: HashMap::new(),
            splits: HashMap::new(),
            securities,
            register: Vec::new(),
            record: [Vec::new(), Vec::new()],
            generation: 0,
            opening: true,
            level: 1.,
            stats: ProvedStats::default(),
            stepped: Vec::new(),
        }
    }

    /// An account's index in the books, opened with its owners and with
    /// Canada pooling in it unless Canada shelters it, if new.
    fn account(
        accounts: &mut HashMap<AccountId, Opened>,
        people: &mut HashMap<MemberId, usize>,
        books: &mut Books,
        id: AccountId,
        kind: domain::AccountType,
        owners: Option<&TaxAttribution>,
    ) -> u32 {
        accounts
            .entry(id)
            .or_insert_with(|| {
                let pooled = vec![false, !portfolio::shelters::canada(kind)];
                let index = books.open_account(pooled, owner_parts(people, owners));
                Opened {
                    index: u32::try_from(index).expect("account index fits"),
                    owners: owners.cloned(),
                }
            })
            .index
    }

    /// The US cost the owners' records hold for the block in a slot.
    fn us_basis(&self, account: usize, slot: usize) -> u64 {
        holders(&self.books, account, slot, &self.people)
            .map(|holder| {
                self.books
                    .entry(US, holder.person, Key::Lot(account, slot))
                    .1
            })
            .sum()
    }

    fn lot_us_basis(&self, id: LotId) -> Option<u64> {
        let seen = self.lots.get(&id)?;
        Some(
            self.slots_of(id, seen)
                .iter()
                .copied()
                .map(|slot| self.us_basis(seen.account as usize, slot as usize))
                .sum(),
        )
    }

    /// The slots on the books a floating-point lot stands for that still
    /// hold shares: its own, and those of the lots merged into it.
    /// Most lots have never merged. Borrow the slot already stored on
    /// the lot, reserving an allocation for a merge with multiple slots.
    fn slots_of<'a>(&self, id: LotId, seen: &'a Seen) -> Cow<'a, [u32]> {
        let held = |slot: &u32| self.books.shares(seen.account as usize, *slot as usize) > 0;
        match self.merged.get(&id) {
            None if seen.slot.as_ref().is_some_and(held) => Cow::Borrowed(seen.slot.as_slice()),
            None => Cow::Borrowed(&[]),
            Some(merged) => Cow::Owned(
                seen.slot
                    .into_iter()
                    .chain(merged.iter().copied())
                    .filter(held)
                    .collect(),
            ),
        }
    }

    /// `amount` spread over `slots` by the shares each holds, rounded down
    /// and carried, so the parts add up to it.
    fn spread(&self, account: usize, slots: &[u32], amount: u64) -> Vec<u64> {
        let held: Vec<u64> = slots
            .iter()
            .map(|&slot| self.books.shares(account, slot as usize))
            .collect();
        let total: u64 = held.iter().sum();
        let mut before = 0u128;
        let mut given = 0u64;
        held.iter()
            .map(|&shares| {
                before += u128::from(shares);
                let upto = if total == 0 {
                    0
                } else {
                    (u128::from(amount) * before / u128::from(total)) as u64
                };
                let part = upto - given;
                given = upto;
                part
            })
            .collect()
    }

    /// Sell `units` of a lot at its US basis across the slots it stands for,
    /// each its part by its shares.
    fn sell_slots_at_basis(&mut self, id: LotId, seen: &Seen, units: u64) {
        let slots = self.slots_of(id, seen);
        let parts = self.spread(seen.account as usize, &slots, units);
        for (&slot, units) in slots.iter().zip(parts) {
            self.sell_at_basis(seen.account, slot, units);
        }
    }

    /// Sell all that is left of a lot, in every slot it stands for, at its
    /// US basis.
    fn retire_all(&mut self, id: LotId, seen: &Seen) {
        let slots = self.slots_of(id, seen);
        for &slot in slots.iter() {
            self.sell_at_basis(seen.account, slot, u64::MAX);
        }
        self.merged.remove(&id);
    }

    /// Take the floating-point book's merges of an account's lots: each lot
    /// merged into another keeps its slot, shares and cost on the books, and
    /// the lot it was merged into stands for it too. Its shares, cost and
    /// holding change in the floating-point book only.
    pub(crate) fn merge(
        &mut self,
        id: AccountId,
        account: &RuntimeAccount,
        merges: &[super::LotMerge],
    ) {
        let Some(index) = self.accounts.get(&id).map(|opened| opened.index) else {
            return;
        };
        for merge in merges {
            let Some(mut kept) = self.lots.get(&merge.destination).copied() else {
                continue;
            };
            if kept.account != index {
                continue;
            }
            let mut joined = self.merged.remove(&merge.destination).unwrap_or_default();
            for source in &merge.sources {
                if *source == merge.destination {
                    continue;
                }
                let Some(gone) = self.lots.get(source).copied() else {
                    continue;
                };
                if gone.account != index {
                    continue;
                }
                self.lots.remove(source);
                joined.extend(gone.slot);
                joined.extend(self.merged.remove(source).into_iter().flatten());
            }
            if kept.slot.is_none() && !joined.is_empty() {
                kept.slot = Some(joined.remove(0));
            }
            if let Some(lot) = account.lots_iter().find(|lot| lot.id == merge.destination) {
                kept.quantity = lot.quantity;
                kept.per_unit = self.nominal(lot);
            }
            self.lots.insert(merge.destination, kept);
            if !joined.is_empty() {
                self.merged.insert(merge.destination, joined);
            }
        }
    }

    /// A lot's cost per share in each country, in nominal dollars: the
    /// floating-point book's at the price level of this call.
    fn nominal(&self, lot: &RuntimeLot) -> [f64; COUNTRIES] {
        [
            lot.basis.us_per_unit * self.level,
            lot.basis.ca_per_unit * self.level,
        ]
    }

    /// Take a lot in at its nominal cost: the books pay its US cost (with
    /// cash that arrives for it), and Canada's records take it at its own
    /// cost. `level`: the price level the lot's cost is expressed at.
    #[allow(clippy::too_many_arguments)]
    fn acquire(
        books: &mut Books,
        securities: &mut Securities,
        register: &mut Vec<Acquired>,
        stats: &mut ProvedStats,
        account: u32,
        lot: &RuntimeLot,
        generation: u32,
        bought: bool,
        level: f64,
    ) -> Seen {
        let per_unit = [lot.basis.us_per_unit * level, lot.basis.ca_per_unit * level];
        let security = securities.index(account, &lot.symbol);
        let units = to_units(lot.quantity);
        if units == 0 {
            stats.sub_unit += 1;
            return Seen {
                account,
                slot: None,
                security,
                quantity: lot.quantity,
                per_unit,
                generation,
            };
        }
        let a = account as usize;
        let (us_cost, ca_cost) = if bought && per_unit[US] > 0. {
            // Paid at the day's quote, in each country converted at the
            // rate the floating-point book bought at.
            let us_cost = priced(units, quote(per_unit[US]));
            let ca_cost = to_cents(us_cost as f64 / 100. * per_unit[CANADA] / per_unit[US]);
            (us_cost, ca_cost)
        } else {
            (
                to_cents(lot.quantity * per_unit[US]),
                to_cents(lot.quantity * per_unit[CANADA]),
            )
        };
        books.deposit(a, us_cost);
        assert!(
            books.acquire(
                a,
                security as usize,
                day(lot.acquired_at),
                units,
                us_cost,
                &vec![us_cost, ca_cost]
            ),
            "the books buy a lot"
        );
        let slot = books.slots(a) - 1;
        register.push(Acquired {
            account,
            slot: slot as u32,
            security,
            acquired: lot.acquired_at,
            shares: units,
        });
        stats.acquired += 1;
        Seen {
            account,
            slot: Some(slot as u32),
            security,
            quantity: lot.quantity,
            per_unit,
            generation,
        }
    }

    /// Sell `units` of a lot at its US basis, and the proceeds leave: the US
    /// realizes nothing. Canada's records give up their cost of the shares.
    fn sell_at_basis(&mut self, account: u32, slot: u32, units: u64) {
        let (a, s) = (account as usize, slot as usize);
        let held = self.books.shares(a, s);
        let units = units.min(held);
        if units == 0 {
            return;
        }
        let proceeds = basis_of(self.us_basis(a, s), units, held);
        self.books
            .sell(a, s, units, proceeds)
            .expect("a lot sells shares it holds");
        assert!(self.books.withdraw(a, proceeds), "the proceeds leave");
    }

    /// Note a change of the lot's basis per share in the floating-point book,
    /// in cents, against the entry each country keeps its shares under, each
    /// owner their part by their shares of the lot.
    fn note_basis(
        &self,
        seen: &Seen,
        lot: &RuntimeLot,
        changes: &mut BTreeMap<(usize, usize, KeyOrder), i64>,
    ) {
        let now = self.nominal(lot);
        if now
            .iter()
            .zip(&seen.per_unit)
            .all(|(now, was)| now.to_bits() == was.to_bits())
        {
            return;
        }
        // Each slot the lot stands for takes its part of the change by its
        // shares; with none left, the books sold the whole lot and the
        // floating-point book kept a remainder of less than a billionth.
        let slots = self.slots_of(lot.id, seen);
        let a = seen.account as usize;
        for (country, (&now, &was)) in now.iter().zip(&seen.per_unit).enumerate() {
            if now.to_bits() == was.to_bits() {
                continue;
            }
            let change = ((lot.quantity * now - lot.quantity * was) * 100.).round();
            if !change.is_finite() || change == 0. {
                continue;
            }
            let sign = change.signum() as i64;
            let parts = self.spread(a, &slots, change.abs() as u64);
            for (&slot, cents) in slots.iter().zip(parts) {
                let s = slot as usize;
                let holders: Vec<_> = holders(&self.books, a, s, &self.people).collect();
                if holders.is_empty() || cents == 0 {
                    continue;
                }
                let key = key(&self.books, country, a, s, seen.security);
                for part in books::divide(&holders, cents) {
                    *changes
                        .entry((country, part.person, KeyOrder::of(key)))
                        .or_default() += sign * part.shares as i64;
                }
            }
        }
    }

    /// Take the changes of basis noted: a rise is a deferral into the entry,
    /// and a fall a rebase of the whole entry.
    fn adopt_basis(&mut self, changes: BTreeMap<(usize, usize, KeyOrder), i64>) {
        for ((country, person, key), change) in changes {
            let key = key.key();
            if change == 0 {
                continue;
            }
            if change > 0 {
                if self.books.defer(country, person, key, change as u64) {
                    self.stats.deferred += 1;
                    self.stats.deferred_cents[country] += change;
                }
                continue;
            }
            let (shares, cost) = self.books.entry(country, person, key);
            if shares == 0 {
                continue;
            }
            self.books
                .rebase(
                    country,
                    person,
                    key,
                    shares,
                    (cost as i64 + change).max(0) as u64,
                )
                .expect("a held entry is rebased");
            self.stats.rebased += 1;
        }
    }

    /// Pass each dead owner's shares of every block in a retitled account to
    /// its new owners, and retitle it: the books' death, after each country's
    /// rule has given the dead owners' shares their cost ([`Self::die`]).
    fn retitle(&mut self, owners: &BTreeMap<AccountId, TaxAttribution>) {
        let mut ids: Vec<(AccountId, u32)> = self
            .accounts
            .iter()
            .map(|(id, opened)| (*id, opened.index))
            .collect();
        ids.sort_by_key(|(_, index)| *index);
        for (id, index) in ids {
            let now = owners.get(&id);
            let was = self.accounts[&id].owners.clone();
            if was.as_ref() == now {
                continue;
            }
            let a = index as usize;
            let before: Vec<usize> = owner_parts(&mut self.people, was.as_ref())
                .iter()
                .map(|part| part.person)
                .collect();
            let successors = owner_parts(&mut self.people, now);
            let died: Vec<usize> = before
                .into_iter()
                .filter(|person| !successors.iter().any(|part| part.person == *person))
                .collect();
            if !died.is_empty() {
                for slot in 0..self.books.slots(a) {
                    for &person in &died {
                        let none = vec![0; COUNTRIES];
                        self.books.pass(a, slot, person, &successors, &none, &none);
                    }
                }
                self.stats.passed += 1;
            }
            self.books.retitle(a, successors);
            self.stats.retitled += 1;
            self.accounts
                .get_mut(&id)
                .expect("an opened account")
                .owners = now.cloned();
        }
    }

    /// Bring the books up to the floating-point book's lots: take in what is
    /// new, sell at its basis what shrank or went without a sale through the
    /// books, take each change of basis, pass a dead owner's shares, and give
    /// each lot Canada pools its owners' pools' cost per share.
    pub(crate) fn sync(
        &mut self,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        owners: &BTreeMap<AccountId, TaxAttribution>,
        split_from: &dyn Fn(AccountId, LotId) -> Option<LotId>,
        cause: Cause,
    ) {
        self.generation = self.generation.wrapping_add(1);
        let generation = self.generation;
        let mut changes = BTreeMap::new();
        for (id, account) in accounts
            .iter()
            .filter(|(_, account)| !account.overlay_managed)
        {
            let a = Self::account(
                &mut self.accounts,
                &mut self.people,
                &mut self.books,
                *id,
                account.account_type,
                owners.get(id),
            );
            // A part a matched loss split off a lot the books hold is split
            // off it on the books, and the loss deferred into it below.
            for lot in account.equity.lots.iter().chain(&account.bond.lots) {
                if lot.quantity > 0. && !self.lots.contains_key(&lot.id) {
                    if let Some(parent) = split_from(*id, lot.id) {
                        self.split(a, parent, lot, generation);
                    }
                }
            }
            for lot in account.equity.lots.iter().chain(&account.bond.lots) {
                if lot.quantity <= 0. {
                    continue;
                }
                let Some(mut seen) = self.lots.get(&lot.id).copied() else {
                    // Every purchase reaches the books as it is settled
                    // (`buy`): one found here was made outside them.
                    assert!(
                        !bought(lot, self.opening),
                        "a purchase reached the proved books only at a sync: {} shares of {}",
                        lot.quantity,
                        lot.symbol.as_str()
                    );
                    let seen = Self::acquire(
                        &mut self.books,
                        &mut self.securities,
                        &mut self.register,
                        &mut self.stats,
                        a,
                        lot,
                        generation,
                        bought(lot, self.opening),
                        self.level,
                    );
                    self.lots.insert(lot.id, seen);
                    continue;
                };
                // Less than a hundred-millionth of a share apart, or this
                // close, is the same lot: the books cannot hold the
                // difference.
                let same = to_units((seen.quantity - lot.quantity).abs()) == 0
                    || (seen.quantity - lot.quantity).abs()
                        <= SAME_QUANTITY * seen.quantity.abs().max(lot.quantity.abs());
                // Every share leaves through the books as it leaves (a sale,
                // a gift), and no lot moves or grows: the floating-point
                // book holds what the books do.
                assert!(
                    seen.account == a && same,
                    "a lot changed outside the proved books: {} shares as the books \
                     last saw it, {} now",
                    seen.quantity,
                    lot.quantity
                );
                // A death's change of cost is the books' own (`die`): the
                // floating-point book's is not taken.
                if cause == Cause::Turn {
                    self.note_basis(&seen, lot, &mut changes);
                }
                if seen.slot.is_some() && self.slots_of(lot.id, &seen).is_empty() {
                    // What the floating-point book still holds of a lot the
                    // books sold in full is a sliver.
                    seen.slot = None;
                    self.merged.remove(&lot.id);
                }
                seen.quantity = lot.quantity;
                seen.per_unit = self.nominal(lot);
                seen.generation = generation;
                self.lots.insert(lot.id, seen);
            }
        }
        // A lot the floating-point book no longer holds was sold or given in
        // full on the books, or merged into another.
        for (id, seen) in &self.lots {
            assert!(
                seen.generation == generation || self.slots_of(*id, seen).is_empty(),
                "a lot went outside the proved books: {} shares as the books last saw it",
                seen.quantity
            );
        }
        self.lots.retain(|_, seen| seen.generation == generation);
        let lots = &self.lots;
        self.merged.retain(|id, _| lots.contains_key(id));
        self.adopt_basis(changes);
        self.retitle(owners);
        if self.realize {
            self.pooled_costs(accounts);
            self.stepped_costs(accounts);
        }
    }

    /// Take in a lot bought in account `id` as the purchase is made: paid at
    /// the day's quote in whole cents (`Step.priced`), each owner's record
    /// taking their part at that cost. Nothing if the books already hold it
    /// (a match took it in as bought), or the account no longer holds it.
    pub(crate) fn buy(
        &mut self,
        id: AccountId,
        runtime: Option<&RuntimeAccount>,
        owners: Option<&TaxAttribution>,
        lot: LotId,
    ) {
        let Some(runtime) = runtime.filter(|account| !account.overlay_managed) else {
            return;
        };
        if self.lots.contains_key(&lot) {
            return;
        }
        let Some(held) = runtime
            .lots_iter()
            .find(|held| held.id == lot && held.quantity > 0.)
        else {
            return;
        };
        let a = Self::account(
            &mut self.accounts,
            &mut self.people,
            &mut self.books,
            id,
            runtime.account_type,
            owners,
        );
        let seen = Self::acquire(
            &mut self.books,
            &mut self.securities,
            &mut self.register,
            &mut self.stats,
            a,
            held,
            self.generation,
            bought(held, self.opening),
            self.level,
        );
        self.lots.insert(lot, seen);
        self.stats.bought += 1;
    }

    /// Split `lot`, a part a matched loss split off `parent`, off it on the
    /// books (`split`): its shares leave the parent's slot with their cost
    /// for a slot of their own, and the floating-point book's rise in their
    /// cost per share is deferred into them as the books sync. Nothing if the
    /// books do not hold the parent in this account.
    fn split(&mut self, account: u32, parent: LotId, lot: &RuntimeLot, generation: u32) {
        let Some(mut held) = self.lots.get(&parent).copied() else {
            return;
        };
        let Some(slot) = held.slot.filter(|_| held.account == account) else {
            return;
        };
        let a = account as usize;
        let units = to_units(lot.quantity).min(self.books.shares(a, slot as usize));
        if units == 0 || !self.books.split(a, slot as usize, units) {
            return;
        }
        self.splits
            .insert((account, (self.books.slots(a) - 1) as u32), slot);
        let part = Seen {
            account,
            slot: Some((self.books.slots(a) - 1) as u32),
            security: held.security,
            quantity: lot.quantity,
            per_unit: held.per_unit,
            generation,
        };
        held.quantity -= lot.quantity;
        self.lots.insert(parent, held);
        self.lots.insert(lot.id, part);
        self.stats.split += 1;
    }

    /// Take a match as it is made: split each part of the replacement lot
    /// after the first off it on the books (`split`), and defer into each
    /// part, each owner their part, the loss it replaced (`defer`). A lot the
    /// books have not seen is taken in first, as it stood before the match.
    /// A part of less than a hundred-millionth of a share stays with the lot
    /// on the books, and so does its loss.
    pub(crate) fn matched(
        &mut self,
        matched: &BookMatch,
        runtime: Option<&RuntimeAccount>,
        owners: Option<&TaxAttribution>,
    ) {
        let Some(runtime) = runtime.filter(|account| !account.overlay_managed) else {
            return;
        };
        let a = Self::account(
            &mut self.accounts,
            &mut self.people,
            &mut self.books,
            matched.account,
            runtime.account_type,
            owners,
        );
        let before = &matched.before;
        let mut parent = match self.lots.get(&before.id) {
            Some(seen) => *seen,
            None => {
                let seen = Self::acquire(
                    &mut self.books,
                    &mut self.securities,
                    &mut self.register,
                    &mut self.stats,
                    a,
                    before,
                    self.generation,
                    bought(before, self.opening),
                    self.level,
                );
                self.lots.insert(before.id, seen);
                seen
            }
        };
        if parent.account != a {
            // Not this account's on the books.
            return;
        }
        let level = self.level;
        let was = self.nominal(before);
        let moved = |seen: &Seen, part: &super::wash_sale::BookPart| {
            [0, 1].map(|k| seen.per_unit[k] + (part.per_unit[k] * level - was[k]))
        };
        // The slots the lot stands for: its own, and those of lots merged
        // into it. Each part after the first is split off them, each its
        // part by its shares, so a merged lot's part stands for a slot split
        // off each of them.
        let before_split = parent;
        let held = if before_split.slot.is_some() {
            self.slots_of(before.id, &before_split)
        } else {
            Cow::Borrowed(&[][..])
        };
        let mut slots: Vec<Vec<u32>> = Vec::with_capacity(matched.parts.len());
        for (index, part) in matched.parts.iter().enumerate() {
            if index == 0 {
                slots.push(Vec::new());
                continue;
            }
            let shares: u64 = held
                .iter()
                .map(|&slot| self.books.shares(a as usize, slot as usize))
                .sum();
            let units = to_units(part.quantity).min(shares.saturating_sub(1));
            let mut taken = Vec::new();
            if units > 0 {
                for (&slot, units) in held.iter().zip(self.spread(a as usize, &held, units)) {
                    if units > 0 && self.books.split(a as usize, slot as usize, units) {
                        let new = (self.books.slots(a as usize) - 1) as u32;
                        self.splits.insert((a, new), slot);
                        taken.push(new);
                    }
                }
                self.stats.matched += 1;
            }
            parent.quantity -= part.quantity;
            self.lots.insert(
                part.id,
                Seen {
                    account: a,
                    slot: taken.first().copied(),
                    security: parent.security,
                    quantity: part.quantity,
                    per_unit: moved(&parent, part),
                    generation: parent.generation,
                },
            );
            if taken.len() > 1 {
                self.merged.insert(part.id, taken[1..].to_vec());
            }
            slots.push(taken);
        }
        if let Some(first) = matched.parts.first() {
            parent.per_unit = moved(&parent, first);
        }
        self.lots.insert(before.id, parent);
        // Each part's loss, deferred into its slots by their shares (into
        // the lot's own where it was not split off), each owner their part.
        for (part, taken) in matched.parts.iter().zip(slots) {
            let into: &[u32] = if taken.is_empty() { &held } else { &taken };
            for (country, &cents) in part.cents.iter().enumerate() {
                if cents == 0 {
                    continue;
                }
                for (&slot, cents) in into.iter().zip(self.spread(a as usize, into, cents)) {
                    let s = slot as usize;
                    let holders: Vec<_> =
                        holders(&self.books, a as usize, s, &self.people).collect();
                    let key = key(&self.books, country, a as usize, s, parent.security);
                    for share in books::divide(&holders, cents) {
                        if share.shares > 0
                            && self.books.defer(country, share.person, key, share.shares)
                        {
                            self.stats.matched_cents[country] += share.shares as i64;
                        }
                    }
                }
            }
        }
    }

    /// The death of `died` on `date` on the books, as `Household.die` runs it
    /// (`Simulator/Death/Spec.lean`). Each block is valued at its whole-cent
    /// quote, the price the month's level gives a share of its security in
    /// its account, Canada's value the US's converted at `cad_to_usd`.
    ///
    /// First each country's rule on the shares that stay
    /// (`TaxTreatment.atDeathOn`): in each account `rulings` names a
    /// country's rule for, a survivor's shares of each block the country
    /// counts as the dead owner's (`Passing.counted`, as §2040(b) counts
    /// one-half of spouses' joint interest) are added up under the key the
    /// member's record keeps them under, and given their value in one step-up
    /// or deemed sale. Then, in each account `takers` names whom the dead
    /// owner's share passes to and the owners after, each block passes
    /// (`Books.pass`): the dead owner's shares leave their record at their
    /// cost and go to the takers, those a country counts as theirs at their
    /// value (`TaxTreatment.valued`), the difference stepped up or realized,
    /// and the rest at that cost; then the account is retitled. A deemed
    /// sale's gain is recorded on `date` in the block's account.
    ///
    /// An account no one takes (the last death of a household with no heirs,
    /// whose estate is not modeled) stays with the dead owner, and after
    /// every other account has passed their shares there are given their
    /// value where they are, each block's gain as passing would realize it.
    /// Returns each deemed sale's gain, by account and member, in Canada's
    /// currency in the floating-point book's dollars.
    pub(crate) fn die(
        &mut self,
        died: MemberId,
        rulings: &BTreeMap<AccountId, [Option<Ruling>; COUNTRIES]>,
        takers: &BTreeMap<AccountId, Taken>,
        accounts: &BTreeMap<AccountId, RuntimeAccount>,
        cad_to_usd: f64,
        date: Date,
    ) -> Vec<DeemedGain> {
        let dead = person(&mut self.people, died);
        // The accounts on the books, in their order.
        let mut order: Vec<(u32, AccountId)> = accounts
            .keys()
            .filter_map(|id| self.accounts.get(id).map(|opened| (opened.index, *id)))
            .collect();
        order.sort();
        // Value all blocks of the same security at one nominal quote in
        // cents. A routed contract is its own security from the opening.
        let mut quotes: HashMap<u32, u64> = HashMap::new();
        for (_, id) in &order {
            let account = &accounts[id];
            for sleeve in [&account.equity, &account.bond] {
                let common = sleeve.common_quote();
                for lot in sleeve.lots.iter().filter(|lot| lot.quantity > 0.) {
                    if let Some(seen) = self.lots.get(&lot.id) {
                        quotes
                            .entry(seen.security)
                            .or_insert_with(|| quote(common * lot.price_weight * self.level));
                    }
                }
            }
        }
        // Each slot holding shares in each account, with its security.
        let mut slots: BTreeMap<u32, Vec<(usize, u32)>> = BTreeMap::new();
        for (id, seen) in &self.lots {
            for &slot in self.slots_of(*id, seen).iter() {
                slots
                    .entry(seen.account)
                    .or_default()
                    .push((slot as usize, seen.security));
            }
        }
        for held in slots.values_mut() {
            held.sort();
        }
        let ids: HashMap<u32, AccountId> = order.iter().copied().collect();
        // The dead owner's shares of each block each country's rule gives
        // their value, by account and slot: how many, their value in that
        // country's cents, and whether the difference is realized.
        let mut valued: BTreeMap<(usize, usize), [Option<Valued>; COUNTRIES]> = BTreeMap::new();
        let mut gains = Vec::new();
        for country in 0..COUNTRIES {
            // A survivor's shares the country's rule reaches under each key
            // of their record: how many, their value in US cents, the first
            // account holding some, and whether the rule is a deemed sale.
            let mut reached: BTreeMap<(usize, KeyOrder), (u64, u64, u32, bool)> = BTreeMap::new();
            for &(index, id) in &order {
                let Some(ruling) = rulings.get(&id).and_then(|rules| rules[country]) else {
                    continue;
                };
                let a = index as usize;
                for &(slot, security) in slots.get(&index).into_iter().flatten() {
                    let holders: Vec<_> = holders(&self.books, a, slot, &self.people).collect();
                    if holders.is_empty() {
                        continue;
                    }
                    let quote = *quotes.get(&security).expect("a held security has a quote");
                    let count: Vec<Part> = if ruling.alike {
                        holders
                            .iter()
                            .map(|holder| Part {
                                person: holder.person,
                                shares: 1,
                            })
                            .collect()
                    } else {
                        holders.clone()
                    };
                    let key = KeyOrder::of(key(&self.books, country, a, slot, security));
                    for holder in &holders {
                        let units = counted(&holders, &count, dead, holder.person);
                        if units == 0 {
                            continue;
                        }
                        let value = priced(units, quote);
                        if holder.person == dead {
                            valued.entry((a, slot)).or_default()[country] = Some(Valued {
                                shares: units,
                                cents: in_currency(country, value, cad_to_usd),
                                realized: ruling.deemed_sale,
                                key: key.key(),
                            });
                            continue;
                        }
                        let entry = reached.entry((holder.person, key)).or_insert((
                            0,
                            0,
                            index,
                            ruling.deemed_sale,
                        ));
                        entry.0 += units;
                        entry.1 += value;
                    }
                }
                if country == US {
                    self.stepped.push(index);
                }
            }
            for ((member, key), (units, us, first, deemed_sale)) in reached {
                let value = in_currency(country, us, cad_to_usd);
                let cost = self
                    .books
                    .rebase(country, member, key.key(), units, value)
                    .expect("a country's rule at a death is never refused");
                self.stats.died += 1;
                if deemed_sale {
                    let gain = value as i64 - cost as i64;
                    self.realize_at_death(
                        country,
                        first,
                        ids[&first],
                        member,
                        gain,
                        date,
                        &mut gains,
                    );
                }
            }
        }
        // Each block passes, in the household's order, its dead owner's
        // shares at what they carry, and the account is retitled.
        for &(index, id) in &order {
            let Some(taken) = takers.get(&id) else {
                continue;
            };
            let a = index as usize;
            let successors = weighted_parts(&mut self.people, &taken.by);
            for slot in 0..self.books.slots(a) {
                let each = valued.remove(&(a, slot)).unwrap_or_default();
                let dying = self.books.owner_shares(a, slot, dead);
                let mut carried = [0; COUNTRIES];
                for (country, value) in each.iter().enumerate() {
                    if let Some(value) = value {
                        let (held, cost) = self.books.entry(country, dead, value.key);
                        let left = basis_of(cost, dying, held);
                        carried[country] = carry(left, dying, value) as i64 - left as i64;
                    }
                }
                let reached: Vec<u64> = each.iter().map(|v| v.map_or(0, |v| v.shares)).collect();
                let values: Vec<u64> = each.iter().map(|v| v.map_or(0, |v| v.cents)).collect();
                self.books
                    .pass(a, slot, dead, &successors, &reached, &values);
                for (country, value) in each.iter().enumerate() {
                    if let Some(value) = value {
                        self.stats.died += 1;
                        if value.realized {
                            self.realize_at_death(
                                country,
                                index,
                                id,
                                dead,
                                carried[country],
                                date,
                                &mut gains,
                            );
                        }
                    }
                }
            }
            self.books
                .retitle(a, owner_parts(&mut self.people, Some(&taken.after)));
            self.accounts
                .get_mut(&id)
                .expect("an opened account")
                .owners = Some(taken.after.clone());
            self.stats.passed += 1;
            self.stats.retitled += 1;
        }
        // What is left stays with the dead owner: given its value where it
        // is, block by block in the household's order, each block's shares
        // taking their part of what is left of the entry they are under.
        let mut left: BTreeMap<(usize, KeyOrder), (u64, u64, i64)> = BTreeMap::new();
        for ((a, slot), each) in valued {
            let dying = self.books.owner_shares(a, slot, dead);
            for (country, value) in each.iter().enumerate() {
                let Some(value) = value else {
                    continue;
                };
                let entry = left
                    .entry((country, KeyOrder::of(value.key)))
                    .or_insert_with(|| {
                        let (held, cost) = self.books.entry(country, dead, value.key);
                        (held, cost, 0)
                    });
                let cost = basis_of(entry.1, dying, entry.0);
                entry.0 -= dying;
                entry.1 -= cost;
                let difference = carry(cost, dying, value) as i64 - cost as i64;
                entry.2 += difference;
                self.stats.died += 1;
                if value.realized {
                    let index = a as u32;
                    self.realize_at_death(
                        country,
                        index,
                        ids[&index],
                        dead,
                        difference,
                        date,
                        &mut gains,
                    );
                }
            }
        }
        for ((country, key), (_, _, difference)) in left {
            let (held, cost) = self.books.entry(country, dead, key.key());
            self.books
                .rebase(
                    country,
                    dead,
                    key.key(),
                    held,
                    (cost as i64 + difference) as u64,
                )
                .expect("the dead owner's shares are given their value where they are");
        }
        gains
    }

    /// Record a gain a death realized for `member` in `country`, in the
    /// account with index `index` and id `id`: in the record of the day, and,
    /// for Canada, among the deemed gains the death returns.
    #[allow(clippy::too_many_arguments)]
    fn realize_at_death(
        &mut self,
        country: usize,
        index: u32,
        id: AccountId,
        member: usize,
        gain: i64,
        date: Date,
        gains: &mut Vec<DeemedGain>,
    ) {
        self.stats.died_cents[country] += gain;
        let entries = &mut self.record[country];
        match entries.last_mut() {
            Some(last) if last.date == date && last.account == index => last.gain += gain,
            _ => entries.push(Realized {
                date,
                account: index,
                gain,
            }),
        }
        if country != CANADA {
            return;
        }
        let member = self
            .people
            .iter()
            .find(|(_, number)| **number == member)
            .map(|(id, _)| *id)
            .expect("a member on the books");
        let gain = gain as f64 / 100. / self.level;
        match gains.last_mut() {
            Some(last) if last.account == id && last.member == member => last.gain += gain,
            _ => gains.push(DeemedGain {
                account: id,
                member,
                gain,
            }),
        }
    }

    /// Give each lot in an account whose US cost a death on the books changed
    /// the cost the books hold for it, a share, in the floating-point book
    /// and as seen.
    fn stepped_costs(&mut self, accounts: &mut BTreeMap<AccountId, RuntimeAccount>) {
        if self.stepped.is_empty() {
            return;
        }
        let stepped = std::mem::take(&mut self.stepped);
        for (id, account) in accounts.iter_mut() {
            let Some(index) = self.accounts.get(id).map(|opened| opened.index) else {
                continue;
            };
            if !stepped.contains(&index) {
                continue;
            }
            let a = index as usize;
            for lot in account
                .equity
                .lots
                .iter_mut()
                .chain(account.bond.lots.iter_mut())
            {
                let Some(seen) = self.lots.get(&lot.id).copied() else {
                    continue;
                };
                if seen.account != index {
                    continue;
                }
                let slots = self.slots_of(lot.id, &seen);
                let units: u64 = slots
                    .iter()
                    .map(|&slot| self.books.shares(a, slot as usize))
                    .sum();
                if units == 0 {
                    continue;
                }
                let cents: u64 = slots
                    .iter()
                    .map(|&slot| self.us_basis(a, slot as usize))
                    .sum();
                let per_unit = cents as f64 / 100. / (units as f64 / SHARE_UNITS);
                lot.basis.us_per_unit = per_unit / self.level;
                if let Some(seen) = self.lots.get_mut(&lot.id) {
                    seen.per_unit[US] = per_unit;
                }
            }
        }
    }

    /// The shares a lot holds on the books, over every slot it stands for,
    /// and the Canadian cost its owners' records hold for them, in cents.
    fn held_cost(&self, id: LotId, seen: &Seen) -> (u64, f64) {
        let a = seen.account as usize;
        self.slots_of(id, seen)
            .iter()
            .copied()
            .fold((0, 0.), |(units, cents), slot| {
                let s = slot as usize;
                let holders = holders(&self.books, a, s, &self.people);
                (
                    units + self.books.shares(a, s),
                    cents + lot_cost(&self.books, CANADA, a, s, seen.security, holders),
                )
            })
    }

    /// Give each lot in an account where Canada pools its owners' pools' cost
    /// per share, in the floating-point book and as seen.
    fn pooled_costs(&mut self, accounts: &mut BTreeMap<AccountId, RuntimeAccount>) {
        for (id, account) in accounts.iter_mut() {
            let Some(opened) = self.accounts.get(id) else {
                continue;
            };
            let a = opened.index as usize;
            if !self.books.pooled(CANADA, a) {
                continue;
            }
            for lot in account
                .equity
                .lots
                .iter_mut()
                .chain(account.bond.lots.iter_mut())
            {
                let Some(seen) = self.lots.get(&lot.id).copied() else {
                    continue;
                };
                if seen.account as usize != a {
                    continue;
                }
                let (units, cents) = self.held_cost(lot.id, &seen);
                if units == 0 {
                    continue;
                }
                let per_unit = cents / 100. / (units as f64 / SHARE_UNITS);
                lot.basis.ca_per_unit = per_unit / self.level;
                if let Some(seen) = self.lots.get_mut(&lot.id) {
                    seen.per_unit[CANADA] = per_unit;
                }
            }
        }
    }

    /// The Canadian cost, in dollars, the books hold for an account's lots:
    /// each lot's owners' entries under it, or, where Canada pools, their
    /// shares of it at their pools' average. A lot the books have not seen
    /// is at the floating-point book's cost.
    pub(crate) fn canadian_cost(&self, id: AccountId, account: &RuntimeAccount) -> f64 {
        let index = self.accounts.get(&id).map(|opened| opened.index as usize);
        account
            .lots_iter()
            .filter(|lot| lot.quantity > 0.)
            .map(|lot| match (index, self.lots.get(&lot.id)) {
                (Some(a), Some(seen)) if seen.account as usize == a && seen.slot.is_some() => {
                    self.held_cost(lot.id, seen).1 / 100. / self.level
                }
                _ => lot.quantity * lot.basis.ca_per_unit,
            })
            .sum()
    }

    /// Sell each lot of `realization` on the books, and give its lines the
    /// gains the books report. `drained`: whether the floating-point book
    /// has already taken the sold shares out of its lots.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn sell(
        &mut self,
        id: AccountId,
        account: Option<&RuntimeAccount>,
        owners: Option<&TaxAttribution>,
        realization: &mut Realization,
        drained: bool,
        cad_to_usd: f64,
        date: Date,
    ) {
        let realize = self.realize;
        let Some(runtime) = account.filter(|account| !account.overlay_managed) else {
            return;
        };
        let a = Self::account(
            &mut self.accounts,
            &mut self.people,
            &mut self.books,
            id,
            runtime.account_type,
            owners,
        );
        for line in &mut realization.sells {
            let q = line.quantity;
            if !(q.is_finite() && q > 0.) {
                continue;
            }
            let mut seen = match self.lots.get(&line.lot_id) {
                Some(seen) => *seen,
                None => {
                    // Bought since the books last synced: take it in as it
                    // stood before the sale.
                    self.stats.unseen_sales += 1;
                    let held = runtime
                        .equity
                        .lots
                        .iter()
                        .chain(&runtime.bond.lots)
                        .find(|lot| lot.id == line.lot_id);
                    let mut before = match held {
                        Some(lot) => lot.clone(),
                        None => RuntimeLot {
                            fund_history: None,
                            id: line.lot_id,
                            symbol: line.tax.symbol.clone(),
                            quantity: 0.,
                            price_weight: 1.,
                            basis: portfolio::LotBasis {
                                us_per_unit: line.unit_proceeds - line.tax.us_gain / q,
                                ca_per_unit: line.unit_proceeds / cad_to_usd - line.tax.ca_gain / q,
                            },
                            acquired_at: line.tax.acquired_at,
                            purchased_at: line.tax.purchased_at,
                            asset_class: domain::asset_class::AssetClass::Equity,
                        },
                    };
                    if drained || held.is_none() {
                        before.quantity += q;
                    }
                    Self::acquire(
                        &mut self.books,
                        &mut self.securities,
                        &mut self.register,
                        &mut self.stats,
                        a,
                        &before,
                        self.generation,
                        bought(&before, self.opening),
                        self.level,
                    )
                }
            };
            let full = q >= seen.quantity * (1. - SAME_QUANTITY);
            // Canada's proceeds per share, in its currency, at the rate the
            // sale was converted at.
            let level = self.level;
            let ca_unit_proceeds = line.tax.ca_gain / q * level + seen.per_unit[CANADA];
            seen.quantity = if full { 0. } else { seen.quantity - q };
            // The slots the lot stands for on the books: its own and those of
            // lots merged into it, each selling its part by its shares.
            let slots = self.slots_of(line.lot_id, &seen);
            let a = seen.account as usize;
            let held: u64 = slots
                .iter()
                .map(|&slot| self.books.shares(a, slot as usize))
                .sum();
            let units = if full { held } else { to_units(q).min(held) };
            self.lots.insert(line.lot_id, seen);
            if units == 0 {
                self.stats.slivers += 1;
                self.stats.sliver_value += q * line.unit_proceeds;
                Self::rewrite(&mut self.stats, &mut line.tax, [0, 0], realize, level);
                continue;
            }
            // Sold at the day's quote, in whole cents a share; Canada's
            // proceeds are the same, converted at the sale's rate.
            let unit_proceeds = line.unit_proceeds * level;
            let us_proceeds = priced(units, quote(unit_proceeds));
            let ca_proceeds = if unit_proceeds > 0. {
                to_cents(us_proceeds as f64 / 100. * ca_unit_proceeds / unit_proceeds)
            } else {
                0
            };
            let proceeds = [us_proceeds, ca_proceeds];
            // With a single live slot the full sale quantity belongs to
            // that slot, including on partial sales.
            let sold_units: Cow<'_, [u64]> = if slots.len() == 1 {
                Cow::Borrowed(std::slice::from_ref(&units))
            } else if full {
                Cow::Owned(
                    slots
                        .iter()
                        .map(|&slot| self.books.shares(a, slot as usize))
                        .collect(),
                )
            } else {
                Cow::Owned(self.spread(a, &slots, units))
            };
            // Each country's proceeds spread over the slots by the shares
            // each sells, rounded down and carried.
            let mut given = [0u64; COUNTRIES];
            let mut before = 0u128;
            let mut cost = [0u64; COUNTRIES];
            for (&slot, &sold_here) in slots.iter().zip(sold_units.iter()) {
                if sold_here == 0 {
                    continue;
                }
                before += u128::from(sold_here);
                let here =
                    proceeds.map(|total| (u128::from(total) * before / u128::from(units)) as u64);
                let part = [here[US] - given[US], here[CANADA] - given[CANADA]];
                given = here;
                let sold = self
                    .books
                    .sell(a, slot as usize, sold_here, part[US])
                    .expect("the books sell shares the lot holds");
                assert!(self.books.withdraw(a, part[US]), "the proceeds leave");
                for (country, cost) in cost.iter_mut().enumerate() {
                    *cost += sold.costs[country]
                        .iter()
                        .map(|part| part.shares)
                        .sum::<u64>();
                }
            }
            let mut gains = [0i64; COUNTRIES];
            for (country, entries) in self.record.iter_mut().enumerate() {
                // Each country's proceeds, in its currency, less the cost its
                // owners' records gave up.
                gains[country] = proceeds[country] as i64 - cost[country] as i64;
                match entries.last_mut() {
                    Some(last) if last.date == date && last.account == seen.account => {
                        last.gain += gains[country];
                    }
                    _ => entries.push(Realized {
                        date,
                        account: seen.account,
                        gain: gains[country],
                    }),
                }
            }
            self.stats.sales += 1;
            Self::rewrite(&mut self.stats, &mut line.tax, gains, realize, level);
        }
        if realize && !realization.sells.is_empty() {
            realization.income = income(realization);
        }
    }

    /// The shares of each lot of `lots`, all of one account, that a sale
    /// takes under `rule`, as the books choose them: in whole
    /// hundred-millionths of a share, from what each lot holds on the books
    /// (at most what the floating-point book still holds of it), security by
    /// security. A lot the books have not seen is taken in first, as it
    /// stands. A lot sold in full is named at its whole floating-point
    /// quantity, so the floating-point book keeps nothing of it; a lot of
    /// less than a hundred-millionth of a share is sold only when the rule
    /// sells everything. Lots it takes nothing from are left out.
    pub(crate) fn choose(
        &mut self,
        id: AccountId,
        kind: domain::AccountType,
        owners: Option<&TaxAttribution>,
        lots: &[RuntimeLot],
        rule: Rule,
    ) -> BTreeMap<LotId, f64> {
        let a = Self::account(
            &mut self.accounts,
            &mut self.people,
            &mut self.books,
            id,
            kind,
            owners,
        );
        // Each lot, in book order, with its shares and US cost on the books.
        let mut held: BTreeMap<u32, Vec<Held>> = BTreeMap::new();
        for (index, lot) in lots.iter().enumerate() {
            if lot.quantity.is_nan() || lot.quantity <= 0. {
                continue;
            }
            let seen = match self.lots.get(&lot.id) {
                Some(seen) => *seen,
                None => {
                    let seen = Self::acquire(
                        &mut self.books,
                        &mut self.securities,
                        &mut self.register,
                        &mut self.stats,
                        a,
                        lot,
                        self.generation,
                        bought(lot, self.opening),
                        self.level,
                    );
                    self.lots.insert(lot.id, seen);
                    seen
                }
            };
            let slots = if seen.account == a {
                self.slots_of(lot.id, &seen)
            } else {
                Cow::Borrowed(&[][..])
            };
            let shares: u64 = slots
                .iter()
                .map(|&slot| self.books.shares(a as usize, slot as usize))
                .sum();
            let cost: u64 = slots
                .iter()
                .map(|&slot| self.us_basis(a as usize, slot as usize))
                .sum();
            held.entry(seen.security).or_default().push(Held {
                index,
                units: shares.min(to_units(lot.quantity)),
                shares,
                cost,
            });
        }
        let everything = match rule {
            Rule::ProRata { sold } => sold >= 1.,
            Rule::HighestBasis { retained } => retained <= 0.,
        };
        let mut chosen = BTreeMap::new();
        for (_, mut group) in held {
            let total: u64 = group.iter().map(|lot| lot.units).sum();
            let units =
                |fraction: f64| ((total as f64) * fraction).round().clamp(0., total as f64) as u64;
            let sold = match rule {
                _ if everything => total,
                Rule::ProRata { sold } => units(sold),
                Rule::HighestBasis { retained } => total - units(retained),
            };
            let parts: Vec<u64> = match rule {
                Rule::ProRata { .. } => {
                    // Each lot its part by its shares, rounded down and
                    // carried, so the parts add up to the sale.
                    let mut before = 0u128;
                    let mut given = 0u64;
                    group
                        .iter()
                        .map(|lot| {
                            before += u128::from(lot.units);
                            let upto = if total == 0 {
                                0
                            } else {
                                (u128::from(sold) * before / u128::from(total)) as u64
                            };
                            let part = upto - given;
                            given = upto;
                            part
                        })
                        .collect()
                }
                Rule::HighestBasis { .. } => {
                    // The highest US cost a share first; then the oldest
                    // holding, the oldest purchase, the book's order.
                    // A lot holding nothing on the books comes last.
                    group.sort_by(|x, y| {
                        let (cx, cy) = (
                            u128::from(x.cost) * u128::from(y.shares),
                            u128::from(y.cost) * u128::from(x.shares),
                        );
                        (x.shares == 0)
                            .cmp(&(y.shares == 0))
                            .then_with(|| cy.cmp(&cx))
                            .then_with(|| lots[x.index].acquired_at.cmp(&lots[y.index].acquired_at))
                            .then_with(|| {
                                lots[x.index].purchased_at.cmp(&lots[y.index].purchased_at)
                            })
                            .then_with(|| x.index.cmp(&y.index))
                    });
                    let mut left = sold;
                    group
                        .iter()
                        .map(|lot| {
                            let part = lot.units.min(left);
                            left -= part;
                            part
                        })
                        .collect()
                }
            };
            for (lot, part) in group.iter().zip(parts) {
                let runtime = &lots[lot.index];
                let shares = if (part == lot.units && part > 0) || (everything && lot.units == 0) {
                    runtime.quantity
                } else {
                    part as f64 / SHARE_UNITS
                };
                if shares > 0. {
                    chosen.insert(runtime.id, shares);
                }
            }
        }
        self.stats.chosen += 1;
        chosen
    }

    /// The shares of each lot of `lots`, all of one account, that a gift in
    /// kind worth `fmv` gives, as the books choose them, in the order given:
    /// the lots whose US cost on the books is the least for a dollar of their
    /// value first, whose gift avoids the most gain (IRC §170(e), ITA
    /// s. 38(a.1)); then the oldest holding, the oldest purchase, the book's
    /// order. Each lot is valued at its whole-cent quote, `prices` giving
    /// each lot's price a share in the floating-point book's dollars; the
    /// gift takes whole lots while their value is no more than what is left
    /// of it, and of the next lot the whole hundred-millionths of a share its
    /// remainder buys. A lot given whole is named at its whole floating-point
    /// quantity. A lot the books have not seen is taken in first, as it
    /// stands.
    pub(crate) fn gift(
        &mut self,
        id: AccountId,
        kind: domain::AccountType,
        owners: Option<&TaxAttribution>,
        lots: &[RuntimeLot],
        prices: &[f64],
        fmv: f64,
    ) -> Vec<(usize, f64)> {
        let a = Self::account(
            &mut self.accounts,
            &mut self.people,
            &mut self.books,
            id,
            kind,
            owners,
        );
        // Each lot with what it holds on the books, its US cost and quote.
        let mut held: Vec<(usize, u64, u64, u64, u64)> = Vec::new();
        for (index, lot) in lots.iter().enumerate() {
            if lot.quantity.is_nan() || lot.quantity <= 0. {
                continue;
            }
            let seen = match self.lots.get(&lot.id) {
                Some(seen) => *seen,
                None => {
                    let seen = Self::acquire(
                        &mut self.books,
                        &mut self.securities,
                        &mut self.register,
                        &mut self.stats,
                        a,
                        lot,
                        self.generation,
                        bought(lot, self.opening),
                        self.level,
                    );
                    self.lots.insert(lot.id, seen);
                    seen
                }
            };
            let slots = if seen.account == a {
                self.slots_of(lot.id, &seen)
            } else {
                Cow::Borrowed(&[][..])
            };
            let shares: u64 = slots
                .iter()
                .map(|&slot| self.books.shares(a as usize, slot as usize))
                .sum();
            let cost: u64 = slots
                .iter()
                .map(|&slot| self.us_basis(a as usize, slot as usize))
                .sum();
            let units = shares.min(to_units(lot.quantity));
            held.push((
                index,
                units,
                shares,
                cost,
                quote(prices[index] * self.level),
            ));
        }
        // The least US cost a dollar of value first: cost over shares times
        // quote, compared across.
        held.sort_by(|x, y| {
            let worth = |shares: u64, quote: u64| u128::from(shares) * u128::from(quote);
            let (cx, cy) = (
                u128::from(x.3) * worth(y.2, y.4),
                u128::from(y.3) * worth(x.2, x.4),
            );
            (x.2 == 0 || x.4 == 0)
                .cmp(&(y.2 == 0 || y.4 == 0))
                .then_with(|| cx.cmp(&cy))
                .then_with(|| lots[x.0].acquired_at.cmp(&lots[y.0].acquired_at))
                .then_with(|| lots[x.0].purchased_at.cmp(&lots[y.0].purchased_at))
                .then_with(|| x.0.cmp(&y.0))
        });
        let mut left = to_cents(fmv * self.level);
        let mut given = Vec::new();
        for (index, units, _, _, quote) in held {
            if left == 0 {
                break;
            }
            if units == 0 || quote == 0 {
                continue;
            }
            let worth = priced(units, quote);
            if worth <= left {
                given.push((index, lots[index].quantity));
                left -= worth;
                continue;
            }
            let part =
                ((u128::from(left) * SHARE_UNITS as u128 / u128::from(quote)) as u64).min(units);
            if part > 0 {
                given.push((index, part as f64 / SHARE_UNITS));
            }
            break;
        }
        self.stats.chosen += 1;
        given
    }

    /// Give the shares of each gift in kind (`lot`, shares) out of an
    /// account on the books: they leave with their cost in every country and
    /// no proceeds, so no country records a gain (a gift of listed shares to
    /// a charity realizes none, IRC §170(e), ITA s. 38(a.1)). A lot the
    /// books have not seen holds nothing on them.
    pub(crate) fn give(&mut self, id: AccountId, gifts: &[(LotId, f64)]) {
        let Some(index) = self.accounts.get(&id).map(|opened| opened.index) else {
            return;
        };
        for &(lot, q) in gifts {
            if !(q.is_finite() && q > 0.) {
                continue;
            }
            let Some(mut seen) = self.lots.get(&lot).copied() else {
                continue;
            };
            if seen.account != index {
                continue;
            }
            let full = q >= seen.quantity * (1. - SAME_QUANTITY);
            if full {
                self.retire_all(lot, &seen);
            } else {
                self.sell_slots_at_basis(lot, &seen, to_units(q));
            }
            seen.quantity = if full { 0. } else { seen.quantity - q };
            self.lots.insert(lot, seen);
            self.stats.given += 1;
        }
    }

    /// Give a sale line the books' gains, in nominal cents, if the books
    /// realize, in the floating-point book's dollars at `level`; count how
    /// far they are from its own either way.
    fn rewrite(
        stats: &mut ProvedStats,
        tax: &mut crate::realization::SoldLotTax,
        gains: [i64; COUNTRIES],
        realize: bool,
        level: f64,
    ) {
        let now = gains.map(|cents| cents as f64 / 100. / level);
        let was = [tax.us_gain, tax.ca_gain];
        for country in 0..COUNTRIES {
            let shift = now[country] - was[country];
            stats.gain_shift[country] += shift;
            stats.gain_shift_abs[country] += shift.abs();
            stats.gain_shift_max[country] = stats.gain_shift_max[country].max(shift.abs());
        }
        if !realize {
            return;
        }
        tax.us_gain = now[US];
        tax.ca_gain = now[CANADA];
        tax.us_short_term_loss_as_long_term = if tax.us_gain < 0. {
            tax.us_short_term_loss_as_long_term.min(-tax.us_gain)
        } else {
            0.
        };
    }

    /// What the books hold at the path's end, and what they did.
    pub(crate) fn stats(&self) -> ProvedStats {
        let mut stats = self.stats;
        let accounts = self.books.accounts();
        stats.slots = (0..accounts).map(|a| self.books.slots(a) as u64).sum();
        for a in 0..accounts {
            assert_eq!(self.books.cash(a), 0, "the books keep no cash of their own");
        }
        stats.record = self.record.each_ref().map(|record| record.len() as u64);
        stats.live = self.lots.len() as u64;
        stats.register = self.register.len() as u64;
        stats
    }
}

/// A lot of a sale's choice: its place among the lots offered, the shares
/// the sale may take of it, and its shares and US cost on the books.
struct Held {
    index: usize,
    units: u64,
    shares: u64,
    cost: u64,
}

/// How a sale takes shares from a sleeve's lots, within each security.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Rule {
    /// The same part of every lot: `sold` of the security's shares.
    ProRata { sold: f64 },
    /// The lots of the highest US cost a share first, keeping `retained` of
    /// the security's shares.
    HighestBasis { retained: f64 },
}

/// What one country's rule does at a death to the dead owner's share of an
/// account it neither shelters nor carries over (`TaxTreatment.reached`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Ruling {
    /// A deemed sale, which realizes the value less the cost, rather than a
    /// step-up.
    pub(crate) deemed_sale: bool,
    /// Whether the country counts every owner of a block alike, as §2040(b)
    /// counts one-half of a spouses' joint interest, rather than by their
    /// shares (`US.counts`).
    pub(crate) alike: bool,
}

/// A deemed sale's gain at a death: the account it is realized in, whose
/// record it is in, and the gain, in Canada's currency in the
/// floating-point book's dollars.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct DeemedGain {
    pub(crate) account: AccountId,
    pub(crate) member: MemberId,
    pub(crate) gain: f64,
}

/// `member`'s shares of a block its owners hold as `holders` that a country,
/// counting the block as `count`, treats as `died`'s (`Passing.counted`):
/// the dead owner's part of the block in the count is first their own
/// shares, and if the count makes more of it theirs than they hold, the rest
/// comes from the other owners, in proportion to what each holds.
fn counted(holders: &Vec<Part>, count: &Vec<Part>, died: usize, member: usize) -> u64 {
    let total: u64 = holders.iter().map(|holder| holder.shares).sum();
    let own = books::amount_of(died, holders);
    let theirs = books::amount_of(died, &books::divide(count, total));
    if member == died {
        return theirs.min(own);
    }
    let others: Vec<Part> = holders
        .iter()
        .filter(|holder| holder.person != died)
        .copied()
        .collect();
    if total - own == 0 {
        return 0;
    }
    books::amount_of(member, &books::divide(&others, theirs.saturating_sub(own)))
}

/// Who chooses the lots a sale takes from one account: the path's proved
/// books, if it keeps them ([`ProvedBooks::choose`]); otherwise the
/// floating-point book, for comparison.
pub(crate) struct Chooser<'a> {
    books: Option<&'a Beside>,
    id: AccountId,
    kind: domain::AccountType,
    owners: Option<&'a TaxAttribution>,
    level: f64,
}

impl<'a> Chooser<'a> {
    /// No books: the floating-point book chooses.
    pub(crate) fn none() -> Chooser<'static> {
        Chooser {
            books: None,
            id: AccountId::from_path_local(0, 0),
            kind: domain::AccountType::Cash,
            owners: None,
            level: 1.,
        }
    }

    /// The books of a path, choosing for account `id` of type `kind`, its
    /// owners as bound; `level`: the price level its lots' costs are in. An
    /// account an overlay manages (a hedge's cash bucket) holds cash, not
    /// shares, and is not on the books.
    pub(crate) fn of(
        books: &'a Beside,
        id: AccountId,
        account: (domain::AccountType, bool),
        owners: Option<&'a TaxAttribution>,
        level: f64,
    ) -> Self {
        let (kind, overlay_managed) = account;
        Chooser {
            books: (books.is_open() && !overlay_managed).then_some(books),
            id,
            kind,
            owners,
            level,
        }
    }

    /// The shares of each lot of `sleeve` a gift in kind worth `fmv` gives,
    /// and the value given, if the books choose them
    /// ([`ProvedBooks::gift`]). A gift of nothing, or of the whole sleeve,
    /// is the floating-point book's, which chooses nothing.
    pub(crate) fn gifted(
        &self,
        sleeve: &super::Sleeve,
        fmv: f64,
    ) -> Option<(Vec<crate::realization::LotDecrement>, f64)> {
        let value = sleeve.value();
        if fmv <= 0. || value <= 0. || fmv >= value || sleeve.pricing_units() <= 0. {
            return None;
        }
        let price = sleeve.common_quote();
        let prices: Vec<f64> = sleeve
            .lots
            .iter()
            .map(|lot| price * lot.price_weight)
            .collect();
        let given = self.books?.with(|books| {
            books.level = self.level;
            books.gift(self.id, self.kind, self.owners, &sleeve.lots, &prices, fmv)
        })?;
        let held = sleeve.lots.iter().filter(|lot| lot.quantity > 0.).count();
        let mut whole = 0;
        let mut worth = 0.;
        let decrements = given
            .into_iter()
            .map(|(index, shares)| {
                let lot = &sleeve.lots[index];
                if shares >= lot.quantity {
                    whole += 1;
                }
                worth += shares * prices[index];
                crate::realization::LotDecrement {
                    lot_id: lot.id,
                    shares,
                }
            })
            .collect();
        // Every lot given whole is the whole sleeve's value.
        Some((decrements, if whole == held { value } else { worth }))
    }

    /// The shares of each lot of `sleeve` a sale takes under `rule`, if the
    /// books choose them.
    pub(crate) fn sold(&self, sleeve: &super::Sleeve, rule: Rule) -> Option<BTreeMap<LotId, f64>> {
        self.books?.with(|books| {
            books.level = self.level;
            books.choose(self.id, self.kind, self.owners, &sleeve.lots, rule)
        })
    }
}

/// A [`Key`] in an order, to add up changes under it.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
enum KeyOrder {
    Lot(usize, usize),
    Pool(usize),
}

impl KeyOrder {
    fn of(key: Key) -> KeyOrder {
        match key {
            Key::Lot(account, slot) => KeyOrder::Lot(account, slot),
            Key::Pool(security) => KeyOrder::Pool(security),
        }
    }

    fn key(self) -> Key {
        match self {
            KeyOrder::Lot(account, slot) => Key::Lot(account, slot),
            KeyOrder::Pool(security) => Key::Pool(security),
        }
    }
}

/// A realization's gain lines from its sale lines, as `realize_quantities`
/// adds them: the US's long-term and short-term gains, then Canada's, each
/// left out when nothing.
fn income(realization: &Realization) -> Vec<IncomeLine> {
    let mut long = 0.;
    let mut short = 0.;
    let mut ca = 0.;
    for sale in &realization.sells {
        let [l, s] = sale.tax.us_income();
        long += l.amount;
        short += s.amount;
        ca += sale.tax.ca_gain;
    }
    [
        (TaxFacet::RealizedLTCGUS, long),
        (TaxFacet::RealizedSTCGUS, short),
        (TaxFacet::RealizedGainCA, ca),
    ]
    .into_iter()
    .filter(|(_, amount)| *amount != 0.)
    .map(|(facet, amount)| IncomeLine { facet, amount })
    .collect()
}

/// The proved books of a path as a checkpoint keeps them: what the books
/// hold, account by account and slot by slot, with each record's entries,
/// and what is kept beside them. A path restored from it rebuilds the books
/// through their own operations ([`ProvedBooks::rebuild`]), so it goes on
/// exactly as one that was never saved.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct Snapshot {
    realize: bool,
    opening: bool,
    generation: u32,
    census: LotCensus,
    stats: ProvedStats,
    accounts: Vec<SavedAccount>,
    opened: Vec<(AccountId, u32, Option<TaxAttribution>)>,
    people: Vec<(MemberId, usize)>,
    lots: Vec<(LotId, Seen)>,
    merged: Vec<(LotId, Vec<u32>)>,
    splits: Vec<((u32, u32), u32)>,
    securities: Vec<(Symbol, u32)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    routed: Vec<((u32, Symbol), u32)>,
    register: Vec<Acquired>,
    record: [Vec<Realized>; COUNTRIES],
    /// Each entry of each record: its country, person and key, and the
    /// shares and cost it holds.
    entries: Vec<(usize, usize, KeyOrder, u64, u64)>,
}

/// An account as the books hold it: whether each country pools in it, its
/// owners now, and each slot's block, if it holds one.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct SavedAccount {
    pooled: Vec<bool>,
    owners: Vec<(usize, u64)>,
    slots: Vec<Option<SavedBlock>>,
}

/// A block: its security, the day it was acquired, and each owner's shares.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
struct SavedBlock {
    security: u32,
    acquired: u64,
    owners: Vec<(usize, u64)>,
}

fn parts(owners: &[(usize, u64)]) -> Vec<Part> {
    owners
        .iter()
        .map(|&(person, shares)| Part { person, shares })
        .collect()
}

fn sorted<K: Ord + Clone, V: Clone>(map: &HashMap<K, V>) -> Vec<(K, V)> {
    let mut items: Vec<(K, V)> = map.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    items.sort_by(|a, b| a.0.cmp(&b.0));
    items
}

impl ProvedBooks {
    /// The security and acquisition day of the block a slot was opened for:
    /// its acquisition's, or, for a split, the slot it was split off.
    fn block_of(
        &self,
        acquired: &HashMap<(u32, u32), (u32, u64)>,
        account: u32,
        slot: u32,
    ) -> (u32, u64) {
        let mut slot = slot;
        loop {
            if let Some(found) = acquired.get(&(account, slot)) {
                return *found;
            }
            match self.splits.get(&(account, slot)) {
                Some(&parent) => slot = parent,
                None => return (0, 0),
            }
        }
    }

    /// What the books hold, for a checkpoint.
    fn snapshot(&self, census: LotCensus) -> Snapshot {
        let acquired: HashMap<(u32, u32), (u32, u64)> = self
            .register
            .iter()
            .map(|r| ((r.account, r.slot), (r.security, day(r.acquired))))
            .collect();
        let mut people = self.people.clone();
        let mut by_index: Vec<Option<&Opened>> = vec![None; self.books.accounts()];
        for opened in self.accounts.values() {
            by_index[opened.index as usize] = Some(opened);
        }
        let mut keys = std::collections::BTreeSet::new();
        let mut accounts = Vec::with_capacity(self.books.accounts());
        for (a, opened) in by_index.iter().enumerate() {
            let owners = owner_parts(&mut people, opened.and_then(|o| o.owners.as_ref()))
                .iter()
                .map(|part| (part.person, part.shares))
                .collect();
            let slots = (0..self.books.slots(a))
                .map(|s| {
                    if self.books.shares(a, s) == 0 {
                        return None;
                    }
                    let (security, acquired) = self.block_of(&acquired, a as u32, s as u32);
                    let owners: Vec<(usize, u64)> = holders(&self.books, a, s, &self.people)
                        .map(|part| (part.person, part.shares))
                        .collect();
                    for country in 0..COUNTRIES {
                        let key = key(&self.books, country, a, s, security);
                        for &(person, _) in &owners {
                            keys.insert((country, person, KeyOrder::of(key)));
                        }
                    }
                    Some(SavedBlock {
                        security,
                        acquired,
                        owners,
                    })
                })
                .collect();
            accounts.push(SavedAccount {
                pooled: (0..COUNTRIES).map(|c| self.books.pooled(c, a)).collect(),
                owners,
                slots,
            });
        }
        let entries = keys
            .into_iter()
            .map(|(country, person, key)| {
                let (shares, cost) = self.books.entry(country, person, key.key());
                (country, person, key, shares, cost)
            })
            .collect();
        let mut opened: Vec<(AccountId, u32, Option<TaxAttribution>)> = self
            .accounts
            .iter()
            .map(|(id, o)| (*id, o.index, o.owners.clone()))
            .collect();
        opened.sort_by_key(|(_, index, _)| *index);
        Snapshot {
            realize: self.realize,
            opening: self.opening,
            generation: self.generation,
            census,
            stats: self.stats,
            accounts,
            opened,
            people: sorted(&self.people),
            lots: sorted(&self.lots),
            merged: sorted(&self.merged),
            splits: sorted(&self.splits),
            securities: sorted(&self.securities.shared),
            routed: sorted(&self.securities.routed),
            register: self.register.clone(),
            record: self.record.clone(),
            entries,
        }
    }

    /// The books a snapshot saved, rebuilt through their own operations:
    /// each account opened, each slot's block acquired by its owners (a slot
    /// that holds none acquired and sold again, so each later slot keeps its
    /// place), the account retitled to its owners, and each record entry
    /// given the cost it held (`rebase`).
    fn rebuild(saved: &Snapshot) -> Self {
        let mut books = Books::new(COUNTRIES);
        let nothing = vec![0; COUNTRIES];
        for (a, account) in saved.accounts.iter().enumerate() {
            let owners = parts(&account.owners);
            books.open_account(account.pooled.clone(), owners.clone());
            for (s, block) in account.slots.iter().enumerate() {
                match block {
                    Some(block) => {
                        books.retitle(a, parts(&block.owners));
                        let shares = block.owners.iter().map(|(_, shares)| shares).sum();
                        assert!(
                            books.acquire(
                                a,
                                block.security as usize,
                                block.acquired,
                                shares,
                                0,
                                &nothing
                            ),
                            "a saved block is acquired again"
                        );
                    }
                    None => {
                        books.retitle(a, owners.clone());
                        assert!(
                            books.acquire(a, 0, 0, 1, 0, &nothing),
                            "a spent slot is kept"
                        );
                        books
                            .sell(a, s, 1, 0)
                            .expect("a spent slot is emptied again");
                    }
                }
            }
            books.retitle(a, owners);
        }
        for &(country, person, key, shares, cost) in &saved.entries {
            let (held, was) = books.entry(country, person, key.key());
            assert_eq!(held, shares, "a saved entry holds its shares again");
            if was != cost {
                books
                    .rebase(country, person, key.key(), shares, cost)
                    .expect("a saved entry takes its cost again");
            }
        }
        Self {
            books,
            accounts: saved
                .opened
                .iter()
                .map(|(id, index, owners)| {
                    (
                        *id,
                        Opened {
                            index: *index,
                            owners: owners.clone(),
                        },
                    )
                })
                .collect(),
            people: saved.people.iter().copied().collect(),
            lots: saved.lots.iter().copied().collect(),
            merged: saved.merged.iter().cloned().collect(),
            splits: saved.splits.iter().copied().collect(),
            securities: Securities {
                shared: saved.securities.iter().cloned().collect(),
                routed: saved.routed.iter().cloned().collect(),
            },
            register: saved.register.clone(),
            record: saved.record.clone(),
            generation: saved.generation,
            opening: saved.opening,
            level: 1.,
            stats: saved.stats,
            stepped: Vec::new(),
            realize: saved.realize,
        }
    }
}

impl Beside {
    /// What a checkpoint keeps of these books, if the path keeps them.
    pub(crate) fn snapshot(&self) -> Option<Snapshot> {
        let census = self.census;
        self.with(|books| books.snapshot(census))
    }

    /// The books a checkpoint kept, rebuilt for the restored path; none if
    /// it kept none. `custody`: the properties a custody opening declared,
    /// as the checkpoint kept them.
    pub(crate) fn restore(
        saved: Option<&Snapshot>,
        custody: Option<Arc<BTreeMap<Symbol, String>>>,
    ) -> Self {
        match saved {
            Some(saved) => Self {
                books: Some(Arc::new(Mutex::new(ProvedBooks::rebuild(saved)))),
                census: saved.census,
                custody,
            },
            None => Self {
                custody,
                ..Self::default()
            },
        }
    }

    /// Fresh books for a path, holding `accounts`' lots as they open, each
    /// account with its `owners`. `realize`: whether each sale is taxed on
    /// the gain they report, or they only watch.
    pub(crate) fn open(
        &mut self,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        journal: &super::ReplacementJournal,
        realize: bool,
        level: f64,
    ) {
        let owners = journal.account_owners();
        let mut books = ProvedBooks::new(realize, self.custody.as_deref());
        books.level = level;
        // Reserve the routed indices before any lots enter, including for
        // sleeves whose first purchase is later in the path.
        for (id, account) in accounts.iter().filter(|(_, a)| !a.overlay_managed) {
            let index = ProvedBooks::account(
                &mut books.accounts,
                &mut books.people,
                &mut books.books,
                *id,
                account.account_type,
                owners.get(id),
            );
            for class in [
                domain::asset_class::AssetClass::Equity,
                domain::asset_class::AssetClass::Bond,
            ] {
                let symbol = super::synthetic_symbol(class, account.account_type);
                if journal.security(&symbol, *id).1.is_some() {
                    let security = books.securities.next();
                    books.securities.routed.insert((index, symbol), security);
                }
            }
        }
        books.sync(accounts, owners, &|_, _| None, Cause::Turn);
        books.opening = false;
        self.books = Some(Arc::new(Mutex::new(books)));
    }

    pub(crate) fn is_open(&self) -> bool {
        self.books.is_some()
    }

    /// Take off the books, if this path keeps them, the shares of `held` an
    /// account's scalar reconciliation cleared (a strategy's balance that
    /// spent the account to nothing before its shares were sold): they leave
    /// with their cost, realizing nothing, and are counted
    /// ([`ProvedStats::cleared`]).
    pub(crate) fn clear(&self, id: AccountId, held: &[(LotId, f64)], account: &RuntimeAccount) {
        if !self.is_open() || held.is_empty() {
            return;
        }
        let now: HashMap<LotId, f64> = account
            .lots_iter()
            .map(|lot| (lot.id, lot.quantity))
            .collect();
        let gone: Vec<(LotId, f64)> = held
            .iter()
            .filter_map(|&(lot, q)| {
                let left = now.get(&lot).copied().unwrap_or(0.);
                (left < q).then_some((lot, q - left))
            })
            .collect();
        if gone.is_empty() {
            return;
        }
        self.with(|books| {
            let given = books.stats.given;
            books.give(id, &gone);
            books.stats.cleared += books.stats.given - given;
            books.stats.given = given;
        });
    }

    pub(crate) fn with<T>(&self, f: impl FnOnce(&mut ProvedBooks) -> T) -> Option<T> {
        self.books
            .as_ref()
            .map(|books| f(&mut books.lock().expect("proved books are not poisoned")))
    }

    /// Take the purchases and the matches `journal` has recorded since this
    /// was last called onto the books, if this path keeps them: each match
    /// ([`ProvedBooks::matched`]), which takes in a lot it replaces as it was
    /// bought, then, if `purchases`, each purchase not yet taken in
    /// ([`ProvedBooks::buy`]). Call it after every purchase's settling, so
    /// each purchase and match reaches the books before any later trade
    /// does.
    pub(crate) fn take_matches(
        &self,
        journal: &mut super::wash_sale::ReplacementJournal,
        accounts: &BTreeMap<AccountId, RuntimeAccount>,
        level: f64,
        purchases: bool,
    ) {
        let matches = std::mem::take(&mut journal.book_matches);
        let bought = if purchases {
            std::mem::take(&mut journal.bought)
        } else {
            Vec::new()
        };
        if matches.is_empty() && bought.is_empty() {
            return;
        }
        let owners = journal.account_owners();
        self.with(|books| {
            books.level = level;
            for matched in &matches {
                books.matched(
                    matched,
                    accounts.get(&matched.account),
                    owners.get(&matched.account),
                );
            }
            for (account, lot) in &bought {
                books.buy(*account, accounts.get(account), owners.get(account), *lot);
            }
        });
    }

    pub(crate) fn note(&mut self, accounts: &BTreeMap<AccountId, RuntimeAccount>) {
        let mut total = 0;
        for account in accounts.values() {
            let lots = account.equity.lots.len() + account.bond.lots.len();
            self.census.peak_in_account = self.census.peak_in_account.max(lots);
            total += lots;
        }
        self.census.peak_total = self.census.peak_total.max(total);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::Sleeve;
    use crate::realization::realize_taxable_withdrawal;
    use domain::tax_attribution::TaxAttribution;
    use portfolio::LotBasis;

    fn date(y: i32, m: u32, d: u32) -> Date {
        Date::from_ymd(y, m, d).unwrap()
    }

    fn lot(quantity: f64, us: f64, ca: f64) -> RuntimeLot {
        RuntimeLot {
            fund_history: None,
            id: LotId::new(),
            symbol: Symbol::new("SYNTH_EQ"),
            quantity,
            price_weight: 1.,
            basis: LotBasis {
                us_per_unit: us,
                ca_per_unit: ca,
            },
            acquired_at: date(2020, 1, 1),
            purchased_at: None,
            asset_class: domain::asset_class::AssetClass::Equity,
        }
    }

    fn account(lots: Vec<RuntimeLot>, value: f64) -> RuntimeAccount {
        let mut account = super::super::PortfolioState::new(0., 1.)
            .accounts
            .into_values()
            .next()
            .unwrap();
        account.equity = Sleeve::new(value, lots);
        account
    }

    /// Three lots worth $3 a share, a third of each sold: each lot's gain is
    /// its proceeds to the cent less its basis rounded down, so the books'
    /// gain differs from the floating-point gain by less than a cent a lot,
    /// and every sale and acquisition is the books' own.
    #[test]
    fn a_sale_realizes_what_the_books_report() {
        let id = AccountId::new();
        let lots = vec![
            lot(10., 1.111, 1.5),
            lot(20., 2.0, 2.5),
            lot(30.5, 0.333, 0.4),
        ];
        let mut accounts = BTreeMap::new();
        accounts.insert(id, account(lots, 3. * 60.5));
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        let sleeve = &accounts[&id].equity;
        let was = realize_taxable_withdrawal(sleeve, 60.5, date(2026, 6, 1));
        let mut now = was.clone();
        beside
            .with(|books| {
                books.sell(
                    id,
                    Some(&accounts[&id]),
                    None,
                    &mut now,
                    false,
                    1.,
                    date(2026, 6, 1),
                )
            })
            .unwrap();
        for (before, after) in was.sells.iter().zip(&now.sells) {
            assert!((before.tax.us_gain - after.tax.us_gain).abs() < 0.01);
            let cents = after.tax.us_gain * 100.;
            assert!((cents - cents.round()).abs() < 1e-6);
        }
        let stats = beside.with(|books| books.stats()).unwrap();
        assert_eq!(
            (stats.sales, stats.acquired, stats.slots, stats.live),
            (3, 3, 3, 3)
        );
        let total: f64 = now.income.iter().map(|line| line.amount).sum();
        let lines: f64 = now
            .sells
            .iter()
            .map(|sale| sale.tax.us_gain + sale.tax.ca_gain)
            .sum();
        assert!((total - lines).abs() < 1e-9);
    }

    /// A lot that appears is taken in at its cost; a rise in basis is a
    /// deferral, and at a death a step-up or a deemed sale, into the pool
    /// where Canada pools.
    #[test]
    fn what_the_books_take_at_a_sync_is_counted() {
        let id = AccountId::new();
        let first = lot(10., 1., 1.);
        let mut accounts = BTreeMap::new();
        accounts.insert(id, account(vec![first.clone()], 10.));
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        let mut deferred = first.clone();
        deferred.basis.us_per_unit = 1.5;
        let second = lot(5., 2., 2.);
        accounts.get_mut(&id).unwrap().equity.lots = vec![deferred, second];
        beside
            .with(|books| books.sync(&mut accounts, &BTreeMap::new(), &|_, _| None, Cause::Turn))
            .unwrap();
        // A death's change of cost is the books' own: a sync after one takes
        // none from the floating-point book.
        let mut stepped = accounts[&id].equity.lots[1].clone();
        stepped.basis.ca_per_unit = 3.;
        accounts.get_mut(&id).unwrap().equity.lots[1] = stepped;
        beside
            .with(|books| books.sync(&mut accounts, &BTreeMap::new(), &|_, _| None, Cause::Death))
            .unwrap();
        let stats = beside.with(|books| books.stats()).unwrap();
        assert_eq!(stats.deferred, 1);
        assert_eq!(stats.deferred_cents, [5_00, 0]);
        assert_eq!(stats.rebased, 0);
        assert_eq!((stats.acquired, stats.live, stats.slots), (2, 2, 2));
        beside
            .with(|books| {
                assert_eq!(books.us_basis(0, 0), 15_00);
                assert_eq!(books.us_basis(0, 1), 10_00);
                // Canada pools the account's shares: 10 at C$1 and 5 at C$2,
                // C$20, each lot then at the pool's C$1.33 a share.
                assert_eq!(
                    books.books.entry(CANADA, NOBODY, Key::Pool(0)),
                    (15_00000000, 20_00)
                );
            })
            .unwrap();
        // The pool's cost a share is each lot's again.
        for lot in &accounts[&id].equity.lots {
            assert!((lot.basis.ca_per_unit - 20. / 15.).abs() < 1e-12);
        }
        // A fall outside a death is a rebase of the entry: the second lot's
        // US cost from $2 to $1 a share.
        accounts.get_mut(&id).unwrap().equity.lots[1]
            .basis
            .us_per_unit = 1.;
        beside
            .with(|books| books.sync(&mut accounts, &BTreeMap::new(), &|_, _| None, Cause::Turn))
            .unwrap();
        let stats = beside.with(|books| books.stats()).unwrap();
        assert_eq!(stats.rebased, 1);
        beside
            .with(|books| assert_eq!(books.us_basis(0, 1), 5_00))
            .unwrap();
    }

    /// A lot that shrinks, goes or grows outside the books is refused: there
    /// is no sale at its basis to fall back on.
    #[test]
    fn a_lot_changed_outside_the_books_is_refused() {
        for change in [0.5, 0., 2.] {
            let id = AccountId::new();
            let first = lot(10., 1., 1.);
            let mut accounts = BTreeMap::new();
            accounts.insert(id, account(vec![first.clone()], 10.));
            let mut beside = Beside::default();
            beside.open(&mut accounts, &Default::default(), true, 1.);
            let lots = &mut accounts.get_mut(&id).unwrap().equity.lots;
            if change == 0. {
                lots.clear();
            } else {
                lots[0].quantity *= change;
            }
            let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let mut books = ProvedBooks::new(true, None);
                books.sync(&mut accounts, &BTreeMap::new(), &|_, _| None, Cause::Turn);
                beside.with(|books| {
                    books.sync(&mut accounts, &BTreeMap::new(), &|_, _| None, Cause::Turn)
                })
            }));
            assert!(refused.is_err(), "{change}");
        }
    }

    /// The books choose a sale's lots: the same part of each lot of a
    /// security, in whole hundred-millionths of a share, rounded down and
    /// carried so the parts add up; or the highest US cost a share first.
    /// A lot sold in full is named at its whole floating-point quantity.
    #[test]
    fn the_books_choose_the_lots_a_sale_takes() {
        let id = AccountId::new();
        let lots = vec![lot(10., 1., 1.), lot(20., 3., 3.), lot(1e-9, 2., 2.)];
        let mut accounts = BTreeMap::new();
        accounts.insert(id, account(lots.clone(), 3. * 30.));
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        let sleeve = &accounts[&id].equity;
        let chooser = Chooser::of(&beside, id, (domain::AccountType::Taxable, false), None, 1.);
        let third = chooser
            .sold(sleeve, Rule::ProRata { sold: 1. / 3. })
            .unwrap();
        // 30 shares, a third: 10 shares, 3.33333333 and 6.66666667.
        assert_eq!(third[&lots[0].id], 3.333_333_33);
        assert_eq!(third[&lots[1].id], 6.666_666_67);
        assert!(!third.contains_key(&lots[2].id));
        let highest = chooser
            .sold(sleeve, Rule::HighestBasis { retained: 0.5 })
            .unwrap();
        // Keep 15 shares: the $3 lot goes first, then 0 of the $1 lot.
        assert_eq!(highest[&lots[1].id], 15.);
        assert!(!highest.contains_key(&lots[0].id));
        let more = chooser
            .sold(sleeve, Rule::HighestBasis { retained: 0.25 })
            .unwrap();
        assert_eq!(more[&lots[1].id], 20.);
        assert_eq!(more[&lots[0].id], 2.5);
        let all = chooser.sold(sleeve, Rule::ProRata { sold: 1. }).unwrap();
        for lot in &lots {
            assert_eq!(all[&lot.id], lot.quantity);
        }
        assert!(
            Chooser::none()
                .sold(sleeve, Rule::ProRata { sold: 0.5 })
                .is_none()
        );
    }

    fn taxable(lots: Vec<RuntimeLot>, kind: domain::AccountType) -> RuntimeAccount {
        let value = lots.iter().map(|lot| lot.quantity * 2.5).sum();
        let mut account = account(lots, value);
        account.account_type = kind;
        account
    }

    /// Canada pools an owner's shares of a security across the accounts it
    /// does not shelter (ITA s. 47(1)): 10 shares at C$1 in one account and
    /// 10 at C$3 in another cost C$2 each, so 5 sold gain their proceeds
    /// less C$10 whichever account sells them, and each lot's Canadian cost is the
    /// pool's. The US keeps the lot's own basis, and an RRSP's lot keeps its
    /// own Canadian cost.
    #[test]
    fn books_rebuilt_from_a_snapshot_go_on_as_the_saved_books_do() {
        let owner = MemberId::new();
        let ids = [AccountId::new(), AccountId::new()];
        let mut accounts = BTreeMap::new();
        let mut owners = BTreeMap::new();
        for (id, kind) in ids
            .iter()
            .zip([domain::AccountType::Taxable, domain::AccountType::Rrsp])
        {
            accounts.insert(
                *id,
                taxable(vec![lot(10., 2., 1.5), lot(7., 3., 2.5)], kind),
            );
            owners.insert(*id, TaxAttribution::SoleOwner(owner));
        }
        let mut beside = Beside::default();
        beside.open(
            &mut accounts,
            &super::super::ReplacementJournal::with_owners(owners.clone()),
            true,
            1.,
        );
        // A sale of the whole first account spends its slots, which the
        // rebuilt books must keep in their places.
        let sleeve = &accounts[&ids[0]].equity;
        let mut sale = realize_taxable_withdrawal(sleeve, 42.5, date(2026, 6, 1));
        beside
            .with(|books| {
                books.sell(
                    ids[0],
                    accounts.get(&ids[0]),
                    owners.get(&ids[0]),
                    &mut sale,
                    false,
                    0.75,
                    date(2026, 6, 1),
                )
            })
            .unwrap();
        let saved = beside.snapshot().unwrap();
        let text = serde_json::to_string(&saved).unwrap();
        let restored = Beside::restore(Some(&serde_json::from_str(&text).unwrap()), None);
        assert_eq!(restored.snapshot().unwrap(), saved);
        // The same later sale on each realizes the same gains, and leaves
        // the same books.
        let sleeve = &accounts[&ids[1]].equity;
        let later = realize_taxable_withdrawal(sleeve, 20., date(2026, 7, 1));
        let gains: Vec<_> = [&beside, &restored]
            .iter()
            .map(|books| {
                let mut sale = later.clone();
                books
                    .with(|b| {
                        b.sell(
                            ids[1],
                            accounts.get(&ids[1]),
                            owners.get(&ids[1]),
                            &mut sale,
                            false,
                            0.75,
                            date(2026, 7, 1),
                        )
                    })
                    .unwrap();
                sale.sells
                    .iter()
                    .map(|line| (line.tax.us_gain, line.tax.ca_gain))
                    .collect::<Vec<_>>()
            })
            .collect();
        assert_eq!(gains[0], gains[1]);
        assert_eq!(beside.snapshot(), restored.snapshot());
    }

    #[test]
    fn canada_pools_an_owners_shares_across_the_accounts_it_does_not_shelter() {
        let owner = MemberId::new();
        let ids = [AccountId::new(), AccountId::new(), AccountId::new()];
        let kinds = [
            domain::AccountType::Taxable,
            domain::AccountType::CaNonRegistered,
            domain::AccountType::Rrsp,
        ];
        let mut accounts = BTreeMap::new();
        let mut owners = BTreeMap::new();
        for ((id, kind), ca) in ids.iter().zip(kinds).zip([1., 3., 5.]) {
            accounts.insert(*id, taxable(vec![lot(10., 2., ca)], kind));
            owners.insert(*id, TaxAttribution::SoleOwner(owner));
        }
        let mut beside = Beside::default();
        beside.open(
            &mut accounts,
            &super::super::ReplacementJournal::with_owners(owners.clone()),
            true,
            1.,
        );
        let per_unit = |accounts: &BTreeMap<AccountId, RuntimeAccount>, i: usize| {
            accounts[&ids[i]].equity.lots[0].basis.ca_per_unit
        };
        assert_eq!([per_unit(&accounts, 0), per_unit(&accounts, 1)], [2., 2.]);
        assert_eq!(per_unit(&accounts, 2), 5.);
        let sleeve = &accounts[&ids[0]].equity;
        let mut sale = realize_taxable_withdrawal(sleeve, 12.5, date(2026, 6, 1));
        // Its proceeds in Canadian dollars, at the floating-point book's rate,
        // less the 5 shares' cost at the pool's C$2 a share.
        let ca_proceeds = 5. * (sale.sells[0].tax.ca_gain / 5. + 2.);
        let ca_gain = to_cents(ca_proceeds) as f64 / 100. - 10.;
        beside
            .with(|books| {
                books.sell(
                    ids[0],
                    Some(&accounts[&ids[0]]),
                    owners.get(&ids[0]),
                    &mut sale,
                    false,
                    1.,
                    date(2026, 6, 1),
                );
                let person = books.people[&owner];
                assert_eq!(
                    books.books.entry(CANADA, person, Key::Pool(0)),
                    (15_00000000, 30_00)
                );
            })
            .unwrap();
        assert_eq!(sale.sells[0].quantity, 5.);
        assert!((sale.sells[0].tax.ca_gain - ca_gain).abs() < 1e-9);
        assert_eq!(sale.sells[0].tax.us_gain, 2.5);
    }

    /// At a death whose spouse takes the dead spouse's account, the books
    /// pass the dead spouse's shares to the survivor at their cost: Canada's
    /// pools of the two join, and every lot of the survivor's costs the
    /// joined pool's average, C$2 a share. Nothing is realized.
    #[test]
    fn a_rollover_joins_the_dead_spouses_pool_to_the_survivors() {
        let (ada, ben) = (MemberId::new(), MemberId::new());
        let ids = [AccountId::new(), AccountId::new()];
        let mut accounts = BTreeMap::new();
        let mut owners = BTreeMap::new();
        for ((id, member), ca) in ids.iter().zip([ada, ben]).zip([1., 3.]) {
            accounts.insert(
                *id,
                taxable(vec![lot(10., 2., ca)], domain::AccountType::Taxable),
            );
            owners.insert(*id, TaxAttribution::SoleOwner(member));
        }
        let mut beside = Beside::default();
        beside.open(
            &mut accounts,
            &super::super::ReplacementJournal::with_owners(owners.clone()),
            true,
            1.,
        );
        owners.insert(ids[0], TaxAttribution::SoleOwner(ben));
        beside
            .with(|books| books.sync(&mut accounts, &owners, &|_, _| None, Cause::Death))
            .unwrap();
        for id in ids {
            assert_eq!(accounts[&id].equity.lots[0].basis.ca_per_unit, 2.);
        }
        beside
            .with(|books| {
                let (a, b) = (books.people[&ada], books.people[&ben]);
                assert_eq!(books.books.entry(CANADA, a, Key::Pool(0)), (0, 0));
                assert_eq!(
                    books.books.entry(CANADA, b, Key::Pool(0)),
                    (20_00000000, 40_00)
                );
                assert_eq!(
                    books.books.entry(US, b, Key::Lot(0, 0)),
                    (10_00000000, 20_00)
                );
                assert_eq!((books.stats.passed, books.stats.rebased), (1, 0));
            })
            .unwrap();
    }

    /// Whom a dead owner's share of each of `ids` passes to: `to`, alone.
    fn taken_by(ids: &[AccountId], to: MemberId) -> BTreeMap<AccountId, Taken> {
        ids.iter()
            .map(|id| {
                let taken = Taken {
                    by: vec![(to, Decimal::ONE)],
                    after: TaxAttribution::SoleOwner(to),
                };
                (*id, taken)
            })
            .collect()
    }

    #[test]
    fn routed_funds_are_separate_securities_and_keep_their_own_quotes_at_death() {
        let (ada, ben) = (MemberId::new(), MemberId::new());
        let ids = [AccountId::new(), AccountId::new(), AccountId::new()];
        let mut accounts = BTreeMap::new();
        let mut owners = BTreeMap::new();
        for (id, value) in ids.into_iter().zip([100., 100., 185.28]) {
            let mut bond = lot(1., 50., 50.);
            bond.symbol = Symbol::new("SYNTH_BONDS");
            bond.asset_class = domain::asset_class::AssetClass::Bond;
            let mut a = account(vec![], 0.);
            a.bond = Sleeve::new(value, vec![bond]);
            accounts.insert(id, a);
            owners.insert(id, TaxAttribution::SoleOwner(ada));
        }
        let mut journal = super::super::ReplacementJournal::with_owners(owners);
        journal.bind_own_markets([(ids[2], super::super::wash_sale::OwnMarket::Bonds)]);
        let mut beside = Beside::default();
        beside.open(&mut accounts, &journal, true, 1.);
        let snapshot = beside.snapshot().unwrap();
        let restored = Beside::restore(Some(&snapshot), None);
        let rules = ids
            .map(|id| {
                (
                    id,
                    [
                        None,
                        Some(Ruling {
                            deemed_sale: true,
                            alike: false,
                        }),
                    ],
                )
            })
            .into();
        let gains = restored
            .with(|books| {
                let securities = ids.map(|id| books.lots[&accounts[&id].bond.lots[0].id].security);
                assert_eq!(securities[0], securities[1]);
                assert_ne!(securities[0], securities[2]);
                books.die(
                    ada,
                    &rules,
                    &taken_by(&ids, ben),
                    &accounts,
                    1.,
                    date(2030, 6, 1),
                )
            })
            .unwrap();
        for (id, expected) in ids.into_iter().zip([50., 50., 135.28]) {
            assert_eq!(
                gains.iter().find(|line| line.account == id).unwrap().gain,
                expected
            );
        }
    }

    /// A death no spouse survives on the books (`Household.die`): the US
    /// steps each of the dead owner's lots up to its value (IRC §1014), and
    /// Canada deems each block of their pool sold as it passes (ITA s.
    /// 70(5)), its shares leaving the pool at its average cost, the gain
    /// realized in the block's account; the heir takes the shares at their
    /// value. 10 shares at US$1 and C$1.50 a share and 10 at US$2 and C$2, in
    /// two accounts, worth $2.50 a share at C$1 = US$0.50: each lot's US cost
    /// is $25, and each block's 10 shares of the pool's 20, C$17.50 of its
    /// C$35, are deemed sold for C$50, a gain of C$32.50.
    #[test]
    fn a_death_steps_up_and_deems_sold_on_the_books() {
        let (ada, ben) = (MemberId::new(), MemberId::new());
        let ids = [AccountId::new(), AccountId::new()];
        let mut accounts = BTreeMap::new();
        let mut owners = BTreeMap::new();
        for (id, (us, ca)) in ids.iter().zip([(1., 1.5), (2., 2.)]) {
            accounts.insert(
                *id,
                taxable(vec![lot(10., us, ca)], domain::AccountType::Taxable),
            );
            owners.insert(*id, TaxAttribution::SoleOwner(ada));
        }
        let mut beside = Beside::default();
        beside.open(
            &mut accounts,
            &super::super::ReplacementJournal::with_owners(owners.clone()),
            true,
            1.,
        );
        let rule = |deemed_sale| {
            Some(Ruling {
                deemed_sale,
                alike: false,
            })
        };
        let rulings: BTreeMap<_, _> = ids
            .iter()
            .map(|id| (*id, [rule(false), rule(true)]))
            .collect();
        let takers = taken_by(&ids, ben);
        let gains = beside
            .with(|books| books.die(ada, &rulings, &takers, &accounts, 0.5, date(2030, 6, 1)))
            .unwrap();
        assert_eq!(
            gains,
            ids.iter()
                .map(|id| DeemedGain {
                    account: *id,
                    member: ada,
                    gain: 32.5
                })
                .collect::<Vec<_>>()
        );
        for id in ids {
            owners.insert(id, TaxAttribution::SoleOwner(ben));
        }
        beside
            .with(|books| books.sync(&mut accounts, &owners, &|_, _| None, Cause::Death))
            .unwrap();
        beside
            .with(|books| {
                let (a, b) = (books.people[&ada], books.people[&ben]);
                assert_eq!(books.books.entry(CANADA, a, Key::Pool(0)), (0, 0));
                assert_eq!(
                    books.books.entry(CANADA, b, Key::Pool(0)),
                    (20_00000000, 10_000)
                );
                for account in 0..2 {
                    assert_eq!(
                        books.books.entry(US, b, Key::Lot(account, 0)),
                        (10_00000000, 25_00)
                    );
                }
                assert_eq!(books.stats.died, 4);
                assert_eq!(books.stats.died_cents, [0, 65_00]);
                assert_eq!((books.stats.passed, books.stats.rebased), (2, 0));
                assert_eq!(
                    books.record[CANADA]
                        .iter()
                        .map(|r| (r.account, r.gain))
                        .collect::<Vec<_>>(),
                    vec![(0, 32_50), (1, 32_50)]
                );
            })
            .unwrap();
        // The floating-point book takes the books' costs.
        for id in ids {
            let lot = &accounts[&id].equity.lots[0];
            assert_eq!((lot.basis.us_per_unit, lot.basis.ca_per_unit), (2.5, 5.));
        }
    }

    /// The US counts a spouses' joint account one-half the dead spouse's
    /// whatever each furnished (§2040(b)): of 8 shares at $1 held one-quarter
    /// by Ada and three-quarters by Ben, worth $2.50 a share, 2 of Ben's are
    /// stepped up to $5 where he holds them (`Passing.counted`), and Ada's 2
    /// pass to him at their $5 value; Ben's other 4 keep their $4. Canada
    /// carries the share over: her 2 pass at their C$2 cost.
    #[test]
    fn the_us_steps_up_half_of_a_spouses_joint_account_alike() {
        use domain::contribution_share::{ContributionShare, ContributionShares};
        let (ada, ben) = (MemberId::new(), MemberId::new());
        let id = AccountId::new();
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id,
            taxable(vec![lot(8., 1., 1.)], domain::AccountType::Taxable),
        );
        let share = |n| ContributionShare::new(Decimal::new(n, 2)).unwrap();
        let joint = TaxAttribution::joint(
            ContributionShares::new(BTreeMap::from([(ada, share(25)), (ben, share(75))])).unwrap(),
        )
        .unwrap();
        let mut owners = BTreeMap::from([(id, joint)]);
        let mut beside = Beside::default();
        beside.open(
            &mut accounts,
            &super::super::ReplacementJournal::with_owners(owners.clone()),
            true,
            1.,
        );
        let rulings = BTreeMap::from([(
            id,
            [
                Some(Ruling {
                    deemed_sale: false,
                    alike: true,
                }),
                None,
            ],
        )]);
        let gains = beside
            .with(|books| {
                books.die(
                    ada,
                    &rulings,
                    &taken_by(&[id], ben),
                    &accounts,
                    0.5,
                    date(2030, 6, 1),
                )
            })
            .unwrap();
        assert!(gains.is_empty());
        beside
            .with(|books| {
                let (a, b) = (books.people[&ada], books.people[&ben]);
                assert_eq!(books.books.entry(US, a, Key::Lot(0, 0)), (0, 0));
                assert_eq!(
                    books.books.entry(US, b, Key::Lot(0, 0)),
                    (8_00000000, 14_00)
                );
                assert_eq!(
                    books.books.entry(CANADA, b, Key::Pool(0)),
                    (8_00000000, 8_00)
                );
            })
            .unwrap();
        owners.insert(id, TaxAttribution::SoleOwner(ben));
        beside
            .with(|books| books.sync(&mut accounts, &owners, &|_, _| None, Cause::Death))
            .unwrap();
        let lot = &accounts[&id].equity.lots[0];
        assert_eq!(lot.basis.us_per_unit, 1.75);
    }

    /// The February death boundary of Simulator/Step/Examples.lean, after
    /// January's matches and February's spending. This seeds that checkpoint;
    /// it does not claim that MCRunner follows the example's monthly order.
    /// The integration checkpoint is in tests/spec_step.rs; unlike its
    /// HoldingsProjection representation, this is the runtime's actual death
    /// operation, with owner-level US lots and Canadian pools.
    #[test]
    fn production_books_book_adas_death_from_the_step_checkpoint() {
        use domain::contribution_share::{ContributionShare, ContributionShares};
        use tax::treatment::{CANADA as ca, Facts, Passing, US as us};
        let (ada, ben) = (MemberId::new(), MemberId::new());
        let (brokerage, tfsa) = (AccountId::new(), AccountId::new());
        let joint = TaxAttribution::joint(
            ContributionShares::new(BTreeMap::from([
                (ada, ContributionShare::new(Decimal::new(25, 2)).unwrap()),
                (ben, ContributionShare::new(Decimal::new(75, 2)).unwrap()),
            ]))
            .unwrap(),
        )
        .unwrap();
        let facts = Facts {
            us_citizen: true,
            resident_in_canada: true,
            elects_out_of_rollover: false,
        };
        assert_eq!(us.at_death(facts, Some(facts)), Passing::StepUp);
        assert_eq!(ca.at_death(facts, Some(facts)), Passing::CarryOver);
        // Ten brokerage shares still carry their $1,000 cost. The January
        // TFSA purchase carries $850 plus the $200 US wash-loss deferral;
        // Canada shelters that account, so its cost remains $850.
        let mut state = super::super::PortfolioState::new(0., 1.);
        state.accounts = BTreeMap::from([
            (brokerage, account(vec![lot(10., 100., 100.)], 1200.)),
            (tfsa, account(vec![lot(10., 105., 85.)], 1200.)),
        ]);
        state.accounts.get_mut(&brokerage).unwrap().account_type = domain::AccountType::Taxable;
        state.accounts.get_mut(&tfsa).unwrap().account_type = domain::AccountType::Tfsa;
        state.bind_replacement_owners([
            (brokerage, joint.clone()),
            (tfsa, TaxAttribution::SoleOwner(ben)),
        ]);
        state.open_proved_books(true);
        let ruling = Ruling {
            deemed_sale: false,
            alike: us.counts(&joint, ada, Some((ben, facts))) != joint.weights(),
        };
        assert!(ruling.alike); // §2040(b) counts half, not Ada's quarter.
        let rulings = BTreeMap::from([(brokerage, [Some(ruling), None])]);
        let takers = taken_by(&[brokerage], ben);
        let at = date(2027, 2, 10);
        assert!(
            state
                .die_on_proved_books(ada, &rulings, &takers, at)
                .unwrap()
                .is_empty()
        );
        state.bind_replacement_owners([
            (brokerage, TaxAttribution::SoleOwner(ben)),
            (tfsa, TaxAttribution::SoleOwner(ben)),
        ]);
        state.sync_proved_books(Cause::Death);
        state
            .proved
            .with(|books| {
                let (a, b) = (books.people[&ada], books.people[&ben]);
                let broker = books.accounts[&brokerage].index as usize;
                let sheltered = books.accounts[&tfsa].index as usize;
                let security = books.lots[&state.accounts[&brokerage].equity.lots[0].id].security;
                assert_eq!(books.books.entry(US, a, Key::Lot(broker, 0)), (0, 0));
                assert_eq!(
                    books.books.entry(US, b, Key::Lot(broker, 0)),
                    (10_00000000, 1_100 * 100)
                );
                assert_eq!(
                    books.books.entry(CANADA, a, Key::Pool(security as usize)),
                    (0, 0)
                );
                assert_eq!(
                    books.books.entry(CANADA, b, Key::Pool(security as usize)),
                    (10_00000000, 1_000 * 100)
                );
                assert_eq!(
                    books.books.entry(US, b, Key::Lot(sheltered, 0)),
                    (10_00000000, 1_050 * 100)
                );
                assert_eq!(
                    books.books.entry(CANADA, b, Key::Lot(sheltered, 0)),
                    (10_00000000, 850 * 100)
                );
                // Together with the $1,950 cash independently checked by
                // spec_step's production checkpoint, these recorded costs
                // give the worked $4,100 US / $3,800 Canadian totals.
                assert_eq!(books.stats.rebased, 0); // No floating-point fallback.
                assert_eq!(books.stats.passed, 1);
                assert!(books.record[US].is_empty() && books.record[CANADA].is_empty());
            })
            .unwrap();
        assert_eq!(
            state.accounts[&brokerage].equity.lots[0].basis.us_per_unit,
            110.
        );
        assert_eq!(
            state.accounts[&brokerage].equity.lots[0].basis.ca_per_unit,
            100.
        );
        assert_eq!(state.accounts[&tfsa].equity.lots[0].basis.us_per_unit, 105.);
    }

    /// A purchase is taken onto the books as it is settled, paid at the day's
    /// quote, not at the next sync: 4 shares bought at $2.50 cost $10.00 in
    /// the US, and Canada's pool takes them at C$20.00, the US cost at the
    /// rate bought; the sync after takes nothing in.
    #[test]
    fn a_purchase_reaches_the_books_as_it_is_made() {
        let id = AccountId::new();
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id,
            taxable(vec![lot(10., 1., 1.)], domain::AccountType::Taxable),
        );
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        let mut bought = lot(4., 2.5, 5.);
        bought.acquired_at = date(2030, 6, 1);
        bought.purchased_at = Some(date(2030, 6, 1));
        accounts
            .get_mut(&id)
            .unwrap()
            .equity
            .lots
            .push(bought.clone());
        let mut journal = super::super::wash_sale::ReplacementJournal::default();
        journal.bought.push((id, bought.id));
        beside.take_matches(&mut journal, &accounts, 1., true);
        assert!(journal.bought.is_empty());
        beside
            .with(|books| {
                assert_eq!(books.stats.bought, 1);
                assert_eq!(books.us_basis(0, 1), 10_00);
                assert_eq!(
                    books.books.entry(CANADA, NOBODY, Key::Pool(0)),
                    (14_00000000, 30_00)
                );
            })
            .unwrap();
        beside
            .with(|books| books.sync(&mut accounts, &BTreeMap::new(), &|_, _| None, Cause::Turn))
            .unwrap();
        let stats = beside.with(|books| books.stats()).unwrap();
        assert_eq!((stats.acquired, stats.bought), (2, 1));
    }

    /// A gift in kind takes the lots of the least US cost a dollar of value
    /// first, as the books hold them, in whole hundred-millionths of a share:
    /// of 10 shares at $3 and 10 at $1, worth $2.50 each, $15 gives 6 of the
    /// $1 lot; $30 gives all 10 of it and 2 of the $3 lot.
    #[test]
    fn a_gift_in_kind_takes_the_lots_of_least_cost_first_on_the_books() {
        let id = AccountId::new();
        let (dear, cheap) = (lot(10., 3., 3.), lot(10., 1., 1.));
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id,
            taxable(
                vec![dear.clone(), cheap.clone()],
                domain::AccountType::Taxable,
            ),
        );
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        let account = &accounts[&id];
        let chooser = Chooser::of(
            &beside,
            id,
            (account.account_type, account.overlay_managed),
            None,
            1.,
        );
        let gift = |fmv: f64| {
            let (decrements, given) = chooser.gifted(&account.equity, fmv).unwrap();
            let taken: Vec<(LotId, f64)> = decrements
                .iter()
                .map(|decrement| (decrement.lot_id, decrement.shares))
                .collect();
            (taken, given)
        };
        assert_eq!(gift(15.), (vec![(cheap.id, 6.)], 15.));
        assert_eq!(gift(30.), (vec![(cheap.id, 10.), (dear.id, 2.)], 30.));
        // The whole sleeve, or nothing, is the floating-point book's.
        assert!(chooser.gifted(&account.equity, 50.).is_none());
        assert!(chooser.gifted(&account.equity, 0.).is_none());
    }

    /// A part a matched loss splits off a lot is split off it on the books,
    /// and the loss the floating-point book added to its cost deferred into
    /// it: 4 of 10 shares at $1 split off with $0.50 a share more is a slot of
    /// 4 shares at $6, the lot keeping 6 at $6. Nothing is sold.
    #[test]
    fn a_match_splits_and_defers_on_the_books_as_it_is_made() {
        let id = AccountId::new();
        let whole = lot(10., 1., 1.);
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id,
            taxable(vec![whole.clone()], domain::AccountType::Taxable),
        );
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        // Four of the ten shares replaced a loss of $2.00 in the US and $1.50
        // in Canada; the float book cuts them off as a lot of their own.
        let mut kept = whole.clone();
        kept.quantity = 6.;
        let mut part = lot(4., 1.5, 1.375);
        part.id = LotId::new();
        let matched = BookMatch {
            account: id,
            before: whole.clone(),
            parts: vec![
                super::super::wash_sale::BookPart {
                    id: whole.id,
                    quantity: 6.,
                    per_unit: [1., 1.],
                    cents: [0, 0],
                },
                super::super::wash_sale::BookPart {
                    id: part.id,
                    quantity: 4.,
                    per_unit: [1.5, 1.375],
                    cents: [2_00, 1_50],
                },
            ],
        };
        accounts.get_mut(&id).unwrap().equity.lots = vec![kept, part.clone()];
        beside
            .with(|books| books.matched(&matched, accounts.get(&id), None))
            .unwrap();
        beside
            .with(|books| {
                assert_eq!(books.stats.matched, 1);
                assert_eq!(books.stats.matched_cents, [2_00, 1_50]);
                assert_eq!(books.books.shares(0, 0), 6_00000000);
                assert_eq!(books.books.shares(0, 1), 4_00000000);
                assert_eq!(books.us_basis(0, 0), 6_00);
                assert_eq!(books.us_basis(0, 1), 6_00);
                // Canada pools a taxable account's shares: the loss joins
                // the pool, $11.50 for the ten shares.
                assert_eq!(books.books.entry(CANADA, NOBODY, Key::Pool(0)).1, 11_50);
            })
            .unwrap();
        // A sale of the part before the books sync takes its deferral: two
        // shares at a quote of $2.004 sell at $2.00 a share, $4.00, less
        // half of the part's $6.00.
        let mut sale = crate::realization::Realization::default();
        sale.sells.push(crate::realization::SellLine {
            lot_id: part.id,
            quantity: 2.,
            exact_quantity: None,
            acb_transaction: None,
            unit_proceeds: 2.004,
            tax: crate::realization::SoldLotTax {
                symbol: part.symbol.clone(),
                acquired_at: part.acquired_at,
                purchased_at: part.purchased_at,
                us_short_term_loss_as_long_term: 0.,
                us_facet: TaxFacet::RealizedLTCGUS,
                us_gain: 2. * (2.004 - 1.5),
                ca_gain: 2. * (2.004 - 1.375),
            },
        });
        beside
            .with(|books| {
                books.sell(
                    id,
                    accounts.get(&id),
                    None,
                    &mut sale,
                    false,
                    1.,
                    date(2026, 6, 1),
                );
                assert_eq!(books.stats.split, 0);
            })
            .unwrap();
        assert_eq!(sale.sells[0].tax.us_gain, 1.);
        assert_eq!(sale.sells[0].tax.ca_gain, 1.7);
    }

    /// A match on a lot that stands for lots merged into it is taken on the
    /// books as it is made: the part is split off each merged slot by its
    /// shares, and its loss deferred into them by their shares. Two lots of
    /// 10 shares merged; 5 of the 20 replace a $4 loss: 2.5 shares split off
    /// each slot, $2 deferred into each.
    #[test]
    fn a_match_on_a_merged_lot_splits_each_slot_on_the_books() {
        let id = AccountId::new();
        let (first, second) = (lot(10., 1., 1.), lot(10., 3., 3.));
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id,
            taxable(
                vec![first.clone(), second.clone()],
                domain::AccountType::Taxable,
            ),
        );
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        let mut merged = first.clone();
        merged.quantity = 20.;
        merged.basis = LotBasis {
            us_per_unit: 2.,
            ca_per_unit: 2.,
        };
        accounts.get_mut(&id).unwrap().equity.lots = vec![merged.clone()];
        let merges = [super::super::LotMerge {
            sources: vec![first.id, second.id],
            destination: first.id,
        }];
        let part = LotId::new();
        beside
            .with(|books| {
                books.merge(id, &accounts[&id], &merges);
                books.matched(
                    &BookMatch {
                        account: id,
                        before: merged.clone(),
                        parts: vec![
                            super::super::wash_sale::BookPart {
                                id: first.id,
                                quantity: 15.,
                                per_unit: [2., 2.],
                                cents: [0, 0],
                            },
                            super::super::wash_sale::BookPart {
                                id: part,
                                quantity: 5.,
                                per_unit: [2.8, 2.],
                                cents: [4_00, 0],
                            },
                        ],
                    },
                    Some(&accounts[&id]),
                    None,
                );
                assert_eq!(books.stats.matched, 1);
                assert_eq!(books.books.shares(0, 0), 7_50000000);
                assert_eq!(books.books.shares(0, 1), 7_50000000);
                assert_eq!(books.books.shares(0, 2), 2_50000000);
                assert_eq!(books.books.shares(0, 3), 2_50000000);
                // Each split part took its slot's cost a share, and $2 more.
                assert_eq!(books.us_basis(0, 2), 2_50 + 2_00);
                assert_eq!(books.us_basis(0, 3), 7_50 + 2_00);
                let seen = books.lots[&part];
                assert_eq!(books.slots_of(part, &seen), vec![2, 3]);
            })
            .unwrap();
    }

    #[test]
    fn a_merge_keeps_each_lot_in_its_own_slot_at_its_own_cost() {
        let id = AccountId::new();
        let (first, second) = (lot(10., 1., 1.), lot(10., 3., 3.));
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id,
            taxable(
                vec![first.clone(), second.clone()],
                domain::AccountType::Rrsp,
            ),
        );
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        // The floating-point book merges them into one lot at their average.
        let mut merged = first.clone();
        merged.quantity = 20.;
        merged.basis = LotBasis {
            us_per_unit: 2.,
            ca_per_unit: 2.,
        };
        accounts.get_mut(&id).unwrap().equity.lots = vec![merged.clone()];
        let merges = [super::super::LotMerge {
            sources: vec![first.id, second.id],
            destination: first.id,
        }];
        beside
            .with(|books| {
                books.merge(id, &accounts[&id], &merges);
                books.sync(&mut accounts, &BTreeMap::new(), &|_, _| None, Cause::Turn);
                assert_eq!(books.stats.rebased, 0);
                assert_eq!((books.us_basis(0, 0), books.us_basis(0, 1)), (10_00, 30_00));
            })
            .unwrap();
        // Half the merged lot sells half of each slot: $40 for a cost of $20.
        let mut sale = crate::realization::Realization::default();
        sale.sells.push(crate::realization::SellLine {
            lot_id: merged.id,
            quantity: 10.,
            exact_quantity: None,
            acb_transaction: None,
            unit_proceeds: 4.,
            tax: crate::realization::SoldLotTax {
                symbol: merged.symbol.clone(),
                acquired_at: merged.acquired_at,
                purchased_at: merged.purchased_at,
                us_short_term_loss_as_long_term: 0.,
                us_facet: TaxFacet::RealizedLTCGUS,
                us_gain: 20.,
                ca_gain: 20.,
            },
        });
        beside
            .with(|books| {
                books.sell(
                    id,
                    accounts.get(&id),
                    None,
                    &mut sale,
                    false,
                    1.,
                    date(2026, 6, 1),
                );
                assert_eq!((books.us_basis(0, 0), books.us_basis(0, 1)), (5_00, 15_00));
            })
            .unwrap();
        assert_eq!(sale.sells[0].tax.us_gain, 20.);
    }

    #[test]
    fn a_split_part_takes_its_deferral_on_the_books() {
        let id = AccountId::new();
        let whole = lot(10., 1., 1.);
        let mut accounts = BTreeMap::new();
        accounts.insert(id, taxable(vec![whole.clone()], domain::AccountType::Rrsp));
        let mut beside = Beside::default();
        beside.open(&mut accounts, &Default::default(), true, 1.);
        let mut kept = whole.clone();
        kept.quantity = 6.;
        let mut part = lot(4., 1.5, 1.);
        part.id = LotId::new();
        let (parent, child) = (whole.id, part.id);
        accounts.get_mut(&id).unwrap().equity.lots = vec![kept, part];
        beside
            .with(|books| {
                books.sync(
                    &mut accounts,
                    &BTreeMap::new(),
                    &|_, lot| (lot == child).then_some(parent),
                    Cause::Turn,
                )
            })
            .unwrap();
        beside
            .with(|books| {
                assert_eq!(books.stats.split, 1);
                assert_eq!(books.stats.deferred_cents, [2_00, 0]);
                assert_eq!(books.books.shares(0, 0), 6_00000000);
                assert_eq!(books.us_basis(0, 0), 6_00);
                assert_eq!(books.us_basis(0, 1), 6_00);
                assert_eq!(books.books.entry(CANADA, NOBODY, Key::Lot(0, 1)).1, 4_00);
            })
            .unwrap();
    }
}
