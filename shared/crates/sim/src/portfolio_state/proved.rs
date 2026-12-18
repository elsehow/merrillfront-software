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
use books::{Books, Key, Part};
use domain::id::{AccountId, LotId, MemberId};
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Date;
pub(crate) use portfolio::units::book_day as day;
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

/// Why the books sync: after a turn, a rise in a lot's cost is a deferral.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Cause {
    Turn,
}

/// An account as the books opened it: its index, and its owners as they
/// were bound when it was opened or last retitled.
#[derive(Debug, Clone)]
struct Opened {
    index: u32,
    owners: Option<TaxAttribution>,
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::Sleeve;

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

    fn taxable(lots: Vec<RuntimeLot>, kind: domain::AccountType) -> RuntimeAccount {
        let value = lots.iter().map(|lot| lot.quantity * 2.5).sum();
        let mut account = account(lots, value);
        account.account_type = kind;
        account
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
