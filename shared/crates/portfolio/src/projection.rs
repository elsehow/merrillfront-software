//! Projections from event log to portfolio state.
//!
//! - `AccountProjection` → `BTreeMap<AccountId, Account>` (account
//!   structural state only — opened, closed, owners, tax attribution).
//! - `HoldingsProjection` → `Books`, read as `Holdings` (per-account cash +
//!   lots). Its accounting is done by the books proved in `shared/spec` to
//!   meet the Lean specification: the holdings once, and each country's
//!   record of each owner, the US's by lot and Canada's by pool.
//!
//! Cross-family decoding per `crates/plan/src/projection.rs` doc: each
//! projection's `apply` ignores envelopes whose variant doesn't match its
//! family.

use crate::codec;
use crate::error::ProjectionError;
use crate::events::{AccountEvent, TaxCountry, TradeEvent};
use crate::state::{Account, AccountHoldings, Holdings, Lot};
use crate::units;
use books::{Key, Part};
use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, USD};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::{Quantity, Share};
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Date;
use events::{EventEnvelope, EventLog, Projection};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use std::collections::{BTreeMap, BTreeSet};

/// Fail loud on an event the books cannot mean.
fn require(holds: bool, otherwise: impl FnOnce() -> String) -> Result<(), ProjectionError> {
    if holds {
        Ok(())
    } else {
        Err(ProjectionError::MissingPrerequisite(otherwise()))
    }
}

/// Folds the event log into per-account structural state.
pub struct AccountProjection;

impl Projection for AccountProjection {
    type State = BTreeMap<AccountId, Account>;
    type Error = ProjectionError;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        if !env.variant.starts_with("AccountEvent::") {
            return Ok(());
        }
        let event = codec::account::decode(env).map_err(ProjectionError::Codec)?;
        match event {
            AccountEvent::Opened {
                id,
                legal_owners,
                tax_attribution,
                account_type,
                brokerage,
                opened_at,
                currency,
            } => {
                if state.contains_key(&id) {
                    return Err(ProjectionError::MissingPrerequisite(format!(
                        "Opened applied twice for account {id:?}"
                    )));
                }
                state.insert(
                    id,
                    Account {
                        id,
                        legal_owners,
                        tax_attribution,
                        account_type,
                        brokerage,
                        opened_at,
                        closed_at: None,
                        currency,
                    },
                );
            }
            // `closed_at` is carried explicitly on the payload (mirrors
            // `PersonEvent::Birthed.dob` — domain-meaningful date kept on
            // the payload rather than recovered from `env.occurred_at`).
            AccountEvent::Closed { id, closed_at } => {
                let acct = state.get_mut(&id).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Closed before Opened for account {id:?}"
                    ))
                })?;
                acct.closed_at = Some(closed_at);
            }
            // Legal ownership transfer (spousal rollover, ITA 70(6)): owners +
            // tax attribution change; lots/basis are holdings state, untouched
            // here.
            AccountEvent::Retitled {
                account,
                to_owners,
                to_attribution,
            } => {
                let acct = state.get_mut(&account).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Retitled before Opened for account {account:?}"
                    ))
                })?;
                acct.legal_owners = to_owners;
                acct.tax_attribution = to_attribution;
            }
            // Balance-affecting events do not change account *structure*.
            // The Holdings projection (next task) handles them.
            AccountEvent::Contributed { .. }
            | AccountEvent::Withdrew { .. }
            | AccountEvent::Transferred { .. }
            | AccountEvent::OpeningCash { .. } => {}
        }
        Ok(())
    }
}

/// The US's records, then Canada's, in the proved books.
const US: usize = 0;
const CANADA: usize = 1;
const COUNTRIES: usize = 2;

/// What [`HoldingsProjection`] folds the log into: the books proved in
/// `shared/spec` to meet its specification, and what they do not hold about
/// each lot. Read it as plain [`Holdings`] with [`Books::holdings`].
///
/// The proved books hold the household's holdings once: each account's cash,
/// its owners and their weights, and its blocks of shares, each owner's part
/// of each. Beside them they hold, for the US and for Canada, each owner's
/// record of their shares' cost: the US's by lot, and Canada's by the
/// security's pool in every account Canada does not shelter (ITA s. 47(1);
/// `Law/Canada/IdenticalProperties.lean`, `pools`) and by lot in the others.
/// So an owner's identical properties in all their accounts Canada does not
/// shelter have one cost, and a sale out of any of them takes its proportion
/// of it. The records agree with the holdings by construction (the
/// specification's `Books.agrees`), so no two copies are kept in step.
///
/// Beside the books, as `Simulator/Lots/Spec.lean` keeps its register, these
/// keep every sale, with its date and so its tax year, and how many of each
/// lot's shares have replaced a loss in each country. A
/// [`TradeEvent::LossMatched`] names its sale and its acquisition; it is
/// checked against them and run on that country's records, as a deferral
/// (`defer`) or a denial the books report.
pub struct Books {
    proved: books::Books,
    /// Each member's number in the proved books, in the order first named.
    people: BTreeMap<MemberId, usize>,
    /// Each security's number, in the order first held.
    securities: BTreeMap<Symbol, usize>,
    /// The property each security is, as the household declares it
    /// ([`Books::name_properties`]); a security not named is its own.
    properties: BTreeMap<Symbol, String>,
    accounts: BTreeMap<AccountId, AccountBook>,
    /// Every sale, by its `Sell` envelope, and the order they were made in.
    sales: BTreeMap<EventId, Sale>,
    sale_order: Vec<EventId>,
    /// The next lot's place in the order lots are taken in, across accounts.
    next_order: u64,
    /// Every loss matched, in the order matched.
    matches: Vec<LossMatch>,
}

mod owned_replacement;
pub use owned_replacement::{OwnedAcquisition, SalePortion, UsTaxLot};

/// A sale, as the books keep it beside the proved books: what a match of its
/// loss is checked against. Shares are in hundred-millionths of a share and
/// money in cents, as the proved books count them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sale {
    pub account: AccountId,
    pub lot_id: LotId,
    pub symbol: Symbol,
    /// The trade date; its year is the sale's tax year.
    pub at: Date,
    pub shares: u64,
    /// The US basis of the shares sold, and what they were sold for.
    pub us_basis: u64,
    pub us_proceeds: u64,
    /// The Canadian cost of the shares sold: their part of the lot's cost, or
    /// of the pool's where Canada pools. Their proceeds in Canadian dollars
    /// are not in the `Sell`, so a match states the loss.
    pub ca_basis: u64,
    /// For each country, the US first: the sale's loss once a match has
    /// stated it, the shares matched so far, and the loss matched on them.
    pub loss: [Option<u64>; 2],
    pub matched: [u64; 2],
    pub matched_loss: [u64; 2],
    /// Actual proceeds and tax basis by owner and homogeneous tax portion.
    pub portions: [Vec<SalePortion>; 2],
    legacy_matched: [bool; 2],
}

/// A lot taken in, as the books keep it beside the proved books, for
/// matching a loss to it. Shares are in hundred-millionths of a share.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Acquisition {
    pub account: AccountId,
    pub lot_id: LotId,
    pub symbol: Symbol,
    /// When it was acquired, if known: a purchase's trade date, or an opening
    /// lot's sourced purchase date.
    pub acquired_at: Option<Date>,
    /// The shares acquired, and those its slot holds now.
    pub shares: u64,
    pub held: u64,
    /// For each country, the US first: its shares that have replaced a loss.
    pub used: [u64; 2],
}

/// One match of a loss to its replacement, as run on a country's records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LossMatch {
    /// The `Sell` the loss came from.
    pub sale: EventId,
    /// The tax year the sale was made in, whose return the matched loss is
    /// realized back in.
    pub tax_year: i32,
    pub country: TaxCountry,
    pub account: AccountId,
    pub lot_id: LotId,
    pub shares: u64,
    pub amount: u64,
    pub denied: bool,
}

/// An owner's shares of a security and their Canadian cost, in total.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pool {
    pub shares: Quantity<Share>,
    pub cost: Currency<CAD>,
}

impl Default for Pool {
    /// No shares, at no cost.
    fn default() -> Pool {
        Pool::new(0, 0)
    }
}

impl Pool {
    /// Hundred-millionths of a share and cents, as the books count them.
    fn new(shares: u128, cost: u128) -> Pool {
        let exact = |units: u128, scale: u32| {
            Decimal::from_i128_with_scale(i128::try_from(units).unwrap_or(i128::MAX), scale)
                .normalize()
        };
        Pool {
            shares: Quantity::new(exact(shares, 8)),
            cost: Currency::new(exact(cost, 2)),
        }
    }
}

fn country_index(country: TaxCountry) -> usize {
    match country {
        TaxCountry::Us => US,
        TaxCountry::Canada => CANADA,
    }
}

/// A date as the proved books count it: days from 1 January of year 0
/// (`Date.days`), so 1 January 1970 is day 719,528.
fn day(date: Date) -> u64 {
    let first = Date::from_ymd(1, 1, 1).expect("1 January of year 1");
    // Year 0 is a leap year: 1 January of year 1 is its day 366.
    u64::try_from(first.days_until(&date) + 366).unwrap_or(0)
}

/// Cents, which a total of several records' costs may take past a `u64`, as
/// an amount.
fn total_cents(cents: u128) -> Decimal {
    Decimal::from_i128_with_scale(i128::try_from(cents).unwrap_or(i128::MAX), 2).normalize()
}

/// One account's place in the proved books, and what is kept beside them.
struct AccountBook {
    /// The index `open_account` gave it.
    index: usize,
    /// One entry per slot, in slot order: a lot's identity, quote and dates.
    lots: Vec<LotDetails>,
    /// Its history has begun: it has had a contribution, withdrawal,
    /// transfer, purchase or sale. Opening cash and opening lots are refused
    /// then, and so is restating a lot's cost, so an account's opening is
    /// only ever what it held before anything happened to it.
    active: bool,
    /// The account's type and its owners, as opened or retitled: which
    /// countries shelter it, and whose acquisitions it holds.
    account_type: AccountType,
    owners: TaxAttribution,
}

/// What the proved books do not hold about a lot.
struct LotDetails {
    id: LotId,
    symbol: Symbol,
    market_unit_price: Currency<USD>,
    acquired_at: Date,
    purchased_at: Option<Date>,
    /// Its place in the order lots are taken in, across accounts.
    order: u64,
    /// Bought, so acquired on its trade date, rather than held at the opening.
    bought: bool,
    /// The security's number in the proved books.
    security: usize,
    /// The shares taken in, and, for each country, the US first, those that
    /// have replaced a loss.
    shares: u64,
    used: [u64; 2],
    /// Shares at acquisition or succession, in the order costs were
    /// divided among the owners, and each country's cost of
    /// it as last stated.
    owners: Vec<Part>,
    stated: [u64; COUNTRIES],
    us_parts: BTreeMap<usize, Vec<UsTaxLot>>,
    ca_used: BTreeMap<usize, u64>,
    legacy_used: [bool; COUNTRIES],
    inherited: bool,
}

impl LotDetails {
    /// When the lot was acquired, if known.
    fn acquired(&self) -> Option<Date> {
        if self.bought {
            Some(self.acquired_at)
        } else {
            self.purchased_at
        }
    }
}

impl AccountBook {
    /// The slot holding the lot `id`, if the account took one in.
    fn slot(&self, id: LotId) -> Option<usize> {
        self.lots.iter().position(|lot| lot.id == id)
    }
}

impl Default for Books {
    fn default() -> Self {
        Books {
            proved: books::Books::new(COUNTRIES),
            people: BTreeMap::new(),
            securities: BTreeMap::new(),
            properties: BTreeMap::new(),
            accounts: BTreeMap::new(),
            sales: BTreeMap::new(),
            sale_order: Vec::new(),
            next_order: 0,
            matches: Vec::new(),
        }
    }
}

impl Books {
    /// Every opened account's cash and lots, in the order the account took
    /// them in. A lot that has all been sold stays, with no shares and no
    /// basis. A lot's US basis and Canadian cost are its owners' costs under
    /// it in each country ([`Books::lot_costs`]).
    pub fn holdings(&self) -> Holdings {
        let us = self.lot_costs(US);
        let canada = self.lot_costs(CANADA);
        Holdings {
            per_account: self
                .accounts
                .iter()
                .map(|(id, book)| {
                    let index = book.index;
                    let lots = book
                        .lots
                        .iter()
                        .enumerate()
                        .map(|(slot, lot)| {
                            let shares = self.proved.shares(index, slot);
                            Lot {
                                id: lot.id,
                                symbol: lot.symbol.clone(),
                                quantity: Quantity::new(units::from_share_units(shares)),
                                us_basis: Currency::new(total_cents(us[&(index, slot)])),
                                ca_cost: Currency::new(total_cents(canada[&(index, slot)])),
                                market_unit_price: lot.market_unit_price,
                                acquired_at: lot.acquired_at,
                                purchased_at: lot.purchased_at,
                            }
                        })
                        .collect();
                    let cash = Currency::new(units::from_cents(self.proved.cash(index)));
                    (*id, AccountHoldings { cash, lots })
                })
                .collect(),
        }
    }

    /// Every lot's cost in a country, by account index and slot: what its
    /// owners' records hold under it. Under a lot's own key that is the
    /// entry. A pool holds one cost for all its shares, each of which costs
    /// the average (s. 47(1)(a)), so each owner's pool cost is divided among
    /// the lots that hold its shares by their shares (`books::divide`, in
    /// the order the accounts were opened and then by slot), the rounding
    /// carried from one lot to the next: the lots' costs add up to the pool's
    /// exactly, and each is within a cent of its shares at the average.
    fn lot_costs(&self, country: usize) -> BTreeMap<(usize, usize), u128> {
        let mut books: Vec<&AccountBook> = self.accounts.values().collect();
        books.sort_by_key(|book| book.index);
        let mut costs = BTreeMap::new();
        // Each owner's pool, and the shares of it each lot holds.
        let mut pools: BTreeMap<(usize, usize), Vec<Part>> = BTreeMap::new();
        let mut places = Vec::new();
        for book in books {
            for (slot, lot) in book.lots.iter().enumerate() {
                let mut cost = 0u128;
                let key = self.key(country, book, slot);
                for owner in &lot.owners {
                    match key {
                        key @ Key::Lot(..) => {
                            cost += u128::from(self.proved.entry(country, owner.person, key).1)
                        }
                        Key::Pool(security) => {
                            let held = self.proved.owner_shares(book.index, slot, owner.person);
                            if held > 0 {
                                let lots = pools.entry((owner.person, security)).or_default();
                                lots.push(Part {
                                    person: places.len(),
                                    shares: held,
                                });
                                places.push((book.index, slot));
                            }
                        }
                    }
                }
                costs.insert((book.index, slot), cost);
            }
        }
        for ((person, security), lots) in pools {
            let (_, cost) = self.proved.entry(country, person, Key::Pool(security));
            for part in books::divide(&lots, cost) {
                *costs.get_mut(&places[part.person]).expect("a lot's place") +=
                    u128::from(part.shares);
            }
        }
        costs
    }

    /// Each owner's Canadian shares and cost of each property across every
    /// account Canada does not shelter: their pool of it (ITA s. 47(1)), what
    /// the law fixes of their Canadian cost, whichever account holds which
    /// share, keyed by the property ([`Books::property`]). An owner who holds
    /// none of a property has no entry.
    pub fn canadian_pools(&self) -> BTreeMap<(MemberId, String), Pool> {
        let members = self.members();
        let mut pools: BTreeMap<(MemberId, String), (u128, u128)> = BTreeMap::new();
        let mut pooled = BTreeMap::new();
        for book in self.accounts.values() {
            if crate::shelters::canada(book.account_type) {
                continue;
            }
            for (slot, lot) in book.lots.iter().enumerate() {
                let key = self.key(CANADA, book, slot);
                for owner in &lot.owners {
                    if self.proved.owner_shares(book.index, slot, owner.person) == 0 {
                        continue;
                    }
                    let place = (members[&owner.person], self.property(&lot.symbol));
                    let (shares, cost) = self.proved.entry(CANADA, owner.person, key);
                    match key {
                        Key::Lot(..) => {
                            let pool = pools.entry(place).or_default();
                            pool.0 += u128::from(shares);
                            pool.1 += u128::from(cost);
                        }
                        Key::Pool(_) => {
                            pooled.insert(place, (u128::from(shares), u128::from(cost)));
                        }
                    }
                }
            }
        }
        pools.extend(pooled);
        pools
            .into_iter()
            .map(|(place, (shares, cost))| (place, Pool::new(shares, cost)))
            .collect()
    }

    /// What [`Books::canadian_pools`] would be if every lot in an account
    /// Canada does not shelter held the shares it was taken in with at the
    /// Canadian cost it was last stated at, leaving out the lots `except`
    /// names: the pools the opening's own statements give. Each owner takes
    /// their part of a lot's stated cost by their shares of it
    /// (`books::divide`). After a sale or a deferred loss these are not the
    /// books' pools; before either, a source that restates the lots `except`
    /// names, added in, must give exactly the books' pools.
    pub fn canadian_pools_stated(
        &self,
        except: &BTreeSet<LotId>,
    ) -> BTreeMap<(MemberId, String), Pool> {
        let members = self.members();
        let mut pools: BTreeMap<(MemberId, String), (u128, u128)> = BTreeMap::new();
        for book in self.accounts.values() {
            if crate::shelters::canada(book.account_type) {
                continue;
            }
            for lot in book.lots.iter().filter(|lot| !except.contains(&lot.id)) {
                let costs = books::divide(&lot.owners, lot.stated[CANADA]);
                for (owner, cost) in lot.owners.iter().zip(costs) {
                    if owner.shares == 0 {
                        continue;
                    }
                    let pool = pools
                        .entry((members[&owner.person], self.property(&lot.symbol)))
                        .or_default();
                    pool.0 += u128::from(owner.shares);
                    pool.1 += u128::from(cost.shares);
                }
            }
        }
        pools
            .into_iter()
            .map(|(place, (shares, cost))| (place, Pool::new(shares, cost)))
            .collect()
    }

    /// The property a security is: the identity the household declared for
    /// it, or its own symbol if it declared none.
    pub fn property(&self, symbol: &Symbol) -> String {
        self.properties
            .get(symbol)
            .cloned()
            .unwrap_or_else(|| symbol.as_str().to_owned())
    }

    /// Name the property each security is, as the household declares it, so
    /// Canada's pools are keyed by it ([`Books::canadian_pools`]). The
    /// household names identical properties by one security: no two
    /// securities may be named one property, and a property may not take the
    /// name of a security the books hold that is not named, so one property
    /// is always one security and its pool the security's. Refused, nothing
    /// is named.
    pub fn name_properties(
        &mut self,
        names: &BTreeMap<Symbol, String>,
    ) -> Result<(), ProjectionError> {
        let mut named = self.properties.clone();
        for (symbol, property) in names {
            require(!property.trim().is_empty(), || {
                format!("{} is named no property", symbol.as_str())
            })?;
            let was = named.insert(symbol.clone(), property.clone());
            require(was.is_none_or(|was| &was == property), || {
                format!("{} is named two properties", symbol.as_str())
            })?;
        }
        let mut securities: BTreeMap<&str, &Symbol> = BTreeMap::new();
        for (symbol, property) in &named {
            require(securities.insert(property, symbol).is_none(), || {
                format!("two securities are named the property {property}")
            })?;
        }
        for symbol in self.securities.keys() {
            require(
                named.contains_key(symbol) || !securities.contains_key(symbol.as_str()),
                || {
                    format!(
                        "a property is named {}, a security not named",
                        symbol.as_str()
                    )
                },
            )?;
        }
        self.properties = named;
        Ok(())
    }

    /// Each member by their number in the proved books.
    fn members(&self) -> BTreeMap<usize, MemberId> {
        self.people
            .iter()
            .map(|(member, person)| (*person, *member))
            .collect()
    }

    /// An opened account's type and owners.
    pub fn account(&self, id: &AccountId) -> Option<(AccountType, &TaxAttribution)> {
        self.accounts
            .get(id)
            .map(|book| (book.account_type, &book.owners))
    }

    pub fn cash_cents(&self, id: &AccountId) -> Option<u64> {
        Some(self.proved.cash(self.accounts.get(id)?.index))
    }

    pub fn lot_slot(&self, id: &AccountId, lot: LotId) -> Option<(usize, &Symbol)> {
        let book = self.accounts.get(id)?;
        let slot = book.slot(lot)?;
        Some((slot, &book.lots[slot].symbol))
    }

    /// Every sale, in the order made, with the `Sell` envelope it was.
    /// Sell `shares` hundred-millionths of a share of a lot for `proceeds`
    /// cents on `at`, as a [`TradeEvent::Sell`] with the id `id` does: each
    /// owner gives their part of the shares and, in each country, their part
    /// of the cost under the lot's key, rounded down to a cent. An opening
    /// sale is made this way, its proceeds already a whole number of cents.
    pub fn sell(
        &mut self,
        id: EventId,
        account: AccountId,
        lot_id: LotId,
        at: Date,
        shares: u64,
        proceeds: u64,
    ) -> Result<&Sale, ProjectionError> {
        require(shares > 0, || {
            format!(
                "Sell of {} shares is not a sale of any shares",
                units::from_share_units(shares)
            )
        })?;
        let book = self.book(&account, "Sell")?;
        let index = book.index;
        let slot = book.slot(lot_id).ok_or_else(|| {
            ProjectionError::MissingPrerequisite(format!("Sell references unknown lot {lot_id:?}"))
        })?;
        self.room_for(index, proceeds)?;
        require(!self.sales.contains_key(&id), || {
            format!("Sell {id:?} applied twice")
        })?;
        // Each owner gives their part of the shares, and in each
        // country it leaves their record with its part of the cost
        // under the lot's key, rounded down to a cent, the record
        // keeping the rest. Fail loud rather than mint cash against
        // negative inventory.
        let held = self.proved.shares(index, slot);
        require(shares <= held, || {
            format!(
                "Sell of {} exceeds lot {lot_id:?} quantity {}",
                units::from_share_units(shares),
                units::from_share_units(held)
            )
        })?;
        let sold = self.sell_owned(account, index, slot, shares, proceeds);
        // A lot all sold keeps its slot, with no shares and no basis.
        let book = self.book_mut(&account, "Sell")?;
        book.active = true;
        book.lots[slot].us_parts = sold.remaining_us;
        let symbol = book.lots[slot].symbol.clone();
        self.sales.insert(
            id,
            Sale {
                account,
                lot_id,
                symbol,
                at,
                shares,
                us_basis: sold.portions[US].iter().map(|part| part.basis).sum(),
                us_proceeds: proceeds,
                ca_basis: sold.portions[CANADA].iter().map(|part| part.basis).sum(),
                loss: [None; 2],
                matched: [0; 2],
                matched_loss: [0; 2],
                portions: sold.portions,
                legacy_matched: [false; 2],
            },
        );
        self.sale_order.push(id);
        Ok(&self.sales[&id])
    }

    pub fn owner_portions(&self, sale: EventId, country: TaxCountry) -> &[SalePortion] {
        let c = country_index(country);
        self.sales
            .get(&sale)
            .filter(|sale| !sale.legacy_matched[c])
            .map_or(&[], |sale| &sale.portions[c])
    }

    pub fn sales(&self) -> impl Iterator<Item = (EventId, &Sale)> {
        self.sale_order.iter().map(|id| (*id, &self.sales[id]))
    }

    /// Every lot taken in, in the order taken in across accounts.
    pub fn acquisitions(&self) -> Vec<Acquisition> {
        let mut all: Vec<(u64, Acquisition)> = self
            .accounts
            .iter()
            .flat_map(|(id, book)| {
                book.lots.iter().enumerate().map(move |(slot, lot)| {
                    (
                        lot.order,
                        Acquisition {
                            account: *id,
                            lot_id: lot.id,
                            symbol: lot.symbol.clone(),
                            acquired_at: lot.acquired(),
                            shares: lot.shares,
                            held: self.proved.shares(book.index, slot),
                            used: lot.used,
                        },
                    )
                })
            })
            .collect();
        all.sort_by_key(|(order, _)| *order);
        all.into_iter()
            .map(|(_, acquisition)| acquisition)
            .collect()
    }

    /// Every loss matched, in the order matched.
    pub fn matches(&self) -> &[LossMatch] {
        &self.matches
    }

    /// The loss a country's matches have denied outright, in cents.
    pub fn denied(&self, country: TaxCountry) -> u64 {
        self.matches
            .iter()
            .filter(|m| m.country == country && m.denied)
            .map(|m| m.amount)
            .sum()
    }

    fn book(&self, id: &AccountId, what: &str) -> Result<&AccountBook, ProjectionError> {
        self.accounts.get(id).ok_or_else(|| {
            ProjectionError::MissingPrerequisite(format!("{what} before Opened for {id:?}"))
        })
    }

    fn book_mut(
        &mut self,
        id: &AccountId,
        what: &str,
    ) -> Result<&mut AccountBook, ProjectionError> {
        self.accounts.get_mut(id).ok_or_else(|| {
            ProjectionError::MissingPrerequisite(format!("{what} before Opened for {id:?}"))
        })
    }

    /// A member's number in the proved books, given the next one if they are
    /// new. Refused past what the books can count.
    fn person(&mut self, member: MemberId) -> Result<usize, ProjectionError> {
        let next = self.people.len();
        require(next < usize::MAX - 1, || {
            "no more people fit in the books".into()
        })?;
        Ok(*self.people.entry(member).or_insert(next))
    }

    /// A security's number in the proved books.
    fn security(&mut self, symbol: &Symbol) -> usize {
        let next = self.securities.len();
        *self.securities.entry(symbol.clone()).or_insert(next)
    }

    /// An account's owners as the proved books hold them: each with their
    /// weight as a whole number, their share scaled by the same power of ten
    /// for all of them, at most a billion, so `0.25` and `0.75` weigh 25 and
    /// 75. Shares finer than a billionth are rounded to one, ties to even.
    fn owner_parts(&mut self, owners: &TaxAttribution) -> Result<Vec<Part>, ProjectionError> {
        let weights = owners.weights();
        let scale = weights
            .iter()
            .map(|(_, weight)| weight.scale())
            .max()
            .unwrap_or(0)
            .min(9);
        let unit = Decimal::from(10u64.pow(scale));
        let mut parts = Vec::new();
        for (member, weight) in weights {
            let person = self.person(member)?;
            let shares = (weight * unit)
                .round_dp_with_strategy(0, rust_decimal::RoundingStrategy::MidpointNearestEven)
                .to_u64()
                .ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "an owner's weight of {weight} is negative or too large"
                    ))
                })?;
            parts.push(Part { person, shares });
        }
        require(parts.iter().any(|part| part.shares > 0), || {
            "an account whose owners have no weight".into()
        })?;
        Ok(parts)
    }

    /// The key under which a country keeps the cost of the lot in an
    /// account's slot: its security's pool where the country pools, the lot
    /// itself elsewhere (`Key.of`).
    fn key(&self, country: usize, book: &AccountBook, slot: usize) -> Key {
        Self::key_of(&self.proved, country, book, slot, book.lots[slot].security)
    }

    /// The key a country keeps a lot of `security` in an account's slot
    /// under, the slot not yet taken.
    fn key_of(
        proved: &books::Books,
        country: usize,
        book: &AccountBook,
        slot: usize,
        security: usize,
    ) -> Key {
        if proved.pooled(country, book.index) {
            Key::Pool(security)
        } else {
            Key::Lot(book.index, slot)
        }
    }

    /// Refused unless the books can take `cents` more cash into the account:
    /// the condition the proof of `deposit`, `transfer` and `sell` is under.
    fn room_for(&self, index: usize, cents: u64) -> Result<(), ProjectionError> {
        require(self.proved.cash(index).checked_add(cents).is_some(), || {
            format!("{cents} cents more would take the account past what the books can hold")
        })
    }

    /// Refused if the account already took in a lot `id`, has no room for
    /// another slot, or an owner's record has no room under the lot's key
    /// for its shares and each country's cost: the conditions the proof of
    /// `acquire` is under.
    fn new_slot(
        &self,
        book: &AccountBook,
        id: LotId,
        security: usize,
        shares: u64,
        costs: [u64; COUNTRIES],
    ) -> Result<(), ProjectionError> {
        require(book.slot(id).is_none(), || {
            format!("the account already holds a lot {id:?}")
        })?;
        let slot = self.proved.slots(book.index);
        require(slot < usize::MAX, || {
            "another lot would take the account past what the books can hold".into()
        })?;
        for (country, cost) in costs.into_iter().enumerate() {
            let key = Self::key_of(&self.proved, country, book, slot, security);
            for (member, _) in book.owners.weights() {
                let Some(&person) = self.people.get(&member) else {
                    continue;
                };
                let (held, held_cost) = self.proved.entry(country, person, key);
                require(
                    held.checked_add(shares).is_some() && held_cost.checked_add(cost).is_some(),
                    || "another lot would take a record past what the books can hold".into(),
                )?;
            }
        }
        Ok(())
    }

    /// Take in a lot: acquire it in the proved books, paying `paid`, and keep
    /// its details beside them. `false` if the books refuse it.
    #[allow(clippy::too_many_arguments)]
    fn take_in(
        &mut self,
        account: &AccountId,
        id: LotId,
        symbol: Symbol,
        market_unit_price: Currency<USD>,
        at: Date,
        bought: bool,
        shares: u64,
        paid: u64,
        costs: [u64; COUNTRIES],
    ) -> Result<bool, ProjectionError> {
        require(
            self.properties.contains_key(&symbol)
                || !self.properties.values().any(|p| p == symbol.as_str()),
            || {
                format!(
                    "a property is named {}, a security not named",
                    symbol.as_str()
                )
            },
        )?;
        let security = self.security(&symbol);
        let book = self.book(account, "a lot")?;
        self.new_slot(book, id, security, shares, costs)?;
        let index = book.index;
        let members: Vec<MemberId> = book.owners.weights().into_iter().map(|(m, _)| m).collect();
        let slot = self.proved.slots(index);
        if !self
            .proved
            .acquire(index, security, day(at), shares, paid, &costs.to_vec())
        {
            return Ok(false);
        }
        let mut owners = Vec::new();
        for member in members {
            let person = self.people[&member];
            owners.push(Part {
                person,
                shares: self.proved.owner_shares(index, slot, person),
            });
        }
        let order = self.next_order;
        self.next_order += 1;
        let book = self.book_mut(account, "a lot")?;
        book.lots.push(LotDetails {
            id,
            symbol,
            market_unit_price,
            acquired_at: at,
            purchased_at: None,
            order,
            bought,
            security,
            shares,
            used: [0; 2],
            owners,
            stated: costs,
            us_parts: BTreeMap::new(),
            ca_used: BTreeMap::new(),
            legacy_used: [false; COUNTRIES],
            inherited: false,
        });
        Ok(true)
    }
}

/// Whether each country, the US first, pools identical properties in an
/// account of this type (`pools`, `Key.of`): the US nowhere (Pub. 550,
/// `Law/US/Basis.lean`), Canada in every account it does not shelter (ITA
/// s. 47(1), `Law/Canada/IdenticalProperties.lean`).
fn pooled(account_type: AccountType) -> Vec<bool> {
    vec![false, !crate::shelters::canada(account_type)]
}

/// `amount` in cents, or refused.
fn cents<C: domain::currency::CurrencyTag>(
    what: &str,
    amount: Currency<C>,
) -> Result<u64, ProjectionError> {
    units::to_cents(amount.amount()).ok_or_else(|| {
        ProjectionError::MissingPrerequisite(format!(
            "{what} of {} is negative, or not a whole number of cents the books can hold",
            amount.amount()
        ))
    })
}

/// `quantity` in hundred-millionths of a share, or refused.
fn shares(what: &str, quantity: Quantity<Share>) -> Result<u64, ProjectionError> {
    units::to_share_units(quantity.amount()).ok_or_else(|| {
        ProjectionError::MissingPrerequisite(format!(
            "{what} of {} shares is negative, finer than a hundred-millionth of a share, \
             or more than the books can hold",
            quantity.amount()
        ))
    })
}

/// Read the log as every account's cash and lots.
pub fn project_holdings(log: &EventLog) -> Result<Holdings, ProjectionError> {
    events::project(log, &HoldingsProjection, None).map(|books| books.holdings())
}

/// Folds the event log into per-account cash + lots.
///
/// Consumes both `AccountEvent::*` (cash contributed, withdrawn and
/// transferred) and `TradeEvent::*` (lots held at the opening, bought and
/// sold). `cash` is only cash: an account is worth its cash plus its lots at
/// their quotes. Cross-family decode pattern per `crates/plan/src/projection.rs`.
///
/// Each event is one or more operations of the proved books. Every amount
/// converts to whole cents, and every quantity to hundred-millionths of a
/// share, exactly or the event is refused: nothing is rounded here. An event
/// is checked in full before the books change, and one the books refuse
/// leaves them as they were.
pub struct HoldingsProjection;

impl Projection for HoldingsProjection {
    type State = Books;
    type Error = ProjectionError;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        if env.variant.starts_with("AccountEvent::") {
            self.apply_account_event(state, env)
        } else if env.variant.starts_with("TradeEvent::") {
            self.apply_trade_event(state, env)
        } else {
            Ok(())
        }
    }
}

impl HoldingsProjection {
    fn apply_account_event(
        &self,
        state: &mut Books,
        env: &EventEnvelope,
    ) -> Result<(), ProjectionError> {
        let event = codec::account::decode(env).map_err(ProjectionError::Codec)?;
        match event {
            AccountEvent::Opened {
                id,
                tax_attribution,
                account_type,
                ..
            } => {
                if !state.accounts.contains_key(&id) {
                    require(state.proved.accounts() < usize::MAX, || {
                        "no more accounts fit in the books".into()
                    })?;
                    let owners = state.owner_parts(&tax_attribution)?;
                    let index = state.proved.open_account(pooled(account_type), owners);
                    state.accounts.insert(
                        id,
                        AccountBook {
                            index,
                            lots: Vec::new(),
                            active: false,
                            account_type,
                            owners: tax_attribution,
                        },
                    );
                }
            }
            AccountEvent::Closed { .. } => {
                // Closing an account doesn't remove its history. The
                // projection state retains the AccountHoldings entry.
            }
            AccountEvent::Retitled {
                account,
                to_attribution,
                ..
            } => {
                // Spousal rollover (ITA 70(6)) changes legal ownership + tax
                // attribution only (`Books.retitle`): the blocks it holds,
                // and each owner's record of them, carry over as they are.
                // Later acquisitions in it are the new owners'.
                if let Some(index) = state.accounts.get(&account).map(|book| book.index) {
                    let owners = state.owner_parts(&to_attribution)?;
                    state.proved.retitle(index, owners);
                    state.book_mut(&account, "Retitled")?.owners = to_attribution;
                }
            }
            AccountEvent::Contributed { id, amount, .. } => {
                let index = state.book(&id, "Contributed")?.index;
                let amount = cents("Contributed", amount)?;
                state.room_for(index, amount)?;
                state.proved.deposit(index, amount);
                state.book_mut(&id, "Contributed")?.active = true;
            }
            AccountEvent::Withdrew { id, amount, .. } => {
                let index = state.book(&id, "Withdrew")?.index;
                let amount = cents("Withdrew", amount)?;
                // Fail loud rather than mint a negative balance: an upstream
                // sequencing bug would otherwise be absorbed silently.
                require(state.proved.withdraw(index, amount), || {
                    format!("Withdrew {amount} cents exceeds the cash in {id:?}")
                })?;
                state.book_mut(&id, "Withdrew")?.active = true;
            }
            AccountEvent::Transferred { from, to, amount } => {
                let source = state.book(&from, "Transferred.from")?.index;
                let target = state.book(&to, "Transferred.to")?.index;
                let amount = cents("Transferred", amount)?;
                state.room_for(target, amount)?;
                // Fail loud rather than overdraw the source account.
                require(state.proved.transfer(source, target, amount), || {
                    format!("Transferred {amount} cents exceeds the cash in {from:?}")
                })?;
                state.book_mut(&from, "Transferred")?.active = true;
                state.book_mut(&to, "Transferred")?.active = true;
            }
            AccountEvent::OpeningCash { id, amount } => {
                let book = state.book(&id, "OpeningCash")?;
                require(!book.active, || {
                    format!("OpeningCash after {id:?} has had activity")
                })?;
                let index = book.index;
                let amount = cents("OpeningCash", amount)?;
                state.room_for(index, amount)?;
                state.proved.deposit(index, amount);
            }
        }
        Ok(())
    }

    fn apply_trade_event(
        &self,
        state: &mut Books,
        env: &EventEnvelope,
    ) -> Result<(), ProjectionError> {
        let event = codec::trade::decode(env).map_err(ProjectionError::Codec)?;
        let at = env.occurred_at.date();
        match event {
            TradeEvent::Buy {
                account,
                symbol,
                lot_id,
                quantity,
                unit_cost,
                ca_cost,
            } => {
                state.book(&account, "Buy")?;
                let shares = shares("Buy", quantity)?;
                require(shares > 0, || {
                    format!("Buy of {quantity:?} is not a purchase of any shares")
                })?;
                require(unit_cost.amount() >= Decimal::ZERO, || {
                    format!("Buy at negative unit cost {unit_cost:?}")
                })?;
                let cost = cents("Buy", unit_cost * quantity)?;
                let ca_cost = cents("Buy's Canadian cost", ca_cost)?;
                // A purchase pays its cost out of cash, and its US basis is
                // what was paid; each owner's part enters their records at
                // each country's cost. Fail loud rather than mint a negative
                // balance. Opening Buy events also encode synthetic
                // snapshots: the lot has no `purchased_at`, and for matching a
                // loss a purchase is acquired on its trade date.
                let accepted = state.take_in(
                    &account,
                    lot_id,
                    symbol,
                    unit_cost,
                    at,
                    true,
                    shares,
                    cost,
                    [cost, ca_cost],
                )?;
                require(accepted, || {
                    format!("Buy costing {cost} cents exceeds the cash in {account:?}")
                })?;
                state.book_mut(&account, "Buy")?.active = true;
            }
            TradeEvent::OpeningLotBasis {
                account,
                lot_id,
                us_basis,
                ca_cost,
                market_unit_price,
                provenance,
            } => {
                if us_basis.amount().is_sign_negative()
                    || ca_cost.amount().is_sign_negative()
                    || market_unit_price.amount() <= Decimal::ZERO
                    || provenance.0.trim().is_empty()
                {
                    return Err(ProjectionError::MissingPrerequisite(
                        "invalid opening basis/valuation snapshot".into(),
                    ));
                }
                let stated = [
                    cents("OpeningLotBasis", us_basis)?,
                    cents("OpeningLotBasis's Canadian cost", ca_cost)?,
                ];
                let book = state.book(&account, "OpeningLotBasis")?;
                let slot = book.slot(lot_id).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(
                        "opening basis references an unknown lot".into(),
                    )
                })?;
                // An opening's cost is restated only while it is still the
                // opening.
                require(!book.active, || {
                    format!("OpeningLotBasis restated after {account:?} has had activity")
                })?;
                let rebases = restatement(state, book, slot, stated)?;
                // Each is accepted: it names all the shares a record holds.
                for (country, person, key, shares, value) in rebases {
                    let had = state.proved.rebase(country, person, key, shares, value);
                    assert!(had.is_some(), "a rebase of the shares a record holds");
                }
                let lot = &mut state.book_mut(&account, "OpeningLotBasis")?.lots[slot];
                lot.market_unit_price = market_unit_price;
                lot.stated = stated;
            }
            TradeEvent::OpeningLotAcquisition {
                account,
                lot_id,
                purchased_at,
            } => {
                let lot = state
                    .accounts
                    .get_mut(&account)
                    .and_then(|book| book.lots.iter_mut().find(|lot| lot.id == lot_id))
                    .ok_or_else(|| {
                        ProjectionError::MissingPrerequisite(
                            "opening acquisition references an unknown lot".into(),
                        )
                    })?;
                lot.purchased_at = purchased_at;
            }
            TradeEvent::OpeningLotSource {
                account,
                lot_id,
                source,
            } => {
                let known = state
                    .accounts
                    .get(&account)
                    .and_then(|book| book.slot(lot_id))
                    .is_some();
                if !source.is_valid() || !known {
                    return Err(ProjectionError::MissingPrerequisite(
                        "invalid opening source or unknown referenced lot".into(),
                    ));
                }
                // Administrative annotation; quantities, dates and basis stay
                // in Holdings. Identity is projected separately below.
            }
            TradeEvent::OpeningLot {
                account,
                symbol,
                lot_id,
                quantity,
                us_basis,
                ca_cost,
                market_unit_price,
            } => {
                let book = state.book(&account, "OpeningLot")?;
                require(!book.active, || {
                    format!("OpeningLot after {account:?} has had activity")
                })?;
                let shares = shares("OpeningLot", quantity)?;
                require(shares > 0, || {
                    format!("OpeningLot of {quantity:?} holds no shares")
                })?;
                let us_basis = cents("OpeningLot", us_basis)?;
                let ca_cost = cents("OpeningLot's Canadian cost", ca_cost)?;
                require(market_unit_price.amount() >= Decimal::ZERO, || {
                    format!("OpeningLot at negative quote {market_unit_price:?}")
                })?;
                // Held, not bought: acquired paying nothing, each country's
                // records at its own cost.
                let accepted = state.take_in(
                    &account,
                    lot_id,
                    symbol,
                    market_unit_price,
                    at,
                    false,
                    shares,
                    0,
                    [us_basis, ca_cost],
                )?;
                require(accepted, || {
                    format!("OpeningLot of {quantity:?} holds no shares")
                })?;
            }
            TradeEvent::Sell {
                account,
                lot_id,
                quantity,
                unit_proceeds,
            } => {
                let shares = shares("Sell", quantity)?;
                require(unit_proceeds.amount() >= Decimal::ZERO, || {
                    format!("Sell at negative unit proceeds {unit_proceeds:?}")
                })?;
                let proceeds = cents("Sell", unit_proceeds * quantity)?;
                state.sell(env.id, account, lot_id, at, shares, proceeds)?;
            }
            TradeEvent::InheritedLot {
                account,
                lot_id,
                died,
                survivor,
                us_basis_cents,
            } => {
                let book = state.book(&account, "InheritedLot")?;
                require(
                    died != survivor && book.owners == TaxAttribution::SoleOwner(survivor),
                    || "Inheritance requires a retitled account with one survivor".into(),
                )?;
                let index = book.index;
                let slot = book.slot(lot_id).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite("Unknown inherited lot".into())
                })?;
                let person = |id| {
                    state.people.get(&id).copied().ok_or_else(|| {
                        ProjectionError::MissingPrerequisite(
                            "Unknown inheritance participant".into(),
                        )
                    })
                };
                let dead = person(died)?;
                let heir = person(survivor)?;
                let dying = state.proved.owner_shares(index, slot, dead);
                let held = state.proved.shares(index, slot);
                require(
                    dying > 0 && dying + state.proved.owner_shares(index, slot, heir) == held,
                    || "Inherited lot must pass entirely to the survivor".into(),
                )?;
                // Carry the shares and both costs over, then apply the US
                // result once to the whole block. Its basis may also include
                // a step-up on some of the survivor's shares (IRC §2040(b)).
                state.proved.pass(
                    index,
                    slot,
                    dead,
                    &vec![Part {
                        person: heir,
                        shares: 1,
                    }],
                    &vec![0, 0],
                    &vec![0, 0],
                );
                state
                    .proved
                    .rebase(US, heir, Key::Lot(index, slot), held, us_basis_cents)
                    .expect("survivor holds the whole US lot");
                // Cost projection and later deferrals enumerate the owners
                // of this block. A sole heir need never have held it before.
                let book = state.book_mut(&account, "InheritedLot")?;
                book.lots[slot].us_parts.clear();
                book.lots[slot].inherited = true;
                book.lots[slot].owners = vec![Part {
                    person: heir,
                    shares: held,
                }];
                book.active = true;
            }
            TradeEvent::OwnedLossMatched {
                sale,
                country,
                source,
                loss_cents,
                account,
                lot_id,
                acquirer,
                shares,
                amount_cents,
                denied,
            } => {
                owned_replacement::apply(
                    state,
                    at,
                    source,
                    loss_cents,
                    acquirer,
                    LossMatch {
                        sale,
                        tax_year: 0,
                        country,
                        account,
                        lot_id,
                        shares: self::shares("OwnedLossMatched", shares)?,
                        amount: amount_cents,
                        denied,
                    },
                )?;
            }
            TradeEvent::LossMatched {
                sale,
                country,
                loss_cents,
                account,
                lot_id,
                shares,
                amount_cents,
                denied,
            } => {
                let matched = LossMatch {
                    sale,
                    tax_year: 0,
                    country,
                    account,
                    lot_id,
                    shares: self::shares("LossMatched", shares)?,
                    amount: amount_cents,
                    denied,
                };
                apply_loss_match(state, matched, loss_cents)?;
            }
        }
        Ok(())
    }
}

/// The rebases that restate an opening lot's cost in each country as
/// `stated`: each owner's record under the lot's key given its cost less
/// their part of the cost last stated, plus their part of the new. Under a
/// lot's own key that is the new part itself; under a pool it moves the
/// pool's cost by the difference, so a pool holds what the opening lots in it
/// were last stated at. Checked in full, and refused if a record holds less
/// than the part last stated or has no room for the new.
#[allow(clippy::type_complexity)]
fn restatement(
    state: &Books,
    book: &AccountBook,
    slot: usize,
    stated: [u64; COUNTRIES],
) -> Result<Vec<(usize, usize, Key, u64, u64)>, ProjectionError> {
    let lot = &book.lots[slot];
    let mut rebases = Vec::new();
    for (country, (&was, &now)) in lot.stated.iter().zip(&stated).enumerate() {
        let key = state.key(country, book, slot);
        // A sale out of a pool takes its proportion of the pool's cost as it
        // then was, so restating by the difference after one would leave the
        // pool at a cost no history gives. Refused once any sale of the
        // security has been made from an account the country pools, whoever
        // owned it: a sale does not keep whose pool it took from.
        if let Key::Pool(_) = key {
            require(
                !state.sales.values().any(|sale| {
                    sale.symbol == lot.symbol
                        && state
                            .accounts
                            .get(&sale.account)
                            .is_some_and(|sold| state.proved.pooled(country, sold.index))
                }),
                || {
                    format!(
                        "OpeningLotBasis restates {:?} after a sale of its security out of a pool",
                        lot.id
                    )
                },
            )?;
        }
        let before = books::divide(&lot.owners, was);
        let after = books::divide(&lot.owners, now);
        for ((owner, before), after) in lot.owners.iter().zip(&before).zip(&after) {
            if owner.shares == 0 {
                continue;
            }
            let (shares, cost) = state.proved.entry(country, owner.person, key);
            require(shares > 0, || {
                format!("OpeningLotBasis names {:?}, which holds no shares", lot.id)
            })?;
            let value = cost
                .checked_sub(before.shares)
                .and_then(|rest| rest.checked_add(after.shares))
                .filter(|value| cost.checked_add(*value).is_some())
                .ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(
                        "OpeningLotBasis would take a record below nothing or past what the \
                         books can hold"
                            .into(),
                    )
                })?;
            rebases.push((country, owner.person, key, shares, value));
        }
    }
    Ok(rebases)
}

/// Run a match of a loss to its replacement on its country's records,
/// checked first against the sale and the lot it names, as
/// `Register.Accounts` in `Simulator/Lots/Spec.lean` ties a match to them.
/// The sale is a loss of `loss`, in the US exactly its basis less its
/// proceeds; its matched shares never pass the shares sold, and the loss on
/// them is its carried share of the loss
/// (`crate::replacement::Loss::loss_on`), so the loss matched never passes
/// the loss; and the lot still holds the shares, none of them used for
/// another loss in that country. Then the loss is added to the cost of the
/// lot's owners' records under its key (`defer`), divided among them by
/// their shares of the lot, or, if denied, recorded as denied. Checked in
/// full before anything changes.
fn apply_loss_match(
    state: &mut Books,
    mut matched: LossMatch,
    loss: u64,
) -> Result<(), ProjectionError> {
    use crate::replacement::Shares;
    let c = country_index(matched.country);
    let sale = state.sales.get(&matched.sale).ok_or_else(|| {
        ProjectionError::MissingPrerequisite(format!(
            "LossMatched names {:?}, which is no sale",
            matched.sale
        ))
    })?;
    require(loss > 0, || "LossMatched names no loss".into())?;
    match matched.country {
        TaxCountry::Us => require(
            sale.us_basis.checked_sub(sale.us_proceeds) == Some(loss),
            || {
                format!(
                    "LossMatched states a US loss of {loss} cents; the sale's basis is {} and its proceeds {}",
                    sale.us_basis, sale.us_proceeds
                )
            },
        )?,
        TaxCountry::Canada => require(loss <= sale.ca_basis, || {
            format!(
                "LossMatched states a Canadian loss of {loss} cents, more than the cost {} sold",
                sale.ca_basis
            )
        })?,
    }
    require(sale.loss[c].is_none_or(|stated| stated == loss), || {
        "LossMatched states a different loss for a sale already matched".into()
    })?;
    require(
        matched.shares > 0 && sale.matched[c] + matched.shares <= sale.shares,
        || {
            format!(
                "LossMatched matches {} more shares of a sale of {} with {} matched",
                matched.shares, sale.shares, sale.matched[c]
            )
        },
    )?;
    require(sale.matched[c] == 0 || sale.legacy_matched[c], || {
        "Cannot mix aggregate and owner loss matches".into()
    })?;
    let carried = u64::part_of(loss, sale.matched[c] + matched.shares, sale.shares)
        - u64::part_of(loss, sale.matched[c], sale.shares);
    require(matched.amount == carried, || {
        format!(
            "LossMatched matches {} cents; the loss on those shares is {carried}",
            matched.amount
        )
    })?;
    let tax_year = sale.at.year();
    let book = state.book(&matched.account, "LossMatched")?;
    let index = book.index;
    let slot = book.slot(matched.lot_id).ok_or_else(|| {
        ProjectionError::MissingPrerequisite(format!(
            "LossMatched names lot {:?}, which the account never took in",
            matched.lot_id
        ))
    })?;
    let lot = &book.lots[slot];
    require(lot.used[c] == 0 || lot.legacy_used[c], || {
        "Cannot mix aggregate and owner replacement use".into()
    })?;
    require(c != US || lot.us_parts.is_empty(), || {
        "Aggregate match has no owner tax lot".into()
    })?;
    let free = state
        .proved
        .shares(index, slot)
        .min(lot.shares)
        .saturating_sub(lot.used[c]);
    require(matched.shares <= free, || {
        format!(
            "LossMatched uses {} shares of a lot with {free} free",
            matched.shares
        )
    })?;
    if !matched.denied {
        let key = state.key(c, book, slot);
        let parts = books::divide(&lot.owners, matched.amount);
        let mut deferrals = Vec::new();
        for part in parts.iter().filter(|part| part.shares > 0) {
            let (held, cost) = state.proved.entry(c, part.person, key);
            require(held > 0, || {
                format!(
                    "LossMatched names lot {:?}, which holds no shares",
                    matched.lot_id
                )
            })?;
            require(cost.checked_add(part.shares).is_some(), || {
                "a deferred loss would take the lot past what the books can hold".into()
            })?;
            deferrals.push((part.person, part.shares));
        }
        for (person, amount) in deferrals {
            assert!(
                state.proved.defer(c, person, key, amount),
                "a deferral into a record that holds the shares"
            );
        }
    }
    let book = state.book_mut(&matched.account, "LossMatched")?;
    book.lots[slot].used[c] += matched.shares;
    book.lots[slot].legacy_used[c] = true;
    book.active = true;
    let sale = state.sales.get_mut(&matched.sale).expect("checked sale");
    sale.loss[c] = Some(loss);
    sale.legacy_matched[c] = true;
    sale.matched[c] += matched.shares;
    sale.matched_loss[c] += matched.amount;
    matched.tax_year = tax_year;
    state.matches.push(matched);
    Ok(())
}

/// Sourced position identity, separate from mutable financial holdings. A
/// reconstructed/partially sold lot can retain the same original source row.
pub struct OpeningLotSourcesProjection;

impl Projection for OpeningLotSourcesProjection {
    type State = BTreeMap<(AccountId, domain::id::LotId), crate::events::ReportedLotSource>;
    type Error = ProjectionError;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        if !env.variant.starts_with("TradeEvent::") {
            return Ok(());
        }
        if let TradeEvent::OpeningLotSource {
            account,
            lot_id,
            source,
        } = codec::trade::decode(env).map_err(ProjectionError::Codec)?
        {
            if !source.is_valid()
                || state
                    .get(&(account, lot_id))
                    .is_some_and(|old| old != &source)
            {
                return Err(ProjectionError::MissingPrerequisite(
                    "invalid or conflicting opening source".into(),
                ));
            }
            state.insert((account, lot_id), source);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    // Inline projection unit tests; full worked-example lives in
    // tests/worked_example_account.rs and tests/worked_example_holdings.rs.
    use super::*;
    use crate::codec;
    use domain::account_type::AccountType;
    use domain::currency::USD;
    use domain::id::{EventId, LotId, MemberId};
    use domain::quantity::Quantity;
    use domain::symbol::Symbol;
    use domain::tax_attribution::TaxAttribution;
    use domain::time::{Date, Timestamp};
    use events::{Actor, SystemActor};
    use rust_decimal::Decimal;
    use std::collections::BTreeSet;

    fn ts() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    #[test]
    fn reported_source_roundtrips_without_changing_financial_holdings() {
        let account = AccountId::new();
        let buy = buy_lot_env(account, "VTI", 10, 90);
        let TradeEvent::Buy { lot_id, .. } = codec::trade::decode(&buy).unwrap() else {
            unreachable!()
        };
        let source = crate::events::ReportedLotSource {
            positions_sha256: "a".repeat(64),
            position_row: 2,
            originating_transaction_id: Some("transaction".into()),
            originating_order_id: None,
        };
        let event = TradeEvent::OpeningLotSource {
            account,
            lot_id,
            source: source.clone(),
        };
        let env = trade_env(&event);
        assert_eq!(codec::trade::decode(&env).unwrap(), event);
        let mut holdings = Books::default();
        assert!(HoldingsProjection.apply(&mut holdings, &env).is_err());
        HoldingsProjection
            .apply(
                &mut holdings,
                &open_account_env(account, MemberId::new(), AccountType::Taxable),
            )
            .unwrap();
        HoldingsProjection
            .apply(&mut holdings, &contribute_env(account, 900))
            .unwrap();
        HoldingsProjection.apply(&mut holdings, &buy).unwrap();
        let before = holdings.holdings();
        HoldingsProjection.apply(&mut holdings, &env).unwrap();
        assert_eq!(holdings.holdings(), before);
        let mut sources = BTreeMap::new();
        OpeningLotSourcesProjection
            .apply(&mut sources, &env)
            .unwrap();
        assert_eq!(sources[&(account, lot_id)], source);
        OpeningLotSourcesProjection
            .apply(&mut sources, &env)
            .unwrap();
        let conflicting = TradeEvent::OpeningLotSource {
            account,
            lot_id,
            source: crate::events::ReportedLotSource {
                position_row: 3,
                ..source.clone()
            },
        };
        assert!(
            OpeningLotSourcesProjection
                .apply(&mut sources, &trade_env(&conflicting))
                .is_err()
        );
        assert_eq!(sources[&(account, lot_id)], source);
        let invalid = TradeEvent::OpeningLotSource {
            account,
            lot_id,
            source: crate::events::ReportedLotSource {
                positions_sha256: "not-a-hash".into(),
                ..source
            },
        };
        assert!(
            HoldingsProjection
                .apply(&mut holdings, &trade_env(&invalid))
                .is_err()
        );
    }

    fn account_env(ev: &AccountEvent) -> EventEnvelope {
        codec::account::encode(ev, EventId::new(), ts(), ts(), actor())
    }

    fn trade_env(ev: &TradeEvent) -> EventEnvelope {
        codec::trade::encode(ev, EventId::new(), ts(), ts(), actor())
    }

    fn open_account_env(id: AccountId, owner: MemberId, ty: AccountType) -> EventEnvelope {
        account_env(&AccountEvent::Opened {
            id,
            legal_owners: BTreeSet::from([owner]),
            tax_attribution: TaxAttribution::SoleOwner(owner),
            account_type: ty,
            brokerage: None,
            opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
            currency: domain::currency::CurrencyFacet::Usd,
        })
    }

    fn buy_lot_env(account: AccountId, symbol: &str, qty: i64, basis: i64) -> EventEnvelope {
        trade_env(&TradeEvent::Buy {
            account,
            symbol: Symbol::new(symbol),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::new(qty, 0)),
            unit_cost: Currency::<USD>::new(Decimal::new(basis, 0)),
            ca_cost: units::reference_cad_cost(Currency::new(Decimal::new(qty * basis, 0))),
        })
    }

    fn retitled_env(
        account: AccountId,
        to_owners: BTreeSet<MemberId>,
        to_attribution: TaxAttribution,
    ) -> EventEnvelope {
        account_env(&AccountEvent::Retitled {
            account,
            to_owners,
            to_attribution,
        })
    }

    fn buy_lot_id_env(
        account: AccountId,
        lot_id: LotId,
        symbol: &str,
        qty: i64,
        basis: i64,
    ) -> EventEnvelope {
        trade_env(&TradeEvent::Buy {
            account,
            symbol: Symbol::new(symbol),
            lot_id,
            quantity: Quantity::new(Decimal::new(qty, 0)),
            unit_cost: Currency::<USD>::new(Decimal::new(basis, 0)),
            ca_cost: units::reference_cad_cost(Currency::new(Decimal::new(qty * basis, 0))),
        })
    }

    fn sell_lot_env(account: AccountId, lot_id: LotId, qty: i64, proceeds: i64) -> EventEnvelope {
        trade_env(&TradeEvent::Sell {
            account,
            lot_id,
            quantity: Quantity::new(Decimal::new(qty, 0)),
            unit_proceeds: Currency::<USD>::new(Decimal::new(proceeds, 0)),
        })
    }

    fn withdraw_env(id: AccountId, amount: i64) -> EventEnvelope {
        account_env(&AccountEvent::Withdrew {
            id,
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            target: None,
        })
    }

    fn contribute_env(id: AccountId, amount: i64) -> EventEnvelope {
        account_env(&AccountEvent::Contributed {
            id,
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            source: None,
        })
    }

    #[test]
    fn sell_quantity_exceeding_lot_fails_loud() {
        let a = AccountId::new();
        let owner = MemberId::new();
        let lot = LotId::new();

        let mut holdings = Books::default();
        let proj = HoldingsProjection;
        proj.apply(
            &mut holdings,
            &open_account_env(a, owner, AccountType::Taxable),
        )
        .expect("Opened folds");
        proj.apply(&mut holdings, &contribute_env(a, 20_000))
            .expect("Contributed folds");
        proj.apply(&mut holdings, &buy_lot_id_env(a, lot, "VTI", 100, 200))
            .expect("Buy folds");

        // Oversell: 150 > 100 held. Must reject, not mint cash against
        // negative inventory.
        let err = proj
            .apply(&mut holdings, &sell_lot_env(a, lot, 150, 250))
            .expect_err("oversell rejected");
        assert!(
            matches!(err, ProjectionError::MissingPrerequisite(_)),
            "expected MissingPrerequisite, got {err:?}"
        );

        // State unchanged: lot still holds 100, no proceeds minted.
        let held = holdings.holdings();
        let h = held.per_account.get(&a).expect("holdings exist");
        assert_eq!(h.lots[0].quantity, Quantity::new(Decimal::new(100, 0)));
    }

    #[test]
    fn withdraw_exceeding_balance_fails_loud() {
        let a = AccountId::new();
        let owner = MemberId::new();

        let mut holdings = Books::default();
        let proj = HoldingsProjection;
        proj.apply(
            &mut holdings,
            &open_account_env(a, owner, AccountType::Taxable),
        )
        .expect("Opened folds");
        proj.apply(&mut holdings, &contribute_env(a, 1_000))
            .expect("Contributed folds");

        // Overdraw: 1_500 > 1_000 balance. Must reject, not go negative.
        let err = proj
            .apply(&mut holdings, &withdraw_env(a, 1_500))
            .expect_err("overdraw rejected");
        assert!(
            matches!(err, ProjectionError::MissingPrerequisite(_)),
            "expected MissingPrerequisite, got {err:?}"
        );

        // Balance unchanged.
        let held = holdings.holdings();
        let h = held.per_account.get(&a).expect("holdings exist");
        assert_eq!(h.cash, Currency::<USD>::new(Decimal::new(1_000, 0)));
    }

    #[test]
    fn retitled_changes_owner_and_attribution_lots_unchanged() {
        let a = AccountId::new();
        let alice = MemberId::new();
        let bob = MemberId::new();

        // Account structural state: owners + attribution change.
        let mut accounts: BTreeMap<AccountId, Account> = BTreeMap::new();
        let proj = AccountProjection;
        proj.apply(
            &mut accounts,
            &open_account_env(a, alice, AccountType::Taxable),
        )
        .expect("Opened folds");
        proj.apply(
            &mut accounts,
            &retitled_env(a, BTreeSet::from([bob]), TaxAttribution::SoleOwner(bob)),
        )
        .expect("Retitled folds");

        let acct = accounts.get(&a).expect("account exists");
        assert_eq!(acct.tax_attribution, TaxAttribution::SoleOwner(bob));
        assert_eq!(acct.legal_owners, BTreeSet::from([bob]));

        // Holdings: lots + basis carry over unchanged (rollover at ACB).
        let mut holdings = Books::default();
        let hproj = HoldingsProjection;
        hproj
            .apply(
                &mut holdings,
                &open_account_env(a, alice, AccountType::Taxable),
            )
            .expect("Opened folds into holdings");
        hproj
            .apply(&mut holdings, &contribute_env(a, 20_000))
            .expect("Contributed folds");
        hproj
            .apply(&mut holdings, &buy_lot_env(a, "VTI", 100, 200))
            .expect("Buy folds");
        hproj
            .apply(
                &mut holdings,
                &retitled_env(a, BTreeSet::from([bob]), TaxAttribution::SoleOwner(bob)),
            )
            .expect("Retitled folds into holdings (no-op)");

        let held = holdings.holdings();
        let h = held.per_account.get(&a).expect("holdings exist");
        assert_eq!(h.lots.len(), 1);
        // ADR 0096: rollover at ACB leaves both jurisdictions at the bought
        // basis (no step-up at this projection level).
        assert_eq!(h.lots[0].us_basis, Currency::new(Decimal::new(20_000, 0)));
        assert_eq!(h.lots[0].ca_cost, Currency::new(Decimal::new(2_739_726, 2)));
        assert_eq!(h.lots[0].quantity, Quantity::new(Decimal::new(100, 0)));
    }

    /// Canada pools an owner's identical properties in every account it does
    /// not shelter (ITA s. 47(1)): 100 shares bought at $10 in one taxable
    /// account and 100 at $20 in another are one pool, each lot holding half
    /// of its cost, while 100 bought at $30 in an RRSP keep their own. The US
    /// keeps every lot's basis.
    #[test]
    fn canada_pools_an_owners_fund_across_the_accounts_it_does_not_shelter() {
        let owner = MemberId::new();
        let accounts = [
            (AccountId::new(), AccountType::Taxable, 10),
            (AccountId::new(), AccountType::CaNonRegistered, 20),
            (AccountId::new(), AccountType::Rrsp, 30),
        ];
        let mut books = Books::default();
        for (account, kind, price) in accounts {
            for env in [
                open_account_env(account, owner, kind),
                contribute_env(account, 100 * price),
                buy_lot_env(account, "VTI", 100, price),
            ] {
                HoldingsProjection.apply(&mut books, &env).unwrap();
            }
        }
        let cad = |dollars: i64| units::reference_cad_cost(Currency::new(Decimal::from(dollars)));
        let held = books.holdings();
        let lot = |i: usize| held.per_account[&accounts[i].0].lots[0].clone();
        let pool = cad(1_000).amount() + cad(2_000).amount();
        assert_eq!(lot(0).ca_cost.amount() + lot(1).ca_cost.amount(), pool);
        assert!((lot(0).ca_cost.amount() - lot(1).ca_cost.amount()).abs() <= Decimal::new(1, 2));
        assert_eq!(lot(2).ca_cost, cad(3_000));
        assert_eq!(
            [lot(0).us_basis, lot(1).us_basis, lot(2).us_basis],
            [1_000, 2_000, 3_000].map(|d| Currency::new(Decimal::from(d)))
        );
        let pools = books.canadian_pools();
        assert_eq!(pools.len(), 1);
        let only = pools[&(owner, "VTI".to_owned())];
        assert_eq!(only.shares, Quantity::new(Decimal::from(200)));
        assert_eq!(only.cost.amount(), pool);
    }

    /// A pool is keyed by the property the household names its security: the
    /// same pool under its name. Two securities named one property, a
    /// security named two, or a property named for a security not named are
    /// refused, and change nothing, so one property is always one security.
    #[test]
    fn canadas_pools_are_keyed_by_the_property_the_household_names() {
        let owner = MemberId::new();
        let account = AccountId::new();
        let mut books = Books::default();
        for env in [
            open_account_env(account, owner, AccountType::Taxable),
            contribute_env(account, 3_001),
            buy_lot_env(account, "VTI", 100, 10),
            buy_lot_env(account, "VXUS", 100, 20),
        ] {
            HoldingsProjection.apply(&mut books, &env).unwrap();
        }
        let before = books.canadian_pools();
        let name = |pairs: &[(&str, &str)]| -> BTreeMap<Symbol, String> {
            pairs
                .iter()
                .map(|(s, p)| (Symbol::new(*s), (*p).to_owned()))
                .collect()
        };
        for refused in [
            name(&[("VTI", "us-market"), ("VXUS", "us-market")]),
            name(&[("VTI", "VXUS")]),
            name(&[("VTI", " ")]),
        ] {
            assert!(books.name_properties(&refused).is_err());
            assert_eq!(books.canadian_pools(), before);
        }
        books
            .name_properties(&name(&[("VTI", "us-market")]))
            .unwrap();
        assert!(books.name_properties(&name(&[("VTI", "other")])).is_err());
        let pools = books.canadian_pools();
        assert_eq!(
            pools[&(owner, "us-market".to_owned())],
            before[&(owner, "VTI".to_owned())]
        );
        assert_eq!(
            pools[&(owner, "VXUS".to_owned())],
            before[&(owner, "VXUS".to_owned())]
        );
        assert_eq!(pools.len(), 2);
        // A security taken in later under a declared property's name is not
        // that property.
        let clash = buy_lot_env(account, "us-market", 1, 1);
        assert!(HoldingsProjection.apply(&mut books, &clash).is_err());
    }

    /// A sale at a loss in a taxable account and a purchase of the same fund
    /// a week later, in a second account the owner holds: 100 shares bought
    /// at $10 and sold at $8, then 60 bought at $8. Returns the books, the
    /// sale's envelope id, and the replacement's account and lot.
    fn washed(replacement: AccountType) -> (Books, EventId, AccountId, LotId) {
        let owner = MemberId::new();
        let (sold, bought) = (AccountId::new(), AccountId::new());
        let (first, second) = (LotId::new(), LotId::new());
        let mut books = Books::default();
        let proj = HoldingsProjection;
        for env in [
            open_account_env(sold, owner, AccountType::Taxable),
            open_account_env(bought, owner, replacement),
            contribute_env(sold, 1_000),
            contribute_env(bought, 1_000),
            buy_lot_id_env(sold, first, "VTI", 100, 10),
        ] {
            proj.apply(&mut books, &env).unwrap();
        }
        let sale = sell_lot_env(sold, first, 100, 8);
        proj.apply(&mut books, &sale).unwrap();
        proj.apply(&mut books, &buy_lot_id_env(bought, second, "VTI", 60, 8))
            .unwrap();
        (books, sale.id, bought, second)
    }

    fn matched(
        sale: EventId,
        account: AccountId,
        lot_id: LotId,
        shares: i64,
        cents: u64,
    ) -> TradeEvent {
        TradeEvent::LossMatched {
            sale,
            country: TaxCountry::Us,
            loss_cents: 20_000,
            account,
            lot_id,
            shares: Quantity::new(Decimal::from(shares)),
            amount_cents: cents,
            denied: false,
        }
    }

    /// The match names its sale and its replacement, and runs on the US
    /// records as a deferral: 60 of the 100 shares carry $120 of the $200
    /// loss, which the replacement's basis takes, in the sale's tax year.
    #[test]
    fn a_matched_loss_is_deferred_into_its_replacement() {
        let (mut books, sale, account, lot) = washed(AccountType::Taxable);
        HoldingsProjection
            .apply(
                &mut books,
                &trade_env(&matched(sale, account, lot, 60, 12_000)),
            )
            .unwrap();
        let held = books.holdings();
        assert_eq!(
            held.per_account[&account].lots[0].us_basis,
            Currency::new(Decimal::from(600))
        );
        assert_eq!(books.matches()[0].tax_year, 2026);
        assert_eq!(
            books.sales().next().unwrap().1.matched,
            [60 * units::SHARE_UNITS, 0]
        );
        assert_eq!(books.denied(TaxCountry::Us), 0);
    }

    /// Denied, the loss is realized back and added to no basis: the books
    /// report it denied.
    #[test]
    fn a_denied_loss_adds_to_no_basis() {
        let (mut books, sale, account, lot) = washed(AccountType::TraditionalIra);
        let mut event = matched(sale, account, lot, 60, 12_000);
        if let TradeEvent::LossMatched { denied, .. } = &mut event {
            *denied = true;
        }
        HoldingsProjection
            .apply(&mut books, &trade_env(&event))
            .unwrap();
        assert_eq!(
            books.holdings().per_account[&account].lots[0].us_basis,
            Currency::new(Decimal::from(480))
        );
        assert_eq!(books.denied(TaxCountry::Us), 12_000);
    }

    /// A match that names no sale, states another loss, takes more shares
    /// than were sold or than the lot has free, or claims more or less than
    /// the carried loss on its shares, is refused and changes nothing.
    #[test]
    fn a_match_not_tied_to_its_sale_and_lot_is_refused() {
        let (mut books, sale, account, lot) = washed(AccountType::Taxable);
        let wrong_loss = {
            let mut event = matched(sale, account, lot, 60, 12_000);
            if let TradeEvent::LossMatched { loss_cents, .. } = &mut event {
                *loss_cents = 30_000;
            }
            event
        };
        for event in [
            matched(EventId::new(), account, lot, 60, 12_000),
            wrong_loss,
            matched(sale, account, lot, 61, 12_200),
            matched(sale, account, lot, 60, 12_100),
            matched(sale, account, LotId::new(), 60, 12_000),
        ] {
            assert!(
                HoldingsProjection
                    .apply(&mut books, &trade_env(&event))
                    .is_err()
            );
        }
        assert!(books.matches().is_empty());
        // The same shares cannot replace the loss twice.
        HoldingsProjection
            .apply(
                &mut books,
                &trade_env(&matched(sale, account, lot, 60, 12_000)),
            )
            .unwrap();
        assert!(
            HoldingsProjection
                .apply(&mut books, &trade_env(&matched(sale, account, lot, 1, 200)))
                .is_err()
        );
    }
}
