//! The household's books, written to meet the specification in
//! `../Merrillfront/Core/Books/Spec.lean`: its holdings, once, and each
//! country's record of each member, agreeing by construction.
//!
//! An account is the index `open_account` gave it, a country is an index
//! below the number `Books::new` was given, and a person and a security are
//! any index the caller chooses. An account holds cash, in cents, and one slot
//! per block of shares it has taken in, in the order it took them in, holding
//! what is left of that block, each owner's part of it, or nothing once it has
//! all gone. A member's record in a country holds, for each key under which
//! they hold shares, those shares and their cost: one lot of the holdings, or
//! one security's pool in the accounts that country pools.
//!
//! Each function follows the specification's definition of the same name, so
//! that the proof can say the translated Rust computes what the specification
//! does: `Ownership.divide` and `less` divide shares and costs among owners,
//! list for list, with the rounding carried from one owner to the next. A
//! record is kept for quick reading and writing, not as the specification's
//! list: the entry under a lot is found by its account and slot, as an
//! account's blocks are, and only the few entries under pools are a list,
//! replaced as `Record.set` replaces one. The proof relates the two by what
//! each holds under every key.
//!
//! Every operation changes the books in place. One that is refused returns
//! `false` or `None` and leaves the books exactly as they were.
//!
//! Amounts are `u64`, and an operation that would take one past `u64::MAX`
//! panics. `../Merrillfront/Core/Books/Contract.lean` says when none does;
//! check that before calling.

// Written for Charon and Aeneas to translate: plain `match`es and `&Vec`
// arguments, where idiomatic Rust would use `Option::map`, `if let` and slices.
#![allow(
    clippy::ptr_arg,
    clippy::manual_map,
    clippy::single_match,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::question_mark,
    clippy::large_enum_variant,
    clippy::manual_abs_diff,
    clippy::manual_is_multiple_of
)]

/// A person's part of something: their shares of a block, their weight in an
/// account, or their part of an amount.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    pub person: usize,
    pub shares: u64,
}

/// What a record keeps a cost for: one lot of the holdings, named by its
/// account and slot, or one security's pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key {
    Lot(usize, usize),
    Pool(usize),
}

/// The shares a record holds under a key, and their cost in cents. Never
/// with no shares.
#[derive(Clone, Copy, Debug)]
struct Held {
    shares: u64,
    cost: u64,
}

/// An entry under a pool key.
#[derive(Clone, Copy, Debug)]
struct Entry {
    key: Key,
    shares: u64,
    cost: u64,
}

/// A taxpayer's record in one country: what it holds under each lot, by the
/// lot's account and then its slot, nothing past the end; and its entries
/// under pool keys, each key once.
#[derive(Clone, Debug)]
struct Record {
    lots: Vec<Vec<Option<Held>>>,
    pools: Vec<Entry>,
}

/// Some shares of one security acquired together on one day, and each
/// owner's part of them.
#[derive(Clone, Debug)]
struct Block {
    security: usize,
    /// The day it was acquired, counted from 1 January of year 0.
    acquired: u64,
    owners: Vec<Part>,
}

/// An account: whether each country pools identical properties in it, its
/// owners and their weights, its cash and its slots.
#[derive(Clone, Debug)]
struct Account {
    pooled: Vec<bool>,
    owners: Vec<Part>,
    cash: u64,
    lots: Vec<Option<Block>>,
}

#[derive(Clone, Debug)]
pub struct Books {
    accounts: Vec<Account>,
    /// For each country, each person's record, by person; a person past the
    /// end holds nothing.
    records: Vec<Vec<Record>>,
}

/// What a sale did to each owner: their part of the proceeds, and, for each
/// country, the cost their record gave up.
pub struct Sale {
    pub proceeds: Vec<Part>,
    pub costs: Vec<Vec<Part>>,
}

/// All the weights together (`Ownership.total`).
fn total(owners: &Vec<Part>) -> u64 {
    let mut sum = 0;
    let mut i = 0;
    while i < owners.len() {
        sum += owners[i].shares;
        i += 1;
    }
    sum
}

/// What `owners` lists against `person` (`Ownership.amountOf`).
pub fn amount_of(person: usize, owners: &Vec<Part>) -> u64 {
    let mut sum = 0;
    let mut i = 0;
    while i < owners.len() {
        if owners[i].person == person {
            sum += owners[i].shares;
        }
        i += 1;
    }
    sum
}

/// `amount` times `upto` over `total`, rounded down. The product of two
/// `u64`s always fits in a `u128`.
fn portion(amount: u64, upto: u64, total: u64) -> u64 {
    if total != 0 {
        if upto == total {
            return amount;
        }
        if upto == 0 {
            return 0;
        }
    }
    (amount as u128 * upto as u128 / total as u128) as u64
}

/// `amount` divided among `owners` by their weights, each with their part
/// (`Ownership.divide`): each gets the amount up to the end of their weight,
/// rounded down, less the amount up to its start, rounded down. The weights
/// must add up to more than none and no more than a `u64` holds.
pub fn divide(owners: &Vec<Part>, amount: u64) -> Vec<Part> {
    let all = total(owners);
    let mut parts = Vec::with_capacity(owners.len());
    let mut before = 0;
    let mut i = 0;
    while i < owners.len() {
        let end = before + owners[i].shares;
        let part = portion(amount, end, all) - portion(amount, before, all);
        parts.push(Part {
            person: owners[i].person,
            shares: part,
        });
        before = end;
        i += 1;
    }
    parts
}

/// What is left of `owners` once `amount` is taken out of them, each giving
/// their part (`Ownership.less`): none if that is all of them.
fn less(owners: &Vec<Part>, amount: u64) -> Option<Vec<Part>> {
    if amount < total(owners) {
        let parts = divide(owners, amount);
        let mut left = Vec::with_capacity(owners.len());
        let mut i = 0;
        while i < owners.len() {
            left.push(Part {
                person: owners[i].person,
                shares: owners[i].shares - parts[i].shares,
            });
            i += 1;
        }
        Some(left)
    } else {
        None
    }
}

fn same_key(a: &Key, b: &Key) -> bool {
    match a {
        Key::Lot(account, slot) => match b {
            Key::Lot(account2, slot2) => *account == *account2 && *slot == *slot2,
            Key::Pool(_) => false,
        },
        Key::Pool(security) => match b {
            Key::Lot(_, _) => false,
            Key::Pool(security2) => *security == *security2,
        },
    }
}

/// The entry under a pool key in a list of them, if there is one
/// (`Record.find`).
fn find(entries: &Vec<Entry>, key: &Key) -> Option<Entry> {
    let mut i = 0;
    while i < entries.len() {
        if same_key(&entries[i].key, key) {
            return Some(entries[i]);
        }
        i += 1;
    }
    None
}

/// A list of entries under pool keys with the entry under `key` replaced by
/// `slot` (`Record.set`): every other entry in order, then the new one.
fn set(entries: &Vec<Entry>, key: &Key, slot: Option<Entry>) -> Vec<Entry> {
    let mut kept = Vec::with_capacity(entries.len());
    let mut i = 0;
    while i < entries.len() {
        if !same_key(&entries[i].key, key) {
            kept.push(entries[i]);
        }
        i += 1;
    }
    match slot {
        Some(entry) => kept.push(entry),
        None => {}
    }
    kept
}

/// A record that holds nothing (`Record.empty`).
fn empty() -> Record {
    Record {
        lots: Vec::new(),
        pools: Vec::new(),
    }
}

/// What a record holds under `key`, if anything (`Record.get`).
fn get(record: &Record, key: &Key) -> Option<Held> {
    match key {
        Key::Lot(account, slot) => {
            if *account < record.lots.len() {
                if *slot < record.lots[*account].len() {
                    record.lots[*account][*slot]
                } else {
                    None
                }
            } else {
                None
            }
        }
        Key::Pool(_) => match find(&record.pools, key) {
            Some(entry) => Some(Held {
                shares: entry.shares,
                cost: entry.cost,
            }),
            None => None,
        },
    }
}

/// Replace what a record holds under `key` by `slot` (`Record.set`).
fn replace(record: &mut Record, key: &Key, slot: Option<Held>) {
    match key {
        Key::Lot(account, s) => {
            while record.lots.len() <= *account {
                record.lots.push(Vec::new());
            }
            while record.lots[*account].len() <= *s {
                record.lots[*account].push(None);
            }
            record.lots[*account][*s] = slot;
        }
        Key::Pool(_) => {
            let entry = match slot {
                Some(held) => Some(Entry {
                    key: *key,
                    shares: held.shares,
                    cost: held.cost,
                }),
                None => None,
            };
            record.pools = set(&record.pools, key, entry);
        }
    }
}

/// Take `shares` out of the entry under `key`, with their proportion of its
/// cost, rounded down (`Record.take`). Gives the cost taken. Refused, leaving
/// the record as it was, if there is no entry, no shares are taken, or it
/// holds fewer.
fn take(record: &mut Record, key: &Key, shares: u64) -> Option<u64> {
    match get(record, key) {
        Some(held) => {
            if 0 < shares && shares <= held.shares {
                let cost = portion(held.cost, shares, held.shares);
                let left = if shares < held.shares {
                    Some(Held {
                        shares: held.shares - shares,
                        cost: held.cost - cost,
                    })
                } else {
                    None
                };
                replace(record, key, left);
                Some(cost)
            } else {
                None
            }
        }
        None => None,
    }
}

/// Put `shares`, with their `cost`, into the entry under `key`: added to what
/// it holds, or a new entry (`Record.put`).
fn put(record: &mut Record, key: &Key, shares: u64, cost: u64) {
    let held = match get(record, key) {
        Some(held) => Held {
            shares: held.shares + shares,
            cost: held.cost + cost,
        },
        None => Held { shares, cost },
    };
    replace(record, key, Some(held));
}

impl Books {
    /// Books of `countries` countries with no accounts and empty records.
    pub fn new(countries: usize) -> Books {
        let mut records = Vec::new();
        let mut country = 0;
        while country < countries {
            records.push(Vec::new());
            country += 1;
        }
        Books {
            accounts: Vec::new(),
            records,
        }
    }

    /// Open an account with no cash and no blocks, held by `owners` with
    /// their weights, pooled in each country as `pooled` says. Returns its
    /// index, which is the number of accounts opened before it.
    pub fn open_account(&mut self, pooled: Vec<bool>, owners: Vec<Part>) -> usize {
        let account = self.accounts.len();
        self.accounts.push(Account {
            pooled,
            owners,
            cash: 0,
            lots: Vec::new(),
        });
        account
    }

    /// The number of countries.
    pub fn countries(&self) -> usize {
        self.records.len()
    }

    /// Whether `country` pools identical properties in `account`.
    pub fn pooled(&self, country: usize, account: usize) -> bool {
        self.accounts[account].pooled[country]
    }

    /// The cash an account holds, in cents.
    pub fn cash(&self, account: usize) -> u64 {
        self.accounts[account].cash
    }

    /// The block held in an account's slot, if there is one.
    fn held(&self, account: usize, slot: usize) -> Option<&Block> {
        let lots = &self.accounts[account].lots;
        if slot < lots.len() {
            match &lots[slot] {
                Some(block) => Some(block),
                None => None,
            }
        } else {
            None
        }
    }

    /// The shares and their cost that `person`'s record in `country` holds
    /// under `key`: none if it holds none.
    pub fn entry(&self, country: usize, person: usize, key: Key) -> (u64, u64) {
        if person < self.records[country].len() {
            match get(&self.records[country][person], &key) {
                Some(held) => (held.shares, held.cost),
                None => (0, 0),
            }
        } else {
            (0, 0)
        }
    }

    /// The key under which `country` keeps the cost of the shares of
    /// `security` in an account's slot (`Key.of`).
    fn key_of(&self, country: usize, account: usize, slot: usize, security: usize) -> Key {
        if self.accounts[account].pooled[country] {
            Key::Pool(security)
        } else {
            Key::Lot(account, slot)
        }
    }

    /// Add cash from outside the household to one account.
    pub fn deposit(&mut self, account: usize, amount: u64) {
        self.accounts[account].cash += amount;
    }

    /// Take cash out of the household from one account. Refused if the
    /// account does not hold that much.
    pub fn withdraw(&mut self, account: usize, amount: u64) -> bool {
        if amount <= self.accounts[account].cash {
            self.accounts[account].cash -= amount;
            true
        } else {
            false
        }
    }

    /// Take `shares` out of `person`'s record in `country` under `key`:
    /// the cost they take, or nothing if the record does not hold them
    /// (`Books.leave`).
    fn leave(&mut self, country: usize, person: usize, key: &Key, shares: u64) -> u64 {
        if person < self.records[country].len() {
            match take(&mut self.records[country][person], key, shares) {
                Some(cost) => cost,
                None => 0,
            }
        } else {
            0
        }
    }

    /// Put `shares`, with their `cost`, into `person`'s record in `country`
    /// under `key`; nothing if there are no shares (`Books.enter`).
    fn enter(&mut self, country: usize, person: usize, key: &Key, shares: u64, cost: u64) {
        if 0 < shares {
            while self.records[country].len() <= person {
                self.records[country].push(empty());
            }
            put(&mut self.records[country][person], key, shares, cost);
        }
    }

    /// Each owner's shares, with their cost, into their record in `country`
    /// under `key`.
    fn enter_all(&mut self, country: usize, key: &Key, owners: &Vec<Part>, costs: &Vec<Part>) {
        let mut i = 0;
        while i < owners.len() {
            self.enter(
                country,
                owners[i].person,
                key,
                owners[i].shares,
                costs[i].shares,
            );
            i += 1;
        }
    }

    /// Each owner's shares out of their record in `country` under `key`.
    /// Gives each owner's cost given up.
    fn leave_all(&mut self, country: usize, key: &Key, owners: &Vec<Part>) -> Vec<Part> {
        let mut costs = Vec::new();
        let mut i = 0;
        while i < owners.len() {
            let cost = self.leave(country, owners[i].person, key, owners[i].shares);
            costs.push(Part {
                person: owners[i].person,
                shares: cost,
            });
            i += 1;
        }
        costs
    }

    /// Acquire `shares` of `security` on day `acquired` into the account's
    /// next slot, paying `paid` from its cash: a purchase pays its cost, a
    /// receipt nothing. Each owner takes their part of the shares, by the
    /// account's weights, and in each country their part enters their record
    /// at their part of `costs[country]`, divided by the shares each takes.
    /// Refused if there are no shares, or the account does not hold the cash.
    pub fn acquire(
        &mut self,
        account: usize,
        security: usize,
        acquired: u64,
        shares: u64,
        paid: u64,
        costs: &Vec<u64>,
    ) -> bool {
        if 0 < shares && paid <= self.accounts[account].cash {
            self.accounts[account].cash -= paid;
            let owners = divide(&self.accounts[account].owners, shares);
            let slot = self.accounts[account].lots.len();
            let mut country = 0;
            while country < self.records.len() {
                let key = self.key_of(country, account, slot, security);
                let parts = divide(&owners, costs[country]);
                self.enter_all(country, &key, &owners, &parts);
                country += 1;
            }
            self.accounts[account].lots.push(Some(Block {
                security,
                acquired,
                owners,
            }));
            true
        } else {
            false
        }
    }

    /// Take `shares` out of the block in an account's slot, each owner giving
    /// their part, leaving what is left of it in the slot. Returns the shares
    /// taken, as a block. Refused if the slot holds no block, no shares are
    /// taken, or the block holds fewer (`Holdings.takeOut`).
    fn take_out(&mut self, account: usize, slot: usize, shares: u64) -> Option<Block> {
        match self.held(account, slot) {
            Some(held) => {
                if 0 < shares && shares <= total(&held.owners) {
                    let security = held.security;
                    let acquired = held.acquired;
                    let taken = divide(&held.owners, shares);
                    let left = match less(&held.owners, shares) {
                        Some(owners) => Some(Block {
                            security,
                            acquired,
                            owners,
                        }),
                        None => None,
                    };
                    self.accounts[account].lots[slot] = left;
                    Some(Block {
                        security,
                        acquired,
                        owners: taken,
                    })
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// Sell `shares` out of the block in an account's slot for `proceeds`,
    /// which go to its cash. Each owner gives their part of the shares, and
    /// in each country their part leaves their record with its cost. Returns
    /// each owner's part of the proceeds, divided by the shares each sold,
    /// and the cost each gave up in each country. Refused if the slot holds
    /// no block, no shares are sold, or the block holds fewer.
    pub fn sell(
        &mut self,
        account: usize,
        slot: usize,
        shares: u64,
        proceeds: u64,
    ) -> Option<Sale> {
        match self.take_out(account, slot, shares) {
            Some(taken) => {
                self.accounts[account].cash += proceeds;
                let mut costs = Vec::new();
                let mut country = 0;
                while country < self.records.len() {
                    let key = self.key_of(country, account, slot, taken.security);
                    let given = self.leave_all(country, &key, &taken.owners);
                    costs.push(given);
                    country += 1;
                }
                Some(Sale {
                    proceeds: divide(&taken.owners, proceeds),
                    costs,
                })
            }
            None => None,
        }
    }
}

pub mod answer;
pub mod basket;
pub mod broker_cash;
pub mod choice;
pub mod companies;
pub mod decide;
pub mod postings;
pub mod rounding;
