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
//! does: `Ownership.divide`, `less` and `passShares` divide shares and costs
//! among owners, list for list, with the rounding carried from one owner to
//! the next. A record is kept for quick reading and writing, not as the
//! specification's list: the entry under a lot is found by its account and
//! slot, as an account's blocks are, and only the few entries under pools
//! are a list, replaced as `Record.set` replaces one. The proof relates the
//! two by what each holds under every key.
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
    clippy::manual_unwrap_or_default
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

/// What a dead owner's `shares` of a block, which left their record with
/// `cost`, carry to their successors (`Valued.carry`): that cost, or, where
/// a country's rule gives `reached` of them, some and no more than they hold,
/// their `value`, that value in place of those shares' part of the cost.
fn carry(cost: u64, shares: u64, reached: u64, value: u64) -> u64 {
    if 0 < reached && reached <= shares {
        cost - portion(cost, reached, shares) + value
    } else {
        cost
    }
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

/// `amount` added to what `person` is listed with, or `person` listed with it
/// (`Ownership.addTo`).
fn add_to(mut entries: Vec<Part>, person: usize, amount: u64) -> Vec<Part> {
    let mut i = 0;
    while i < entries.len() {
        if entries[i].person == person {
            entries[i].shares += amount;
            return entries;
        }
        i += 1;
    }
    entries.push(Part {
        person,
        shares: amount,
    });
    entries
}

/// The owners once `died`'s shares pass to `successors`, divided among them
/// by their weights (`Ownership.passShares`).
fn pass_shares(owners: &Vec<Part>, died: usize, successors: &Vec<Part>) -> Vec<Part> {
    let parts = divide(successors, amount_of(died, owners));
    let mut kept = Vec::new();
    let mut i = 0;
    while i < owners.len() {
        if owners[i].person != died {
            kept.push(owners[i]);
        }
        i += 1;
    }
    let mut k = 0;
    while k < parts.len() {
        kept = add_to(kept, parts[k].person, parts[k].shares);
        k += 1;
    }
    kept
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

    /// The account held by `owners`, with their weights, from now on: at a
    /// death, its holding passes. Its cash, blocks and records stay as they
    /// are.
    pub fn retitle(&mut self, account: usize, owners: Vec<Part>) {
        self.accounts[account].owners = owners;
    }

    /// The number of countries.
    pub fn countries(&self) -> usize {
        self.records.len()
    }

    /// The number of accounts opened.
    pub fn accounts(&self) -> usize {
        self.accounts.len()
    }

    /// Whether `country` pools identical properties in `account`.
    pub fn pooled(&self, country: usize, account: usize) -> bool {
        self.accounts[account].pooled[country]
    }

    /// The cash an account holds, in cents.
    pub fn cash(&self, account: usize) -> u64 {
        self.accounts[account].cash
    }

    /// The number of slots an account has: one per block it has taken in.
    pub fn slots(&self, account: usize) -> usize {
        self.accounts[account].lots.len()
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

    /// The shares held in an account's slot: 0 once its block has all gone,
    /// or if the account has no such slot.
    pub fn shares(&self, account: usize, slot: usize) -> u64 {
        match self.held(account, slot) {
            Some(block) => total(&block.owners),
            None => 0,
        }
    }

    /// A person's shares of the block in an account's slot.
    pub fn owner_shares(&self, account: usize, slot: usize, person: usize) -> u64 {
        match self.held(account, slot) {
            Some(block) => amount_of(person, &block.owners),
            None => 0,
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

    /// Move cash from one account to another. Refused if the source does not
    /// hold that much.
    pub fn transfer(&mut self, source: usize, target: usize, amount: u64) -> bool {
        if self.withdraw(source, amount) {
            self.deposit(target, amount);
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

    /// Each owner's shares out of their record in `country` under `from`,
    /// and into it under `to` with the cost they took.
    fn move_all(&mut self, country: usize, from: &Key, to: &Key, owners: &Vec<Part>) {
        let mut i = 0;
        while i < owners.len() {
            let person = owners[i].person;
            let shares = owners[i].shares;
            let cost = self.leave(country, person, from, shares);
            self.enter(country, person, to, shares, cost);
            i += 1;
        }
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

    /// Split `shares` off the block in an account's slot into a block of
    /// their own, in its next slot. In each country each owner's part leaves
    /// the old block's key with its cost and enters the new block's with it.
    /// No cash moves. Refused exactly when a sale of those shares would be.
    pub fn split(&mut self, account: usize, slot: usize, shares: u64) -> bool {
        match self.take_out(account, slot, shares) {
            Some(taken) => {
                let next = self.accounts[account].lots.len();
                let mut country = 0;
                while country < self.records.len() {
                    let from = self.key_of(country, account, slot, taken.security);
                    let to = self.key_of(country, account, next, taken.security);
                    self.move_all(country, &from, &to, &taken.owners);
                    country += 1;
                }
                self.accounts[account].lots.push(Some(taken));
                true
            }
            None => false,
        }
    }

    /// At `died`'s death, their shares of the block in an account's slot pass
    /// to `successors`, each their part. In each country they leave the dead
    /// owner's record with their cost, and each successor's part enters
    /// theirs with its part of what they carry ([`carry`]): that cost, or,
    /// where the country's rule gives `reached[country]` of them, some, their
    /// value `values[country]`, that value for those and the cost for the
    /// rest. A slot that holds no block is left as it is.
    pub fn pass(
        &mut self,
        account: usize,
        slot: usize,
        died: usize,
        successors: &Vec<Part>,
        reached: &Vec<u64>,
        values: &Vec<u64>,
    ) {
        match self.held(account, slot) {
            Some(held) => {
                let security = held.security;
                let acquired = held.acquired;
                let dying = amount_of(died, &held.owners);
                let owners = pass_shares(&held.owners, died, successors);
                self.accounts[account].lots[slot] = Some(Block {
                    security,
                    acquired,
                    owners,
                });
                if 0 < dying {
                    let parts = divide(successors, dying);
                    let mut country = 0;
                    while country < self.records.len() {
                        let key = self.key_of(country, account, slot, security);
                        let cost = self.leave(country, died, &key, dying);
                        let carried = carry(cost, dying, reached[country], values[country]);
                        let costs = divide(&parts, carried);
                        self.enter_all(country, &key, &parts, &costs);
                        country += 1;
                    }
                }
            }
            None => {}
        }
    }

    /// Add `amount` to the cost of `acquirer`'s entry under `key` in
    /// `country`: a loss deferred into a replacement. Refused if the acquirer
    /// holds no shares under the key.
    pub fn defer(&mut self, country: usize, acquirer: usize, key: Key, amount: u64) -> bool {
        if acquirer < self.records[country].len() {
            match get(&self.records[country][acquirer], &key) {
                Some(held) => {
                    let entry = Held {
                        shares: held.shares,
                        cost: held.cost + amount,
                    };
                    replace(&mut self.records[country][acquirer], &key, Some(entry));
                    true
                }
                None => false,
            }
        } else {
            false
        }
    }

    /// Give `shares` of `member`'s entry under `key` in `country` the cost
    /// `value`: they are taken out with their cost and put back at the value,
    /// a step-up or a deemed sale. Returns the cost they had. Refused if no
    /// shares are named, or the entry holds fewer.
    pub fn rebase(
        &mut self,
        country: usize,
        member: usize,
        key: Key,
        shares: u64,
        value: u64,
    ) -> Option<u64> {
        if 0 < shares && member < self.records[country].len() {
            match take(&mut self.records[country][member], &key, shares) {
                Some(cost) => {
                    put(&mut self.records[country][member], &key, shares, value);
                    Some(cost)
                }
                None => None,
            }
        } else {
            None
        }
    }
}

/// Debit one owner's foreign currency record in cents. The basis is in the
/// country's currency, the units and spend in the foreign currency. Returns
/// remaining units, remaining basis and the basis taken, rounded down as for
/// shares. The last debit takes every remaining cent of basis. A zero or
/// excessive debit is refused.
pub fn foreign_debit(units: u64, basis: u64, spend: u64) -> Option<(u64, u64, u64)> {
    if 0 < spend && spend <= units {
        let taken = portion(basis, spend, units);
        Some((units - spend, basis - taken, taken))
    } else {
        None
    }
}

/// One cash purse and its owner's foreign-currency record. In a pooled
/// record, the units and basis can also cover other accounts of that owner.
#[derive(Clone, Copy, Debug)]
pub struct CurrencyPosition {
    pub balance: u64,
    pub units: u64,
    pub basis: u64,
}

/// The two positions after settlement, and the gain in the bought currency.
pub struct CurrencyExchange {
    pub source: CurrencyPosition,
    pub target: CurrencyPosition,
    pub basis_sold: u64,
    pub gain: i128,
}

/// Floor the proceeds of a positive quote, when they fit in whole cents.
pub fn exchange_proceeds(sold: u64, numerator: u64, denominator: u64) -> Option<u64> {
    if numerator == 0 || denominator == 0 {
        return None;
    }
    let proceeds = sold as u128 * numerator as u128 / denominator as u128;
    if proceeds > u64::MAX as u128 {
        return None;
    }
    Some(proceeds as u64)
}

/// Settle a two-currency exchange at its whole-cent consideration. The
/// source balance constrains the sale even if the owner's pool holds more.
/// The purchased units enter their foreign record at the amount sold.
/// Failure returns no positions to post.
pub fn exchange_currency(
    source: CurrencyPosition,
    target: CurrencyPosition,
    same_owner: bool,
    sold: u64,
    bought: u64,
) -> Option<CurrencyExchange> {
    if !same_owner || sold > source.balance || bought == 0 {
        return None;
    }
    #[expect(
        clippy::question_mark,
        reason = "The pinned Aeneas translation of ? introduces an axiom for Option::branch"
    )]
    let Some((source_units, source_basis, basis_sold)) =
        foreign_debit(source.units, source.basis, sold)
    else {
        return None;
    };
    let (Some(balance), Some(units), Some(basis)) = (
        target.balance.checked_add(bought),
        target.units.checked_add(bought),
        target.basis.checked_add(sold),
    ) else {
        return None;
    };
    Some(CurrencyExchange {
        source: CurrencyPosition {
            balance: source.balance - sold,
            units: source_units,
            basis: source_basis,
        },
        target: CurrencyPosition {
            balance,
            units,
            basis,
        },
        basis_sold,
        gain: bought as i128 - basis_sold as i128,
    })
}

impl Books {
    /// Sell a lot and transfer exactly its proceeds to an external cash
    /// budget. A refused sale leaves every account unchanged.
    #[inline]
    pub fn sell_and_sweep(
        &mut self,
        account: usize,
        slot: usize,
        shares: u64,
        proceeds: u64,
    ) -> Option<Sale> {
        let sale = self.sell(account, slot, shares, proceeds);
        if sale.is_some() {
            assert!(self.withdraw(account, proceeds));
        }
        sale
    }
}

pub mod basket;
pub mod broker_cash;
pub mod rounding;
