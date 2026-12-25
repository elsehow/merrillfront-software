//! The household of `Merrillfront/Program`, in whole numbers. Every function
//! here is one of those pages', by the same name, and `Merrillfront/Program/Proof`
//! proves that whatever it returns is what the page says. It may refuse.
//!
//! A page's household is its history. This one keeps what the history comes to:
//! what is owned, what is left of each purchase, each person's Canadian pools,
//! and what the law reads of each year.
//!
//! People, accounts and assets are places in lists. Money is cents. A price is
//! `SCALE`ths of a US cent for one of an asset.

// Written for Charon and Aeneas to translate: plain `match`es and `while` loops.
#![allow(
    clippy::ptr_arg,
    clippy::manual_div_ceil,
    clippy::manual_checked_ops,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::mem_replace_with_default,
    clippy::vec_init_then_push,
    clippy::manual_is_multiple_of
)]

mod act;
pub mod figures;
pub mod law;
pub mod rule;

pub use act::*;

use taxes::returns::Carry;
use taxes::{loss, signed, sub, Date, Item, Payment, Status, Wrapper};

pub const SCALE: u128 = 1_000_000_000_000;

pub type Person = usize;
pub type Account = usize;
pub type Asset = usize;
/// Months since the year 0.
pub type Month = u32;

/// The page's `Asset.dollar`. Its `Asset.other n` is `n + 1`.
pub const DOLLAR: Asset = 0;
pub const LOONIE: Asset = 1;

/// What one of each asset costs, and what it fetches, which is no more. A
/// dollar's price is `SCALE`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Market {
    pub buy: Vec<u128>,
    pub sell: Vec<u128>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Country {
    Us,
    Canada,
}

/// What an event was. `Sell` names the purchase it sells, by the purchase's
/// place in the history.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    Received(Item, Person),
    Withheld(Country, u32, Person),
    Premiums(u32, Person),
    Tax(Country, u32),
    Buy,
    /// Bought before the history begins: what it cost, in each country's cents.
    Had(u128, u128),
    Sell(usize),
    /// Money, between accounts.
    Move,
    Gave,
    Died(Person),
    Other(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Change {
    pub account: Account,
    pub asset: Asset,
    pub amount: i128,
}

/// What a month brings: its prices, and what happens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arrival {
    pub market: Market,
    pub events: Vec<(Word, Vec<Change>)>,
}

/// What is due so far under a word. Below zero, it is due to the household.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bill {
    pub word: Word,
    pub asset: Asset,
    pub amount: i128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Trade {
    pub word: Word,
    pub payer: Account,
    pub give: Asset,
    pub given: u128,
    pub into: Account,
    pub take: Asset,
    pub taken: u128,
}

/// What a household does: its trades; what it spends, first things first, and
/// from which account; and anything else it decides.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decision {
    pub trades: Vec<Trade>,
    pub payer: Account,
    pub spends: Vec<(Word, Asset, u128)>,
    pub notes: Vec<Word>,
}

/// What is left of a purchase (`Lot`): its place in the history, the shares
/// bought and those left, and what all it bought cost the owner for the US.
/// When an owner dies, that is their worth that day, and it is held long
/// enough (`Facts.basis`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lot {
    pub purchase: usize,
    pub account: Account,
    pub asset: Asset,
    pub bought: u128,
    pub left: u128,
    pub cost: u128,
    pub month: Month,
    pub inherited: bool,
}

/// A person's shares of an asset in accounts Canada taxes, and their one
/// Canadian cost (`Facts.pools`). Money is in no pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool {
    pub shares: u128,
    pub cost: u128,
}

/// A sale (`Facts.Sale`), its gain in each country as if all of it counted, and
/// how many of the same shares were bought within a month of it
/// (`Facts.replaced`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sale {
    pub who: Person,
    pub month: Month,
    pub purchase: usize,
    pub asset: Asset,
    pub shares: u128,
    pub account: Account,
    pub long: bool,
    pub us: i128,
    pub canada: i128,
    pub replaced: u128,
}

/// What counts of a sale's gain in one country (`Facts.sales`): no loss on the
/// shares that were replaced.
pub fn counted(s: &Sale, gain: i128) -> i128 {
    if gain < 0 {
        0 - signed(loss(gain) * sub(s.shares, s.replaced) / s.shares)
    } else {
        gain
    }
}

/// What the law reads of a year. `held` is income tax held back in US cents,
/// by country and person, and `premiums` CPP and EI, by person. `paid` is what
/// has been paid of each country's tax, in its money.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Year {
    pub payments: Vec<Payment>,
    pub sales: Vec<Sale>,
    pub held: [Vec<u128>; 2],
    pub premiums: Vec<u128>,
    pub paid: [i128; 2],
    /// The instalments so far toward each country's tax, in its money, in the
    /// month of one, figured as the month began.
    pub asked: [Option<i128>; 2],
    /// `Market::sell` when something last happened in the year.
    pub prices: Option<Vec<u128>>,
    /// Once nothing can change it, from the February after: what follows from
    /// the year's returns.
    pub closed: Option<Closed>,
}

/// A finished year: each country's tax, what the next year's instalments are
/// figured on, in US cents, what each person carries out of it, and the
/// investment in each account's contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Closed {
    pub tax: [i128; 2],
    pub base: [u128; 2],
    pub carried: Vec<Carry>,
    pub investment: Vec<u128>,
}

/// **A household**, this month.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Household {
    pub month: Month,
    pub market: Market,
    /// How long the history is.
    pub events: usize,
    /// By account and asset.
    pub owns: Vec<Vec<u128>>,
    /// Those with shares left, in the order they were bought.
    pub lots: Vec<Lot>,
    /// Whose each account is now, and when each person died.
    pub owner: Vec<Person>,
    pub died: Vec<Option<Month>>,
    /// By person and asset.
    pub pools: Vec<Vec<Pool>>,
    /// By asset, the shares bought this month, and last month.
    pub bought: Vec<u128>,
    pub bought_last: Vec<u128>,
    /// From `Facts::first` to this one.
    pub years: Vec<Year>,
}

/// What the law is told besides the history (`Facts`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Facts {
    pub born: Vec<Date>,
    pub status: Vec<Status>,
    pub spouse: Vec<Option<Person>>,
    pub joint: bool,
    pub wrapper: Vec<Wrapper>,
    pub first: u32,
    /// What each person carries into the first year, the investment in each
    /// account's contract then, in US cents, and what its instalments are
    /// figured on.
    pub before: Vec<Carry>,
    pub investment: Vec<u128>,
    pub last_year: [u128; 2],
}
