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

use taxes::returns::Carry;
use taxes::{Item, Payment, Wrapper};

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
    Tax(Country, u32),
    Buy,
    Sell(usize),
    Move,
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

/// A person's shares of an asset in ordinary accounts, and their one Canadian
/// cost (`Facts.pools`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool {
    pub shares: u128,
    pub cost: u128,
}

/// A sale (`Facts.Sale`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sale {
    pub who: Person,
    pub month: Month,
    pub account: Account,
    pub long: bool,
    pub us: i128,
    pub canada: i128,
}

/// What the law reads of a year. `held` is US cents, by country and person.
/// `paid` is what has been paid of each country's tax, in its money.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Year {
    pub payments: Vec<Payment>,
    pub sales: Vec<Sale>,
    pub held: [Vec<u128>; 2],
    pub paid: [i128; 2],
    /// Once the year is over: what follows from its returns.
    pub closed: Option<Closed>,
}

/// A finished year: each country's tax, what the next year's instalments are
/// figured on, in US cents, and what each person carries out of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Closed {
    pub tax: [i128; 2],
    pub base: [u128; 2],
    pub carried: Vec<Carry>,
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
    /// Whose each account is now, and who has died.
    pub owner: Vec<Person>,
    pub died: Vec<bool>,
    /// By person and asset.
    pub pools: Vec<Vec<Pool>>,
    /// From `Facts::first` to this one.
    pub years: Vec<Year>,
}

/// What the law is told besides the history (`Facts`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Facts {
    pub wrapper: Vec<Wrapper>,
    pub spouse: Vec<Option<Person>>,
    pub first: u32,
    /// What each person carries into the first year.
    pub before: Vec<Carry>,
}
