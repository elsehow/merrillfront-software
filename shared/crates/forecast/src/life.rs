//! A household as a forecast follows it: itself, and what is true of it.

use crate::input::{self, Map};
use household::figures::{CANADIAN_PRICES, US_PRICES};
use household::{Arrival, DOLLAR, Facts, Household, LOONIE, Market, SCALE, Trade, Word, arrive};
use std::collections::{BTreeMap, HashSet};

/// Of the price of one: the unit of every return, share and chance.
pub const BILLION: u128 = 1_000_000_000;

/// The request's names. A thing's place in its list is its number.
pub struct Names {
    pub people: Vec<String>,
    /// People first.
    pub states: Vec<String>,
    pub accounts: Vec<String>,
    pub assets: Vec<String>,
}

impl Names {
    /// A trade, as a request's history tells it.
    pub fn event(&self, t: &Trade) -> input::Event {
        let change = |a: usize, x: usize, n: i128| {
            let n = n.try_into().expect("more than a history can tell");
            (self.accounts[a].clone(), self.assets[x].clone(), n)
        };
        input::Event {
            what: match t.word {
                Word::Buy => input::Word::Buy,
                Word::Sell(purchase) => input::Word::Sell(purchase),
                Word::Move => input::Word::Move,
                _ => input::Word::Other,
            },
            changes: vec![
                change(t.payer, t.give, -(t.given as i128)),
                change(t.into, t.take, t.taken as i128),
            ],
        }
    }
}

pub fn place(names: &[String], name: &str) -> Result<usize, String> {
    let place = names.iter().position(|n| n == name);
    place.ok_or_else(|| format!("nothing here is called {name:?}: {names:?}"))
}

/// A value for each of the names, and for nothing else.
pub fn each<'a, T>(names: &[String], stated: &'a Map<T>, what: &str) -> Result<Vec<&'a T>, String> {
    if let Some(extra) = stated.keys().find(|k| !names.contains(k)) {
        return Err(format!(
            "{what} of {extra:?}, which is not one of {names:?}"
        ));
    }
    let of = |n: &String| stated.get(n).ok_or(format!("no {what} of {n:?}"));
    names.iter().map(of).collect()
}

pub fn once<T: std::hash::Hash + Eq>(mut all: impl Iterator<Item = T>) -> bool {
    let mut seen = HashSet::new();
    all.all(|x| seen.insert(x))
}

/// What is true of a household, since when, and for how many months in all.
/// It is what the words of its history say: a forecast's `Word::Other` tells
/// that a state became true or false.
#[derive(Clone)]
pub struct States {
    pub on: Vec<bool>,
    pub changed: Vec<u32>,
    pub months: Vec<u32>,
    /// Every change so far: the month, the state and what it became.
    pub log: Vec<(u32, usize, bool)>,
}

pub type When = Vec<(usize, bool)>;

pub fn when(w: &input::When, names: &Names) -> Result<When, String> {
    let one = |(s, on): (&String, &bool)| Ok((place(&names.states, s)?, *on));
    w.iter().map(one).collect()
}

impl States {
    pub fn hold(&self, when: &When) -> bool {
        when.iter().all(|(s, on)| self.on[*s] == *on)
    }
}

/// So much from each month on, the first one no later than `start`.
pub fn steps<M: Copy + Into<u32>, N: Copy>(
    named: &BTreeMap<M, N>,
    start: u32,
) -> Result<Vec<(u32, N)>, String> {
    let steps: Vec<_> = named.iter().map(|(m, n)| ((*m).into(), *n)).collect();
    match steps.first() {
        Some((m, _)) if *m <= start => Ok(steps),
        _ => Err("a schedule that does not say how much from its first month".into()),
    }
}

pub fn step<N: Copy>(steps: &[(u32, N)], month: u32) -> N {
    steps[steps.partition_point(|(m, _)| *m <= month) - 1].1
}

/// `input::Schedule`.
pub struct Schedule {
    since: Option<usize>,
    steps: Vec<(u32, u64)>,
}

impl Schedule {
    pub fn read(s: &input::Schedule, names: &Names, today: u32) -> Result<Self, String> {
        let (since, steps) = match s {
            input::Schedule::From(named) => (None, steps(named, today)?),
            input::Schedule::Since(state, named) => {
                (Some(place(&names.states, state)?), steps(named, 0)?)
            }
        };
        Ok(Self { since, steps })
    }

    pub fn at(&self, states: &States, month: u32) -> u64 {
        let count = self.since.map_or(month, |s| month - states.changed[s]);
        step(&self.steps, count)
    }

    pub fn most(&self) -> u64 {
        self.steps.iter().map(|(_, n)| *n).max().unwrap_or(0)
    }
}

/// `a * b / c`, to the nearest whole.
pub fn nearest(a: i128, b: u128, c: u128) -> i128 {
    let (b, c) = (b as i128, c as i128);
    (2 * a * b + c).div_euclid(2 * c)
}

/// What living costs, in a country's own money.
pub fn level(market: &Market, money: usize) -> u128 {
    let basket = [US_PRICES, CANADIAN_PRICES][money];
    market.sell[basket] * SCALE / market.sell[money]
}

/// An amount of a country's money (`input::Amount`), in cents.
pub struct Amount {
    pub money: usize,
    /// If it grows with prices, what living costs today.
    real: Option<u128>,
    monthly: Schedule,
}

pub fn money(m: input::Money) -> usize {
    match m {
        input::Money::Usd => DOLLAR,
        input::Money::Cad => LOONIE,
    }
}

impl Amount {
    pub fn read(a: &input::Amount, names: &Names, today: &Household) -> Result<Self, String> {
        let money = money(a.money);
        Ok(Self {
            money,
            real: a.real.then(|| level(&today.market, money)),
            monthly: Schedule::read(&a.monthly, names, today.month)?,
        })
    }

    pub fn at(&self, states: &States, month: u32, market: &Market) -> u128 {
        let n = self.monthly.at(states, month);
        match self.real {
            Some(today) => nearest(n.into(), level(market, self.money), today) as u128,
            None => n.into(),
        }
    }

    pub fn in_us_cents(&self, states: &States, h: &Household) -> u128 {
        self.at(states, h.month, &h.market) * h.market.sell[self.money] / SCALE
    }
}

/// A state becomes `to` (`input::Switch`), on what `on` says.
pub struct Switch<T> {
    pub state: usize,
    pub to: bool,
    pub when: When,
    pub on: T,
}

pub fn switches<A, B>(
    all: &[input::Switch<A>],
    names: &Names,
    on: impl Fn(&A) -> Result<B, String>,
) -> Result<Vec<Switch<B>>, String> {
    all.iter()
        .map(|s| {
            Ok(Switch {
                state: place(&names.states, &s.state)?,
                to: s.to,
                when: when(&s.when, names)?,
                on: on(&s.on)?,
            })
        })
        .collect()
}

/// The word for a state's becoming true or false. `Other(0)` is the rule's.
fn word(state: usize, to: bool, people: usize) -> Word {
    match state < people {
        true => Word::Died(state),
        false => Word::Other(1 + 2 * state as u32 + u32::from(to)),
    }
}

/// Go through some switches in order, each looking at what those before it did.
pub fn switch<T>(
    all: &[Switch<T>],
    states: &mut States,
    month: u32,
    people: usize,
    mut happens: impl FnMut(&Switch<T>, &States) -> bool,
) -> Vec<Word> {
    let mut words = Vec::new();
    for s in all {
        if states.on[s.state] != s.to && states.hold(&s.when) && happens(s, states) {
            states.on[s.state] = s.to;
            states.changed[s.state] = month;
            states.log.push((month, s.state, s.to));
            words.push(word(s.state, s.to, people));
        }
    }
    words
}

/// A month passes, and nothing happens.
pub fn pass(h: Household, f: &Facts) -> Household {
    let (market, events) = (h.market.clone(), vec![]);
    arrive(h, f, Arrival { market, events })
}

/// What some of a household's things would fetch, in US cents.
pub fn fetches(owns: &[u128], market: &Market) -> u128 {
    let one = |(n, price): (&u128, &u128)| n * price;
    owns.iter().zip(&market.sell).map(one).sum::<u128>() / SCALE
}

pub fn worth(h: &Household) -> u128 {
    h.owns.iter().map(|a| fetches(a, &h.market)).sum()
}
