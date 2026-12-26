//! **The forecast** (`Program/Forecast.lean`): how each life goes, given the
//! world, the policy, the household and which lives to live. The law is the
//! program's own. Whatever is missing or not understood is refused.

mod home;
pub mod input;
mod life;
mod policy;
mod world;

pub use world::{reads, throw};

use home::read;
use household::{
    Bill, DOLLAR, Decision, Facts, Household, LOONIE, SCALE, Trade, Word, act, add, arrive, law,
    trade,
};
use input::{Country, Event, Lives, Map, Money, Month, Request};
use life::{Names, States, fetches, level, nearest, pass, worth};
use policy::Policy;
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use world::World;

/// Everything here is in today's money: a line's in its own, and the rest in
/// US cents.
#[derive(Serialize)]
pub struct Output {
    pub lives: Lives,
    pub cases: BTreeMap<String, Judged>,
}

#[derive(Serialize)]
pub struct Judged {
    pub fitted_on: Vec<Lives>,
    pub today: Today,
    /// In the order of their numbers.
    pub lives: Vec<Lived>,
}

/// What the policy does today. It is before any luck, so every life begins so.
#[derive(Serialize)]
pub struct Today {
    /// What it decides becomes true or false: the month, the state, and which.
    pub switched: Vec<(Month, String, bool)>,
    /// In the order they are made, each as the request's history tells an event.
    pub trades: Vec<Event>,
    /// In the order they are paid.
    pub bills: Vec<Paid>,
    /// `null` before the first tax year.
    pub tax: Option<Tax>,
}

/// A bill, in cents of its own money. Below zero, it is due to the household.
#[derive(Serialize)]
pub struct Paid {
    pub what: What,
    pub money: Money,
    pub asked: i128,
    pub got: i128,
    pub short: i128,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
pub enum What {
    Tax(Country, u32),
    Spending(String),
}

/// This calendar year's tax in each country, without the trades and with them, if
/// the rest of the year is as expected without them. It is in US cents, with CPP
/// and EI in Canada's, and what was held back or paid toward it is not taken off.
#[derive(Serialize)]
pub struct Tax {
    pub before: [i128; 2],
    pub after: [i128; 2],
}

#[derive(Serialize)]
pub struct Lived {
    pub spending: Map<Line>,
    /// At each month asked for, before tax. `null` once nobody is alive.
    pub wealth: Vec<Option<u128>>,
    /// What each country's tax took, with CPP and EI in Canada's.
    pub taxes: [i128; 2],
    /// The month, the state, and what it became.
    pub switched: Vec<(Month, String, bool)>,
    /// If the last death came within the months lived.
    pub end: Option<End>,
}

#[derive(Default, Serialize)]
pub struct Line {
    pub asked: u128,
    pub got: u128,
    /// The months it got less than it asked.
    pub short: Vec<Month>,
}

/// At the last death everything is sold and every plan is paid out.
#[derive(Serialize)]
pub struct End {
    pub month: Month,
    /// What each account was worth that day.
    pub accounts: Map<u128>,
    /// What is left of it all once the last returns are settled.
    pub after_tax: u128,
}

struct Case {
    names: Names,
    facts: Facts,
    today: Household,
    /// Today, once the policy has done what it does first.
    begun: Household,
    states: States,
    world: World,
    policy: Policy,
    lines: Vec<String>,
    months: u32,
    wealth_at: Vec<Month>,
}

/// What each country has been paid, in its money, and what has been held back
/// toward it, in US cents, CPP and EI with Canada's.
type Costs = [(i128, u128); 2];

fn costs(h: &Household) -> Costs {
    [0, 1].map(|c| {
        h.years.iter().fold((0, 0), |(paid, held), y| {
            let premiums = if c == 1 { y.premiums.iter().sum() } else { 0 };
            (
                paid + y.paid[c],
                held + y.held[c].iter().sum::<u128>() + premiums,
            )
        })
    })
}

/// What a life has come to so far.
struct Record<'a> {
    case: &'a Case,
    lines: Vec<Line>,
    taxes: [i128; 2],
    costs: Costs,
}

impl Record<'_> {
    /// Some of a country's money at a household's prices, in today's.
    fn today(&self, h: &Household, money: usize, amount: i128) -> i128 {
        let level = |h: &Household| level(&h.market, money);
        nearest(amount, level(&self.case.today), level(h))
    }

    fn cents(&self, h: &Household, amount: u128) -> u128 {
        self.today(h, DOLLAR, amount as i128) as u128
    }

    /// The household acts, and what it paid is written down.
    fn act(&mut self, h: Household, d: &Decision, lines: &[usize]) -> Household {
        let (h, got) = act(h, &self.case.facts, d);
        for ((line, got), (_, money, asked)) in lines.iter().zip(got).zip(&d.spends) {
            let asked = *asked as i128;
            let [real_asked, real_got] = [asked, got].map(|n| self.today(&h, *money, n) as u128);
            let line = &mut self.lines[*line];
            line.asked += real_asked;
            line.got += real_got;
            if got < asked {
                line.short.push(Month(h.month));
            }
        }
        self.tax(&h);
        h
    }

    /// What taxes took since this was last asked.
    fn tax(&mut self, h: &Household) {
        let now = costs(h);
        for (c, money) in [DOLLAR, LOONIE].into_iter().enumerate() {
            let paid = (now[c].0 - self.costs[c].0) * h.market[money] as i128 / SCALE as i128;
            self.taxes[c] += self.today(h, DOLLAR, paid + (now[c].1 - self.costs[c].1) as i128);
        }
        self.costs = now;
    }

    /// After the last death: sell everything, pay every plan out, and live on
    /// until both countries' returns for that year are due, in April.
    fn end(&mut self, mut h: Household) -> End {
        let worth_of = |a: &Vec<u128>| self.cents(&h, fetches(a, &h.market));
        let accounts = self.case.names.accounts.iter().cloned();
        let end = Month(h.month);
        let accounts = accounts.zip(h.owns.iter().map(worth_of)).collect();
        let april = 12 * (h.month / 12 + 1) + 3;
        let mut trades = sell_everything(&h, self.case.policy.rule.bank);
        loop {
            let payer = self.case.policy.rule.bank;
            let d = Decision {
                trades,
                payer,
                spends: vec![],
                notes: vec![],
            };
            h = self.act(h, &d, &[]);
            if h.month == april {
                return End {
                    month: end,
                    accounts,
                    after_tax: self.cents(&h, worth(&h)),
                };
            }
            h = pass(h, &self.case.facts);
            trades = vec![loonies(&h, &self.case.facts, payer)];
        }
    }
}

fn sell_everything(h: &Household, bank: usize) -> Vec<Trade> {
    let mut dollars: Vec<u128> = h.owns.iter().map(|a| a[DOLLAR]).collect();
    let mut sell = |word, payer: usize, give: usize, given: u128| {
        let taken = given * h.market[give] / SCALE;
        dollars[payer] += taken;
        Trade {
            word,
            payer,
            give,
            given,
            into: payer,
            take: DOLLAR,
            taken,
        }
    };
    let lots = h
        .lots
        .iter()
        .map(|l| (Word::Sell(l.purchase), l.account, l.asset, l.left));
    let money = h
        .owns
        .iter()
        .enumerate()
        .map(|(a, owns)| (Word::Other(0), a, LOONIE, owns[LOONIE]));
    let mut all: Vec<Trade> = lots
        .chain(money)
        .map(|(w, a, x, n)| sell(w, a, x, n))
        .collect();
    let paid_out = |(payer, n): (usize, u128)| Trade {
        word: Word::Move,
        payer,
        give: DOLLAR,
        given: n,
        into: bank,
        take: DOLLAR,
        taken: n,
    };
    let others = dollars.into_iter().enumerate().filter(|(a, _)| *a != bank);
    all.extend(others.map(paid_out));
    all.retain(|t| t.given > 0);
    all
}

/// What it still owes under each of the law's bills.
fn owed(h: &Household, f: &Facts) -> Vec<Bill> {
    let bills = law::bills(h, f).into_iter();
    bills.map(|due| household::owed(h, f, due)).collect()
}

/// Buy the Canadian dollars that Canadian bills still need.
fn loonies(h: &Household, f: &Facts, bank: usize) -> Trade {
    let bills = owed(h, f).into_iter().filter(|b| b.asset == LOONIE);
    let owed: i128 = bills.map(|b| b.amount.max(0)).sum();
    let (owns, price) = (&h.owns[bank], h.market[LOONIE]);
    let taken = (owed as u128)
        .saturating_sub(owns[LOONIE])
        .min(owns[DOLLAR] * SCALE / price);
    let given = (taken * price).div_ceil(SCALE);
    Trade {
        word: Word::Other(0),
        payer: bank,
        give: DOLLAR,
        given,
        into: bank,
        take: LOONIE,
        taken,
    }
}

impl Case {
    fn read(r: &Request) -> Result<Self, String> {
        let names = home::names(r)?;
        let (facts, today, states) = read(&r.household, &names)?;
        let last = today.month + r.months;
        if r.months == 0
            || r.wealth_at
                .iter()
                .any(|m| !(today.month..=last).contains(&m.0))
        {
            return Err("no months to live, or wealth asked for in a month not lived".into());
        }
        let first = home::events(&r.policy.first, &names, &facts, &today, Month(today.month))?;
        if first.iter().any(|(w, _)| matches!(w, Word::Died(_))) {
            return Err("nobody decides who lives".into());
        }
        let done = |h, (word, changes): &(_, _)| add(h, &facts, *word, changes);
        Ok(Self {
            begun: first.iter().fold(today.clone(), done),
            world: World::read(&r.world, &names, &facts, &today, r.months)?,
            policy: Policy::read(&r.policy, &names, &today)?,
            lines: r.policy.spending.iter().map(|s| s.what.clone()).collect(),
            months: r.months,
            wealth_at: r.wealth_at.clone(),
            names,
            facts,
            today,
            states,
        })
    }

    fn switched(&self, states: &States) -> Vec<(Month, String, bool)> {
        let name =
            |(m, s, to): &(u32, usize, bool)| (Month(*m), self.names.states[*s].clone(), *to);
        states.log.iter().map(name).collect()
    }

    /// What the first month of every life does.
    fn today(&self) -> Today {
        let (h, f, mut states) = (&self.begun, &self.facts, self.states.clone());
        let (d, lines) = self.policy.decide(f, h, &mut states);
        let (after, got) = act(h.clone(), f, &d);
        let bill = |what, money, asked, got| Paid {
            what,
            money: [Money::Usd, Money::Cad][money],
            asked,
            got,
            short: asked - got,
        };
        let taxes = owed(h, f).into_iter().filter(|b| b.amount != 0).map(|b| {
            let Word::Tax(c, year) = b.word else {
                unreachable!("the law's bills are taxes")
            };
            let (y, c) = ((year - f.first) as usize, c as usize);
            let got = after.years[y].paid[c] - h.years[y].paid[c];
            let country = [Country::Us, Country::Canada][c];
            bill(What::Tax(country, year), b.asset, b.amount, got)
        });
        let spent = lines.iter().zip(&d.spends).zip(got);
        let spent = spent.map(|((line, (_, money, asked)), got)| {
            let what = What::Spending(self.lines[*line].clone());
            bill(what, *money, *asked as i128, got)
        });
        let traded = d.trades.iter().fold(h.clone(), |h, t| trade(h, f, t));
        Today {
            switched: self.switched(&states),
            trades: d.trades.iter().map(|t| self.names.event(t)).collect(),
            bills: taxes.chain(spent).collect(),
            tax: self.tax(traded, states),
        }
    }

    /// This calendar year's tax without today's trades and with them, as it closes
    /// in the February after. Each month left in it brings both households what the
    /// world expects for the one that has not traded, and nothing is spent.
    fn tax(&self, traded: Household, mut states: States) -> Option<Tax> {
        let (f, year) = (&self.facts, self.today.month / 12);
        let y = year.checked_sub(f.first)? as usize;
        let priced = |h| add(h, f, Word::Other(0), &vec![]);
        let mut both = [self.today.clone(), traded].map(priced);
        while (both[0].month + 1) / 12 == year {
            let next = self.world.expects(&both[0], &mut states);
            both = both.map(|h| arrive(h, f, next.clone()));
        }
        let [before, after] = both.map(|mut h| {
            while h.years[y].closed.is_none() {
                h = pass(h, f);
            }
            h.years.swap_remove(y).closed.map(|c| c.tax)
        });
        Some(Tax {
            before: before?,
            after: after?,
        })
    }

    /// **A life** (`life`).
    fn live(&self, life: u64) -> Lived {
        let (mut h, mut states) = (self.begun.clone(), self.states.clone());
        let lines = self.lines.iter().map(|_| Line::default()).collect();
        let mut record = Record {
            case: self,
            lines,
            taxes: [0; 2],
            costs: costs(&h),
        };
        let mut wealth = vec![None; self.wealth_at.len()];
        let mut end = None;
        for left in (0..=self.months).rev() {
            if h.died.iter().all(Option::is_some) {
                end = Some(record.end(h));
                break;
            }
            for (at, wealth) in self.wealth_at.iter().zip(&mut wealth) {
                if at.0 == h.month {
                    *wealth = Some(record.cents(&h, worth(&h)));
                }
            }
            if left == 0 {
                record.tax(&h);
                break;
            }
            let (decision, lines) = self.policy.decide(&self.facts, &h, &mut states);
            h = record.act(h, &decision, &lines);
            let next = self.world.brings(life, &h, &mut states);
            h = arrive(h, &self.facts, next);
        }
        Lived {
            spending: self.lines.iter().cloned().zip(record.lines).collect(),
            wealth,
            taxes: record.taxes,
            switched: self.switched(&states),
            end,
        }
    }

    fn all(&self, lives: Lives, threads: usize) -> Vec<Lived> {
        let next = AtomicU64::new(0);
        let some = || {
            let mut mine = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= lives.count {
                    return mine;
                }
                mine.push((i, self.live(lives.first + i)));
            }
        };
        let mut all: Vec<(u64, Lived)> = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads).map(|_| scope.spawn(some)).collect();
            workers
                .into_iter()
                .flat_map(|w| w.join().expect("a life that could not be lived"))
                .collect()
        });
        all.sort_by_key(|(i, _)| *i);
        all.into_iter().map(|(_, l)| l).collect()
    }
}

/// The request with a case's changes made: each to a place that is there, in
/// the world or the policy.
fn changed(request: &Value, changes: &Map<Value>) -> Result<Request, String> {
    let mut request = request.clone();
    for (at, value) in changes {
        if !["/world/", "/policy/"].iter().any(|p| at.starts_with(p)) {
            return Err(format!("{at:?} is not in the world or the policy"));
        }
        *request
            .pointer_mut(at)
            .ok_or(format!("nothing is at {at:?}"))? = value.clone();
    }
    serde_json::from_value(request).map_err(|e| e.to_string())
}

/// Answer a request, on so many threads. The answer does not depend on them.
pub fn run(request: &[u8], threads: usize) -> Result<Output, String> {
    let read: Request = serde_json::from_slice(request).map_err(|e| e.to_string())?;
    let value: Value = serde_json::from_slice(request).map_err(|e| e.to_string())?;
    let lives = read.lives;
    let end = |l: &Lives| l.first.checked_add(l.count);
    let last = end(&lives).ok_or("lives past the last number")?;
    if read.cases.is_empty() {
        return Err("no case".into());
    }
    let mut cases = Vec::new();
    for (name, changes) in &read.cases {
        let case = || {
            let request = changed(&value, changes)?;
            let fitted_on = request.policy.fitted_on.clone();
            let lived = |l: &Lives| l.first.max(lives.first) < end(l).unwrap_or(last).min(last);
            if fitted_on.iter().any(lived) {
                return Err("a policy is not judged on the lives it was fitted to".into());
            }
            Ok((Case::read(&request)?, fitted_on))
        };
        cases.push((
            name,
            case().map_err(|e: String| format!("case {name:?}: {e}"))?,
        ));
    }
    let judge = |(name, (case, fitted_on)): (&String, (Case, _))| {
        (
            name.clone(),
            Judged {
                fitted_on,
                today: case.today(),
                lives: case.all(lives, threads),
            },
        )
    };
    Ok(Output {
        lives,
        cases: cases.into_iter().map(judge).collect(),
    })
}
