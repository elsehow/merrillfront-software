//! The world of each life (`Program/Forecast.lean`): what a month of history
//! and a month's throws bring to a household.

use crate::input::{self, Arrives};
use crate::life::{self, Amount, BILLION, Names, Schedule, States, Switch, When, each, place};
use household::figures::{CANADIAN_PRICES, US_PRICES};
use household::{Arrival, Change, Country, DOLLAR, Facts, Household, LOONIE, Market, SCALE, Word};
use sha2::{Digest, Sha256};
use taxes::{Item, Program, Wrapper};

pub struct World {
    /// Each column of history, in billionths.
    columns: Vec<Vec<i64>>,
    block: u32,
    assets: Vec<Asset>,
    switches: Vec<Switch<Chance>>,
    flows: Vec<Flow>,
}

struct Asset {
    follows: Option<usize>,
    drifts: Option<Schedule>,
    money: usize,
    /// And in which column.
    pays: Option<(Item, usize)>,
}

struct Chance {
    luck: String,
    chance: Schedule,
}

struct Flow {
    /// Its tax year is the month's.
    word: Word,
    amounts: Vec<(usize, Amount)>,
    when: When,
    per_month_of: Option<usize>,
}

/// One of a life's throws (`Luck`): a number below `below`, by the life's
/// number, what it is for and which one, and by nothing else.
pub fn throw(life: u64, what: &str, which: u32, below: u64) -> u64 {
    let hash = Sha256::new()
        .chain_update(life.to_le_bytes())
        .chain_update(which.to_le_bytes())
        .chain_update(what)
        .finalize();
    let n = u128::from_le_bytes(hash[..16].try_into().expect("sixteen bytes"));
    (n % u128::from(below)) as u64
}

/// The month of history that a month of a life reads. A new block begins in one
/// month of `block`, by chance.
pub fn reads(life: u64, months: usize, block: u32, month: u32) -> usize {
    let begins = |m: &u32| throw(life, "a block begins", *m, block.into()) == 0;
    let began = (1..=month).rev().find(begins).unwrap_or(0);
    let start = throw(life, "history", began, months as u64) as usize;
    (start + (month - began) as usize) % months
}

/// `SCALE`ths in a billionth.
const UNIT: i128 = (SCALE / BILLION) as i128;

pub fn item(i: input::Item) -> Item {
    match i {
        input::Item::Wages => Item::Wages,
        input::Item::Interest { us_payer } => Item::Interest(us_payer),
        input::Item::Dividends {
            us_payer,
            qualified,
        } => Item::Dividends(us_payer, qualified),
        input::Item::SocialSecurity => Item::Benefits(Program::SocialSecurity),
        input::Item::Cpp => Item::Benefits(Program::Cpp),
        input::Item::Oas => Item::Benefits(Program::Oas),
        input::Item::UsPension => Item::UsPension,
        input::Item::ParentalEi => Item::ParentalEi,
        input::Item::QualifyingTopUp => Item::QualifyingTopUp,
    }
}

pub fn country(c: input::Country) -> Country {
    match c {
        input::Country::Us => Country::Us,
        input::Country::Canada => Country::Canada,
    }
}

fn change(account: usize, asset: usize, amount: i128) -> Change {
    Change {
        account,
        asset,
        amount,
    }
}

impl World {
    pub fn read(
        w: &input::World,
        names: &Names,
        facts: &Facts,
        today: &Household,
    ) -> Result<Self, String> {
        let columns: Vec<String> = w.history.keys().cloned().collect();
        let months = w.history.values().next().map_or(0, Vec::len);
        if months == 0 || w.block_months == 0 {
            return Err("no history, or blocks of no months".into());
        }
        for (name, history) in &w.history {
            if history.len() != months {
                let n = history.len();
                return Err(format!("{name:?} has {n} months, not {months}"));
            }
            if history.iter().any(|r| *r <= -(BILLION as i64)) {
                return Err(format!("{name:?} loses everything in a month"));
            }
        }
        let mut assets = Vec::new();
        for (i, a) in each(&names.assets, &w.assets, "asset")?.iter().enumerate() {
            let own = [DOLLAR, LOONIE, DOLLAR, LOONIE].get(i);
            let money = life::money(a.money);
            if own.is_some_and(|m| *m != money)
                || (i == DOLLAR && (a.follows.is_some() || a.drifts.is_some()))
            {
                return Err(format!(
                    "{:?} is in its own money, and a US dollar is a dollar",
                    names.assets[i]
                ));
            }
            let pays = |p: &input::Pays| {
                let column = place(&columns, &p.column)?;
                let can = |n: &i64| (0..BILLION as i64).contains(n);
                if [US_PRICES, CANADIAN_PRICES].contains(&i)
                    || !w.history[&p.column].iter().all(can)
                {
                    return Err(format!("{:?} pays what it cannot", names.assets[i]));
                }
                Ok((item(p.item), column))
            };
            assets.push(Asset {
                follows: a.follows.as_ref().map(|c| place(&columns, c)).transpose()?,
                drifts: a
                    .drifts
                    .as_ref()
                    .map(|s| Schedule::read(s, names, today.month))
                    .transpose()?,
                money,
                pays: a.pays.as_ref().map(pays).transpose()?,
            });
        }
        let chance = |s: &input::Schedule| {
            let chance = Schedule::read(s, names, today.month)?;
            match u128::from(chance.most()) > BILLION {
                true => Err("a chance above a billion in a billion".to_string()),
                false => Ok(chance),
            }
        };
        let mut switches = life::switches(&w.switches, names, |s| {
            Ok(Chance {
                luck: String::new(),
                chance: chance(s)?,
            })
        })?;
        for s in &mut switches {
            s.on.luck = format!("{} {}", names.states[s.state], s.to);
        }
        let flow = |f: &input::Flow| {
            let (word, who) = match &f.what {
                Arrives::Received(i, who) => {
                    let who = place(&names.people, who)?;
                    (Word::Received(item(*i), who), who)
                }
                Arrives::Withheld(c, who) => {
                    let who = place(&names.people, who)?;
                    (Word::Withheld(country(*c), who), who)
                }
                Arrives::Premiums(who) => {
                    let who = place(&names.people, who)?;
                    (Word::Premiums(who), who)
                }
            };
            let when = life::when(&f.when, names)?;
            if !when.contains(&(who, true)) {
                return Err(format!(
                    "money for {0:?} that does not say when {0:?} is true",
                    names.people[who]
                ));
            }
            let amount = |(a, n): (&String, &input::Amount)| {
                Ok((place(&names.accounts, a)?, Amount::read(n, names, today)?))
            };
            let amounts: Vec<_> = f
                .amounts
                .iter()
                .map(amount)
                .collect::<Result<_, String>>()?;
            if !matches!(word, Word::Received(..)) && amounts.len() > 1 {
                return Err("money held back from two accounts".into());
            }
            let takes = [Wrapper::Ordinary, Wrapper::Rrsp];
            if !(amounts.iter()).all(|(a, _)| takes.contains(&facts.wrapper[*a])) {
                return Err("money straight into a plan that is no RRSP".into());
            }
            Ok(Flow {
                word,
                amounts,
                when,
                per_month_of: f
                    .per_month_of
                    .as_ref()
                    .map(|s| place(&names.states, s))
                    .transpose()?,
            })
        };
        Ok(Self {
            columns: w.history.values().cloned().collect(),
            block: w.block_months,
            assets,
            switches,
            flows: w.money.iter().map(flow).collect::<Result<_, String>>()?,
        })
    }

    /// The month's prices, and what each asset pays for one, in `SCALE`ths of
    /// a US cent.
    fn prices(&self, life: u64, h: &Household, states: &States) -> (Market, Vec<u128>) {
        let (month, before) = (h.month + 1, &h.market);
        let read = reads(life, self.columns[0].len(), self.block, month);
        let mut market = Market::with_capacity(self.assets.len());
        let mut pays = Vec::with_capacity(self.assets.len());
        for (a, was) in self.assets.iter().zip(before) {
            let i = market.len();
            let moved = a.follows.map_or(0, |c| i128::from(self.columns[c][read]));
            let drift = a.drifts.as_ref().map_or(0, |s| s.at(states, month).into());
            let mut now = was * (SCALE as i128 + (moved + drift) * UNIT) as u128 / SCALE;
            if a.money == LOONIE && i != LOONIE {
                now = now * market[LOONIE] / before[LOONIE];
            }
            let share = |(_, c): (Item, usize)| self.columns[c][read] as u128;
            let paid = now * a.pays.map_or(0, share) / BILLION;
            // Money keeps its price when it pays interest.
            market.push(if i > LOONIE { now - paid } else { now });
            pays.push(paid);
        }
        (market, pays)
    }

    /// What the next month of a life brings.
    pub fn brings(&self, life: u64, h: &Household, states: &mut States) -> Arrival {
        let month = h.month + 1;
        let happens = |s: &Switch<Chance>, states: &States| {
            throw(life, &s.on.luck, month, BILLION as u64) < s.on.chance.at(states, month)
        };
        self.month(h, states, self.prices(life, h, states), happens)
    }

    /// What the next month brings if no price and no state changes, and each
    /// asset pays what it did on average in history.
    pub fn expects(&self, h: &Household, states: &mut States) -> Arrival {
        let average = |(a, price): (&Asset, &u128)| {
            a.pays.map_or(0, |(_, c)| {
                let (paid, months) = (self.columns[c].iter().sum::<i64>(), self.columns[c].len());
                price * paid as u128 / (months as u128 * BILLION)
            })
        };
        let pays = self.assets.iter().zip(&h.market).map(average).collect();
        self.month(h, states, (h.market.clone(), pays), |_, _| false)
    }

    /// The next month, at its prices. What each account holds pays first, once
    /// for each kind of income. Then whatever `happens` does, and `states` with
    /// it. Then money comes.
    fn month(
        &self,
        h: &Household,
        states: &mut States,
        (market, pays): (Market, Vec<u128>),
        happens: impl Fn(&Switch<Chance>, &States) -> bool,
    ) -> Arrival {
        let month = h.month + 1;
        let mut events = Vec::new();
        for (account, owns) in h.owns.iter().enumerate() {
            let mut paid: Vec<(Item, usize, u128)> = Vec::new();
            for (asset, a) in self.assets.iter().enumerate() {
                let Some((item, _)) = a.pays else { continue };
                let worth = owns[asset] * pays[asset];
                match paid.iter_mut().find(|p| (p.0, p.1) == (item, a.money)) {
                    Some(p) => p.2 += worth,
                    None => paid.push((item, a.money, worth)),
                }
            }
            for (item, money, worth) in paid {
                let amount = (worth / market[money]) as i128;
                let word = Word::Received(item, h.owner[account]);
                events.push((word, vec![change(account, money, amount)]));
            }
        }
        let words = life::switch(&self.switches, states, month, h.died.len(), happens);
        for (months, on) in states.months.iter_mut().zip(&states.on) {
            *months += u32::from(*on);
        }
        events.retain(|(_, changes)| changes[0].amount != 0);
        events.extend(words.into_iter().map(|w| (w, vec![])));
        for f in self.flows.iter().filter(|f| states.hold(&f.when)) {
            let times = f.per_month_of.map_or(1, |s| states.months[s].into());
            let sign = match f.word {
                Word::Withheld(..) | Word::Premiums(_) => -1,
                _ => 1,
            };
            let mut changes = Vec::new();
            for (account, n) in &f.amounts {
                let amount = (n.at(states, month, &market) * times) as i128;
                if amount > 0 {
                    changes.push(change(*account, n.money, sign * amount));
                }
            }
            if !changes.is_empty() {
                events.push((f.word, changes));
            }
        }
        // Every year has prices, those when something last happened in it.
        if events.is_empty() {
            events.push((Word::Other(0), vec![]));
        }
        Arrival { market, events }
    }
}
