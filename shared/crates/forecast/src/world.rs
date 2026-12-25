//! The world of each life (`Program/Forecast.lean`): what a month of history
//! and a month's throws bring to a household.

use crate::input::{self, Arrives};
use crate::life::{self, Amount, BILLION, Names, Schedule, States, Switch, When, each, place};
use household::figures::{CANADIAN_PRICES, US_PRICES};
use household::{Arrival, Change, Country, DOLLAR, Facts, Household, LOONIE, Market, SCALE, Word};
use sha2::{Digest, Sha256};
use taxes::returns::deferring;
use taxes::{Item, Program, Wrapper};

pub struct World {
    columns: Vec<Column>,
    block: u32,
    assets: Vec<Asset>,
    switches: Vec<Switch<Chance>>,
    flows: Vec<Flow>,
}

/// A column moved so that its average is nothing, in `SCALE`ths, and the
/// average expected of it, in billionths.
struct Column {
    history: Vec<i128>,
    expected: Vec<(u32, i64)>,
}

struct Asset {
    follows: Option<usize>,
    money: usize,
    spread: u128,
    pays: Option<(Item, u128)>,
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

/// The month of history that a month of a life reads.
pub fn reads(life: u64, months: usize, block: u32, month: u32) -> usize {
    let start = throw(life, "history", month / block, months as u64) as usize;
    (start + (month % block) as usize) % months
}

/// `SCALE`ths in a billionth.
const UNIT: i128 = (SCALE / BILLION) as i128;

/// `centred`: a column moved so that its average is the one expected.
pub fn centred(history: &[i64], expected: i64) -> Vec<i128> {
    let (months, sum) = (
        history.len() as i128,
        history.iter().map(|r| i128::from(*r)).sum::<i128>(),
    );
    let move_by = |r: &i64| (i128::from(*r) * months - sum) * UNIT / months;
    history
        .iter()
        .map(|r| move_by(r) + i128::from(expected) * UNIT)
        .collect()
}

pub fn item(i: input::Item) -> Item {
    match i {
        input::Item::Wages { in_us, brief } => Item::Wages(in_us, brief),
        input::Item::Interest { us_payer } => Item::Interest(us_payer),
        input::Item::Dividends {
            us_payer,
            eligible,
            qualified,
        } => Item::Dividends(us_payer, eligible, qualified),
        input::Item::SocialSecurity => Item::Benefits(Program::SocialSecurity),
        input::Item::Cpp => Item::Benefits(Program::Cpp),
        input::Item::Oas => Item::Benefits(Program::Oas),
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
        let left_out = |i: usize| {
            let m = w.from.0 + i as u32;
            w.leave_out.iter().any(|(a, b)| (a.0..=b.0).contains(&m))
        };
        let last = w.from.0 + months as u32;
        if w.leave_out
            .iter()
            .any(|(a, b)| a > b || *a < w.from || b.0 >= last)
        {
            return Err("months to leave out that the history does not have".into());
        }
        let kept: Vec<usize> = (0..months).filter(|i| !left_out(*i)).collect();
        if kept.is_empty() || w.block_months == 0 {
            return Err("no history, or blocks of no months".into());
        }
        let expected = each(&columns, &w.expected, "expected average")?;
        let mut moved = Vec::new();
        for ((name, history), expected) in w.history.iter().zip(expected) {
            if history.len() != months {
                return Err(format!(
                    "{name:?} has {} months, not {months}",
                    history.len()
                ));
            }
            let kept: Vec<i64> = kept.iter().map(|i| history[*i]).collect();
            let expected = life::steps(expected, today.month)?;
            for (_, e) in &expected {
                if centred(&kept, *e).iter().any(|r| *r <= -(SCALE as i128)) {
                    return Err(format!("{name:?} loses everything in a month"));
                }
            }
            moved.push(Column {
                history: centred(&kept, 0),
                expected,
            });
        }
        let mut assets = Vec::new();
        for (i, a) in each(&names.assets, &w.assets, "asset")?.iter().enumerate() {
            let own = [DOLLAR, LOONIE, DOLLAR, LOONIE].get(i);
            let money = life::money(a.money);
            if own.is_some_and(|m| *m != money)
                || (i == DOLLAR && (a.follows.is_some() || a.spread > 0))
            {
                return Err(format!(
                    "{:?} is in its own money, and a US dollar is a dollar",
                    names.assets[i]
                ));
            }
            let most = if [US_PRICES, CANADIAN_PRICES].contains(&i) {
                0
            } else {
                BILLION - 1
            };
            if a.pays.is_some_and(|p| u128::from(p.monthly) > most) {
                return Err(format!("{:?} pays more than it can", names.assets[i]));
            }
            assets.push(Asset {
                follows: a.follows.as_ref().map(|c| place(&columns, c)).transpose()?,
                money,
                spread: a.spread.into(),
                pays: a.pays.map(|p| (item(p.item), p.monthly.into())),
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
                    (Word::Withheld(country(*c), 0, who), who)
                }
                Arrives::Premiums(who) => {
                    let who = place(&names.people, who)?;
                    (Word::Premiums(0, who), who)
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
            let plan = |(a, _): &&(usize, Amount)| deferring(facts.wrapper[*a]).is_some();
            let received = matches!(word, Word::Received(..));
            if !received && amounts.len() > 1 || amounts.iter().filter(plan).count() > 1 {
                return Err("money held back from two accounts, or pay into two plans".into());
            }
            if (amounts.iter()).any(|(a, _)| facts.wrapper[*a] == Wrapper::Roth) {
                return Err("nothing may be put into a Roth IRA".into());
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
            columns: moved,
            block: w.block_months,
            assets,
            switches,
            flows: w.money.iter().map(flow).collect::<Result<_, String>>()?,
        })
    }

    /// The month's prices, and what each asset pays for one, in `SCALE`ths of
    /// a US cent.
    fn prices(&self, life: u64, month: u32, before: &Market) -> (Market, Vec<u128>) {
        let read = reads(life, self.columns[0].history.len(), self.block, month);
        let moves =
            |c: &Column| c.history[read] + i128::from(life::step(&c.expected, month)) * UNIT;
        let columns: Vec<i128> = self.columns.iter().map(moves).collect();
        let mut sell: Vec<u128> = Vec::with_capacity(self.assets.len());
        let mut pays = Vec::with_capacity(self.assets.len());
        for (a, was) in self.assets.iter().zip(&before.sell) {
            let i = sell.len();
            let moved = a.follows.map_or(0, |c| columns[c]);
            let mut now = was * (SCALE as i128 + moved) as u128 / SCALE;
            if a.money == LOONIE && i != LOONIE {
                now = now * sell[LOONIE] / before.sell[LOONIE];
            }
            let paid = a.pays.map_or(0, |(_, share)| now * share / BILLION);
            // Money keeps its price when it pays interest.
            sell.push(if i > LOONIE { now - paid } else { now });
            pays.push(paid);
        }
        let dearer = |(price, a): (&u128, &Asset)| (price * (BILLION + a.spread)).div_ceil(BILLION);
        let buy = sell.iter().zip(&self.assets).map(dearer).collect();
        (Market { buy, sell }, pays)
    }

    /// What the next month brings. What each account holds pays first, once for
    /// each kind of income. Then whatever happens by chance does, and `states`
    /// with it. Then money comes.
    pub fn brings(&self, life: u64, h: &Household, states: &mut States) -> Arrival {
        let month = h.month + 1;
        let (market, pays) = self.prices(life, month, &h.market);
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
                let amount = (worth / market.sell[money]) as i128;
                let word = Word::Received(item, h.owner[account]);
                events.push((word, vec![change(account, money, amount)]));
            }
        }
        let people = h.died.len();
        let happens = |s: &Switch<Chance>, states: &States| {
            throw(life, &s.on.luck, month, BILLION as u64) < s.on.chance.at(states, month)
        };
        let words = life::switch(&self.switches, states, month, people, happens);
        for (months, on) in states.months.iter_mut().zip(&states.on) {
            *months += u32::from(*on);
        }
        events.retain(|(_, changes)| changes[0].amount != 0);
        events.extend(words.into_iter().map(|w| (w, vec![])));
        for f in self.flows.iter().filter(|f| states.hold(&f.when)) {
            let times = f.per_month_of.map_or(1, |s| states.months[s].into());
            let (word, sign) = match f.word {
                Word::Withheld(c, _, who) => (Word::Withheld(c, month / 12, who), -1),
                Word::Premiums(_, who) => (Word::Premiums(month / 12, who), -1),
                word => (word, 1),
            };
            let mut changes = Vec::new();
            for (account, n) in &f.amounts {
                let amount = (n.at(states, month, &market) * times) as i128;
                if amount > 0 {
                    changes.push(change(*account, n.money, sign * amount));
                }
            }
            if !changes.is_empty() {
                events.push((word, changes));
            }
        }
        // Every year has prices, those when something last happened in it.
        if events.is_empty() {
            events.push((Word::Other(0), vec![]));
        }
        Arrival { market, events }
    }
}
