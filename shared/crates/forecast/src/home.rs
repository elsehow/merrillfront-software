//! The household today, from its history.

use crate::input;
use crate::life::{BILLION, Names, States, each, once, pass, place};
use crate::world::{country, item};
use chrono::Datelike;
use household::figures::{CANADIAN_PRICES, ENACTED, US_PRICES};
use household::law::{may_pay, rolls_over};
use household::{
    Arrival, Change, DOLLAR, Facts, Household, LOONIE, Market, SCALE, Word, arrive, empty,
};
use taxes::returns::{Carry, carry_none};
use taxes::us::{Carried, Losses, PerCategory};
use taxes::{Date, PerSource, Status, Wrapper};

pub fn names(r: &input::Request) -> Result<Names, String> {
    let of = |keys: Vec<&String>| keys.into_iter().cloned().collect::<Vec<_>>();
    let first = ["usd", "cad", "us_prices", "canadian_prices"].map(String::from);
    let people = of(r.household.people.keys().collect());
    let mut states = people.clone();
    states.extend(r.household.states.keys().cloned());
    if !once(states.iter()) {
        return Err("a state has a person's name".into());
    }
    let rest = r.world.assets.keys().filter(|a| !first.contains(a));
    let assets = [first.to_vec(), of(rest.collect())].concat();
    Ok(Names {
        people,
        states,
        accounts: of(r.household.accounts.keys().collect()),
        assets,
    })
}

fn wrapper(k: input::Kind) -> Wrapper {
    match k {
        input::Kind::Ordinary => Wrapper::Ordinary,
        input::Kind::Rrsp => Wrapper::Rrsp,
        input::Kind::Tfsa => Wrapper::Tfsa,
        input::Kind::Ira => Wrapper::Ira,
        input::Kind::Plan529 => Wrapper::Plan529,
        input::Kind::Hsa => Wrapper::Hsa,
        input::Kind::Elective => Wrapper::Elective,
        input::Kind::Governmental => Wrapper::Governmental,
        input::Kind::Roth => Wrapper::Roth,
    }
}

/// Nothing carried is said by `null`.
fn carry(c: Option<&input::Carry>, names: &Names) -> Result<Carry, String> {
    let Some(c) = c else {
        return Ok(carry_none(names.accounts.len()));
    };
    let all = |list: &[u64], years| {
        if list.len() == years {
            Ok(list.iter().map(|n| u128::from(*n)).collect::<Vec<_>>())
        } else {
            let n = list.len();
            Err(format!("what is carried is of {years} years, not {n}"))
        }
    };
    let unused = |u: &input::Unused| {
        Ok::<_, String>(Carried {
            left: all(&u.left, 10)?,
            room: u.room.into(),
        })
    };
    let foreign = |f: &input::ForeignTax| {
        Ok::<_, String>(PerSource {
            us: unused(&f.us)?,
            canada: unused(&f.canada)?,
            resourced: unused(&f.resourced)?,
        })
    };
    let mut investment = vec![0; names.accounts.len()];
    for (account, n) in &c.investment {
        investment[place(&names.accounts, account)?] = (*n).into();
    }
    Ok(Carry {
        foreign: PerCategory {
            passive: foreign(&c.passive)?,
            general: foreign(&c.general)?,
        },
        investment,
        minimum: all(&c.minimum, 7)?,
        rrsp_room: c.rrsp_room.into(),
        sponsor_wages: c.sponsor_wages.into(),
        owing: c.owing.into(),
        us_losses: Losses {
            short: c.us_losses.0.into(),
            long: c.us_losses.1.into(),
        },
        canada_losses: c.canada_losses.into(),
        gifts: all(&c.gifts, 5)?,
    })
}

fn facts(h: &input::Household, names: &Names) -> Result<Facts, String> {
    let people: Vec<&input::Person> = h.people.values().collect();
    let spouse = |p: &&input::Person| {
        p.spouse
            .as_ref()
            .map(|s| place(&names.people, s))
            .transpose()
    };
    let facts = Facts {
        born: (people.iter().map(|p| p.born))
            .map(|d| Date {
                year: d.year() as u128,
                month: d.month().into(),
                day: d.day().into(),
            })
            .collect(),
        status: (people.iter())
            .map(|p| Status {
                us_citizen: p.us_citizen,
                resident_in_canada: p.resident_in_canada,
                elects_out_of_rollover: p.elects_out_of_rollover,
                elects_us_residence: p.elects_us_residence,
                common_law: p.common_law,
            })
            .collect(),
        spouse: people.iter().map(spouse).collect::<Result<_, _>>()?,
        joint: h.joint_return,
        wrapper: h.accounts.values().map(|a| wrapper(a.kind)).collect(),
        first: h.first_tax_year,
        before: (people.iter())
            .map(|p| carry(p.carried_in.as_ref(), names))
            .collect::<Result<_, _>>()?,
        last_year: [h.instalments_on.us.into(), h.instalments_on.canada.into()],
    };
    if !(ENACTED - 1..=ENACTED).contains(&facts.first) {
        return Err("a first tax year whose figures, or a later one's, are not known".into());
    }
    for (p, s) in facts.spouse.iter().enumerate() {
        let Some(s) = *s else { continue };
        if s == p || facts.spouse[s] != Some(p) {
            return Err("someone's spouse is not married to them".into());
        }
        if !rolls_over(&facts.status[p], &facts.status[s]) {
            return Err("an estate that Canada taxes, though a spouse inherits".into());
        }
    }
    Ok(facts)
}

fn word(w: &input::Word, names: &Names) -> Result<Word, String> {
    let person = |p: &String| place(&names.people, p);
    Ok(match w {
        input::Word::Received(i, p) => Word::Received(item(*i), person(p)?),
        input::Word::Withheld(c, year, p) => Word::Withheld(country(*c), *year, person(p)?),
        input::Word::Premiums(year, p) => Word::Premiums(*year, person(p)?),
        input::Word::Tax(c, year) => Word::Tax(country(*c), *year),
        input::Word::Buy => Word::Buy,
        input::Word::Had { us, canada } => Word::Had((*us).into(), (*canada).into()),
        input::Word::Sell(purchase) => Word::Sell(*purchase),
        input::Word::Move => Word::Move,
        input::Word::Gave => Word::Gave,
        input::Word::Died(p) => Word::Died(person(p)?),
        input::Word::Other => Word::Other(0),
    })
}

/// But for a dollar's, whoever reads one of these prices divides by it, and stops.
fn unpriced(names: &Names) -> Market {
    let mut prices = vec![0; names.assets.len()];
    prices[DOLLAR] = SCALE;
    Market {
        buy: prices.clone(),
        sell: prices,
    }
}

fn market(p: &input::Past, first: u32, names: &Names) -> Result<Market, String> {
    let priceless =
        |e: &input::Event| matches!(e.what, input::Word::Had { .. } | input::Word::Other);
    let Some(prices) = &p.prices else {
        return match p.month.0 / 12 < first && p.events.iter().all(priceless) {
            true => Ok(unpriced(names)),
            false => Err(
                "a month without prices, in a tax year or with more than `had` and `other`".into(),
            ),
        };
    };
    let price = |p: &u64| u128::from(*p) * (SCALE / BILLION);
    let sell: Vec<u128> = each(&names.assets, prices, "price")?
        .into_iter()
        .map(price)
        .collect();
    if sell[DOLLAR] != SCALE || sell.contains(&0) {
        return Err("a dollar that is not a dollar, or something for nothing".into());
    }
    Ok(Market {
        buy: sell.clone(),
        sell,
    })
}

/// The household's facts, itself today, and what is true of it.
pub fn read(h: &input::Household, names: &Names) -> Result<(Facts, Household, States), String> {
    let facts = facts(h, names)?;
    let mut owner = Vec::new();
    for (name, a) in &h.accounts {
        let [one] = &a.owners[..] else {
            return Err(format!(
                "{name:?} has not one owner: owners' shares of an account are not supported"
            ));
        };
        owner.push(place(&names.people, one)?);
    }
    let first = h.history.first().ok_or("a household without a history")?;
    let start = first.month.0.min(12 * h.first_tax_year) - 1;
    let mut now = empty(start, unpriced(names), owner, names.people.len());
    for past in &h.history {
        let before = now.month;
        if past.month.0 <= before {
            return Err("a history out of order".into());
        }
        while now.month + 1 < past.month.0 {
            now = pass(now, &facts);
        }
        let event = |e: &input::Event| {
            let change = |(account, asset, amount): &(String, String, i64)| {
                let asset = place(&names.assets, asset)?;
                if [US_PRICES, CANADIAN_PRICES].contains(&asset) {
                    return Err(format!("nobody owns {:?}", names.assets[asset]));
                }
                Ok(Change {
                    account: place(&names.accounts, account)?,
                    asset,
                    amount: (*amount).into(),
                })
            };
            let changes = (e.changes.iter().map(change)).collect::<Result<Vec<_>, String>>()?;
            let word = word(&e.what, names)?;
            let traded = matches!(word, Word::Buy | Word::Had(..) | Word::Sell(_));
            if changes.iter().filter(|c| c.asset > LOONIE).count() != usize::from(traded) {
                return Err("shares not of one asset, or neither bought nor sold".into());
            }
            Ok((word, changes))
        };
        let events = past
            .events
            .iter()
            .map(event)
            .collect::<Result<Vec<_>, String>>()?;
        let early = |c: &Change| c.amount < 0 && !may_pay(&now, &facts, c.account);
        let moved =
            |(w, changes): &(Word, Vec<Change>)| *w == Word::Move && changes.iter().any(early);
        if h.first_tax_year <= past.month.0 / 12 && events.iter().any(moved) {
            return Err("a Roth IRA that paid out before its owner was 59½".into());
        }
        now = arrive(
            now,
            &facts,
            Arrival {
                market: market(past, h.first_tax_year, names)?,
                events,
            },
        );
    }
    if h.history.last().is_none_or(|p| p.prices.is_none()) || now.died.iter().all(Option::is_some) {
        return Err("today has no prices, or nobody is alive".into());
    }
    let alive = now.died.iter().map(Option::is_none);
    let on: Vec<bool> = alive.chain(h.states.values().copied()).collect();
    let states = States {
        changed: vec![now.month; on.len()],
        months: vec![0; on.len()],
        log: vec![],
        on,
    };
    Ok((facts, now, states))
}
