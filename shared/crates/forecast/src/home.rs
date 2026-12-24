//! The household today, from its history.

use crate::input;
use crate::life::{BILLION, CANADIAN_PRICES, Names, States, US_PRICES, each, once, place};
use crate::stub::arrive;
use crate::world::{country, item};
use chrono::Datelike;
use household::{Arrival, Change, DOLLAR, Facts, Household, Market, Pool, SCALE, Word};
use taxes::returns::Carry;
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
    }
}

/// Nothing carried is said by `null`.
fn carry(c: Option<&input::Carry>, names: &Names) -> Result<Carry, String> {
    let none = input::Carry::default();
    let c = c.unwrap_or(&none);
    let all = |list: &[u64]| list.iter().map(|n| u128::from(*n)).collect::<Vec<_>>();
    let unused = |u: &input::Unused| Carried {
        left: all(&u.left),
        room: u.room.into(),
    };
    let foreign = |f: &input::ForeignTax| PerSource {
        us: unused(&f.us),
        canada: unused(&f.canada),
        resourced: unused(&f.resourced),
    };
    let mut investment = vec![0; names.accounts.len()];
    for (account, n) in &c.investment {
        investment[place(&names.accounts, account)?] = (*n).into();
    }
    Ok(Carry {
        foreign: PerCategory {
            passive: foreign(&c.passive),
            general: foreign(&c.general),
        },
        investment,
        minimum: all(&c.minimum),
        rrsp_room: c.rrsp_room.into(),
        sponsor_wages: c.sponsor_wages.into(),
        owing: c.owing.into(),
        us_losses: Losses {
            short: c.us_losses.0.into(),
            long: c.us_losses.1.into(),
        },
        canada_losses: c.canada_losses.into(),
        gifts: all(&c.gifts),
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
    let married =
        |(p, s): (usize, &Option<usize>)| s.is_none_or(|s| s != p && facts.spouse[s] == Some(p));
    match facts.spouse.iter().enumerate().all(married) {
        true => Ok(facts),
        false => Err("someone's spouse is not married to them".into()),
    }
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

fn market(p: &input::Past, names: &Names) -> Result<Market, String> {
    let priceless =
        |e: &input::Event| matches!(e.what, input::Word::Had { .. } | input::Word::Other);
    let Some(prices) = &p.prices else {
        return match p.events.iter().all(priceless) {
            // Whoever does read one divides by it, and stops.
            true => Ok(Market {
                buy: vec![0; names.assets.len()],
                sell: vec![0; names.assets.len()],
            }),
            false => {
                Err("a month without prices in which more happened than `had` and `other`".into())
            }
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
    let mut now = Household {
        month: first.month.0 - 1,
        market: Market {
            buy: vec![],
            sell: vec![],
        },
        events: 0,
        owns: vec![vec![0; names.assets.len()]; owner.len()],
        lots: vec![],
        owner,
        died: vec![None; names.people.len()],
        pools: vec![vec![Pool { shares: 0, cost: 0 }; names.assets.len()]; names.people.len()],
        bought: vec![0; names.assets.len()],
        years: vec![],
    };
    for past in &h.history {
        let before = now.month;
        if past.month.0 <= before {
            return Err("a history out of order".into());
        }
        while now.month + 1 < past.month.0 {
            let market = now.market.clone();
            now = arrive(
                now,
                &facts,
                Arrival {
                    market,
                    events: vec![],
                },
            );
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
            let changes = e
                .changes
                .iter()
                .map(change)
                .collect::<Result<_, String>>()?;
            Ok((word(&e.what, names)?, changes))
        };
        let events = past
            .events
            .iter()
            .map(event)
            .collect::<Result<_, String>>()?;
        now = arrive(
            now,
            &facts,
            Arrival {
                market: market(past, names)?,
                events,
            },
        );
    }
    if h.history.last().is_none_or(|p| p.prices.is_none()) || now.died.iter().all(Option::is_some) {
        return Err("today has no prices, or nobody is alive".into());
    }
    let lots = |a: usize, x: usize| {
        let here = now.lots.iter().filter(|l| (l.account, l.asset) == (a, x));
        here.map(|l| l.left).sum::<u128>()
    };
    for (a, owns) in now.owns.iter().enumerate() {
        for (x, n) in owns.iter().enumerate().skip(US_PRICES) {
            if lots(a, x) != *n {
                let (account, asset) = (&names.accounts[a], &names.assets[x]);
                return Err(format!(
                    "{account:?} has {n} of {asset:?}, and bought {}",
                    lots(a, x)
                ));
            }
        }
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
