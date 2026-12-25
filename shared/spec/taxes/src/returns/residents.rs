//! What the treaty reads of everyone (`Returns.resident`): their year as each
//! country reads it.
use super::reading::{amount, gains, losses, net, paid_total, sources, Of, Pick, Reported, Row};
use super::{age, Input};
use crate::canada;
use crate::treaty::{self, Benefit};
use crate::treaty_year::Residents;
use crate::us;
use crate::us::carryover::{copy_carried, Carried};
use crate::us::foreign_tax_credit::PerCategory;
use crate::us::tax_return::Received;
use crate::{all_at, loss, nothing, same_source, to_nat, Income, Kind, PerSource, Source};

/// A person's year as a US return reads it (`Returns.usReceived`).
fn us_received(input: &Input, p: usize, y: &Reported) -> Received {
    let person = &input.people[p];
    let abroad = person.facts.status.resident_in_canada;
    let (year, w, s) = (input.year, &input.wrappers, &input.us_shelters);
    Received {
        income: Income {
            wages: sources(&y.us, Pick::From(Kind::Wages)),
            interest: sources(&y.us, Pick::From(Kind::Interest)),
            dividends: sources(&y.us, Pick::From(Kind::Dividends)),
            gains: all_at(gains(year, s, w, &person.us_gains), Source::Us),
            pensions: nothing(),
            benefits: nothing(),
        },
        qualified: sources(&y.us, Pick::Qualified),
        distributions: us::retirement::copy_distributions(&y.distributions),
        benefits: amount(&y.us, Pick::Section86(abroad), None),
        age: age(&person.born, year),
        loss: losses(year, s, w, &person.us_gains),
        carried: person.carried.us.losses,
        currency_loss: person.us_currency_loss,
        currency_gain: person.us_currency_gain,
        abroad,
        short_gain: gains(year, s, w, &person.us_short),
        short_loss: losses(year, s, w, &person.us_short),
        cash: paid_total(w, &y.paid, Of::Given(true)),
    }
}

fn copy_sources(c: &PerSource<Carried>) -> PerSource<Carried> {
    PerSource {
        us: copy_carried(&c.us),
        canada: copy_carried(&c.canada),
        resourced: copy_carried(&c.resourced),
    }
}

/// A person's year as the US reads it (`Returns.american`).
fn american(input: &Input, p: usize, y: &Reported) -> us::year::Member {
    let foreign = &input.people[p].carried.us.foreign;
    us::year::Member {
        received: us_received(input, p, y),
        foreign: PerCategory {
            passive: copy_sources(&foreign.passive),
            general: copy_sources(&foreign.general),
        },
    }
}

/// What Canada taxes by kind and source, but for gains
/// (`Returns.caArising`).
fn canada_arising(y: &Reported) -> Income {
    Income {
        wages: sources(&y.canada, Pick::Canada(Kind::Wages)),
        interest: sources(&y.canada, Pick::Canada(Kind::Interest)),
        dividends: sources(&y.canada, Pick::Canada(Kind::Dividends)),
        gains: nothing(),
        pensions: sources(&y.canada, Pick::Canada(Kind::Pensions)),
        benefits: sources(&y.canada, Pick::Canada(Kind::Benefits)),
    }
}

/// A person's income as Canada reads it (`Returns.caIncome`).
fn canada_income(y: &Reported, gain: i128) -> canada::income_tax::Income {
    let xs = &y.canada;
    canada::income_tax::Income {
        employment: amount(xs, Pick::Employment, None),
        pension: amount(xs, Pick::Pension, None),
        arrangement: amount(xs, Pick::Arrangement, None),
        cpp: amount(xs, Pick::Cpp, None),
        oas: amount(xs, Pick::Oas, None),
        exempt: treaty::exempt_in_canada(
            amount(xs, Pick::SocialSecurity, None),
            treaty::Item::Benefits(Benefit::Us),
        ),
        rrsp: amount(xs, Pick::Rrsp, None),
        rrif: 0,
        interest: amount(xs, Pick::Interest, None),
        eligible: amount(xs, Pick::Eligible, None),
        other: amount(xs, Pick::Other, None),
        gains: to_nat(gain),
        losses: loss(gain),
        parental_ei: amount(xs, Pick::ParentalEi, None),
        top_up: amount(xs, Pick::TopUp, None),
    }
}

/// A person's year as Canada reads it (`Returns.canadian`). A filer is alive during
/// the year; their membership says whether they survive it.
fn canadian(input: &Input, p: usize, y: &Reported) -> canada::year::Member {
    let person = &input.people[p];
    let gain = net(
        input.year,
        &input.canada_shelters,
        &input.wrappers,
        &person.canada_gains,
    );
    canada::year::Member {
        income: canada_income(y, gain),
        arising: canada_arising(y),
        aged: 65 <= age(&person.born, input.year),
        death_year: !person.facts.member,
        given: paid_total(&input.wrappers, &y.canadian, Of::Given(false)),
        premiums: paid_total(&input.wrappers, &y.canadian, Of::Premium),
        withheld: person.withheld,
        carried: canada::year::copy_carry(&person.carried.canada),
    }
}

/// The amounts and items arising in the US.
fn from_us(xs: &Vec<Row>) -> Vec<(u128, treaty::Item)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        let r = &xs[i];
        if same_source(r.source, Source::Us) {
            out.push((r.paid.amount, r.item));
        }
        i += 1;
    }
    out
}

/// Everyone, for the treaty (`Returns.resident`).
pub fn residents(input: &Input, reports: &Vec<Reported>) -> Residents {
    let mut of = Residents {
        american: Vec::new(),
        canadian: Vec::new(),
        arising: Vec::new(),
        married: Vec::new(),
    };
    let mut p = 0;
    while p < input.people.len() {
        let person = &input.people[p];
        let y = &reports[p];
        of.american.push(american(input, p, y));
        of.canadian.push(if person.canada_view.taxes {
            Some(canadian(input, p, y))
        } else {
            None
        });
        of.arising.push(from_us(&y.us));
        of.married.push(person.us_view.spouse.is_some());
        p += 1;
    }
    of
}
