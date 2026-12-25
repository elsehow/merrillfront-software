//! One person's year in the treaty's order, up to their sales: the US tax
//! their income arising in the US bears, and Canada's return with its credit
//! for it (`Returns.Stage`, from `received` to `canada`).
use super::filing::{group_of, pick};
use super::reading::{amount, paid_total, sources, us_received, Of, Pick, Reported, Row};
use super::{age, Input};
use crate::canada;
use crate::canada_year;
use crate::treaty;
use crate::us::{self, Filing, Losses, Received, Totals};
use crate::{loss, nothing, same_kind, same_source, sub, to_nat, Income, Kind, PerKind, Source};

/// What the stages before the sales found for one person, each named as
/// `Returns.Stage` names it. `totals` are `received`'s, its gains in the US.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub abroad: bool,
    pub us_gain: i128,
    pub ca_gain: i128,
    pub short: i128,
    pub carried: Losses,
    pub us_tax: PerKind<u128>,
    pub at_source: PerKind<u128>,
    pub received: Received,
    pub totals: Totals,
}

/// What a US return counts of a year's income arising in the US, but for
/// gains (`Returns.usFromUS`).
fn us_from_us(m: &Received) -> PerKind<u128> {
    let i = &m.income;
    PerKind {
        wages: i.wages.us,
        interest: i.interest.us,
        dividends: i.dividends.us,
        gains: 0,
        pensions: i.pensions.us + us::count(&m.distributions, us::Counts::At(Source::Us)),
        benefits: i.benefits.us,
    }
}

/// What everyone's year adds to a US return.
fn all_totals(input: &Input, reports: &Vec<Reported>) -> Vec<Totals> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        out.push(us::member_totals(&us_received(input, p, &reports[p])));
        p += 1;
    }
    out
}

/// The US tax `p`'s income arising in the US bears, at their return's
/// regular tax: its share by gross income, the gains net of the capital
/// losses that absorb them (`usTax`).
fn us_tax(
    input: &Input,
    groups: &Vec<(Vec<usize>, Filing)>,
    each: &Vec<Totals>,
    p: usize,
    from: &PerKind<u128>,
) -> PerKind<u128> {
    match group_of(groups, p) {
        None => canada_year::by_kind(0, from, 0),
        Some(g) => {
            let t = us::total(&pick(each, &g.0), 0);
            let regular = us::regular_tax(&input.us_figures, g.1, &t);
            let gross = sub(us::gross(g.1, &t), us::absorbed(&t.capital));
            canada_year::by_kind(regular, from, gross)
        }
    }
}

/// The amounts and items of kind `k` arising in the US.
fn from_us_items(xs: &Vec<Row>, k: Kind) -> Vec<(u128, treaty::Item)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        let r = &xs[i];
        if same_kind(treaty::kind(r.item), k) && same_source(r.source, Source::Us) {
            out.push((r.paid.amount, r.item));
        }
        i += 1;
    }
    out
}

/// What the US would tax a non-citizen on each kind arising in the US
/// (`atSource`).
fn at_source(input: &Input, p: usize, y: &Reported) -> PerKind<u128> {
    let rates = &input.us_figures;
    let married = input.people[p].us_view.spouse.is_some();
    PerKind {
        wages: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Wages)),
        interest: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Interest)),
        dividends: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Dividends)),
        gains: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Gains)),
        pensions: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Pensions)),
        benefits: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Benefits)),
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
fn canada_income(y: &Reported) -> canada::Income {
    let xs = &y.canada;
    canada::Income {
        employment: amount(xs, Pick::Employment, None),
        pension: amount(xs, Pick::Pension, None),
        arrangement: amount(xs, Pick::Arrangement, None),
        cpp: amount(xs, Pick::Cpp, None),
        oas: amount(xs, Pick::Oas, None),
        social_security: amount(xs, Pick::SocialSecurity, None),
        rrsp: amount(xs, Pick::Rrsp, None),
        rrif: 0,
        interest: amount(xs, Pick::Interest, None),
        eligible: amount(xs, Pick::Eligible, None),
        other: amount(xs, Pick::Other, None),
        gains: to_nat(y.canada_gain),
        losses: loss(y.canada_gain),
        parental_ei: amount(xs, Pick::ParentalEi, None),
        top_up: amount(xs, Pick::TopUp, None),
    }
}

/// A person's year as Canada reads it (`canadian`). A filer is alive during
/// the year; their membership says whether they survive it.
fn canadian(input: &Input, p: usize, y: &Reported) -> canada_year::Member {
    let person = &input.people[p];
    canada_year::Member {
        income: canada_income(y),
        arising: canada_arising(y),
        aged: 65 <= age(&person.born, input.year),
        death_year: !person.facts.member,
        given: paid_total(&input.wrappers, &y.canadian, Of::Given(false)),
        premiums: paid_total(&input.wrappers, &y.canadian, Of::Premium),
        withheld: person.withheld,
        carried: canada_year::copy_carry(&person.carried.canada),
    }
}

/// One person's stages.
fn member(
    input: &Input,
    reports: &Vec<Reported>,
    groups: &Vec<(Vec<usize>, Filing)>,
    each: &Vec<Totals>,
    p: usize,
) -> Member {
    let person = &input.people[p];
    let y = &reports[p];
    let received = us_received(input, p, y);
    Member {
        abroad: person.facts.status.resident_in_canada,
        us_gain: y.us_gain,
        ca_gain: y.canada_gain,
        short: person.us_short_gain as i128 - person.us_short_loss as i128,
        carried: person.carried.us.losses,
        us_tax: us_tax(input, groups, each, p, &us_from_us(&received)),
        at_source: at_source(input, p, y),
        totals: each[p],
        received,
    }
}

/// Everyone's.
pub fn members(
    input: &Input,
    reports: &Vec<Reported>,
    groups: &Vec<(Vec<usize>, Filing)>,
) -> Vec<Member> {
    let each = all_totals(input, reports);
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        out.push(member(input, reports, groups, &each, p));
        p += 1;
    }
    out
}

/// Canada's return for each person it taxes (`canada`).
pub fn canada_returns(
    input: &Input,
    reports: &Vec<Reported>,
    members: &Vec<Member>,
) -> Vec<Option<canada_year::Assessed>> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        out.push(if input.people[p].canada_view.taxes {
            let foreign = canada_year::Foreign {
                paid: members[p].us_tax,
                most: members[p].at_source,
            };
            let x = canadian(input, p, &reports[p]);
            Some(canada_year::assess(&input.canada_rates, &x, &foreign))
        } else {
            None
        });
        p += 1;
    }
    out
}
