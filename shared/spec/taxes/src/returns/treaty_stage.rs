//! One person's year in the treaty's order, up to their sales: the US tax
//! their income arising in the US bears, Canada's return with its credit for
//! it, and Canada's tax before and after (`Returns.Stage`, from `first` to
//! `netGain`).
use super::filing::group_of;
use super::gifts::claimed_gifts;
use super::reading::{all_at, amount, paid_total, sources, us_received, Of, Pick, Reported, Row};
use super::{age, from_us_total, FromUs, Input};
use crate::canada::{self, Return};
use crate::schedule::share;
use crate::treaty;
use crate::us::{self, Filing, Losses, Received, Totals};
use crate::{
    list_sum, loss, min, nothing, same_kind, same_source, sub, to_nat, Income, Kind, PerSource,
    Source,
};

/// What the stages before the sales found for one person, each named as
/// `Returns.Stage` names it. `base` has the net gain in Canada, and `totals`
/// are `received`'s, its gains in the US.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub abroad: bool,
    pub taxes: bool,
    pub us_gain: i128,
    pub ca_gain: i128,
    pub short: i128,
    pub carried: Losses,
    pub filed: Return,
    pub before: u128,
    pub after: u128,
    pub net_gain: u128,
    pub base: Income,
    pub us_tax: FromUs,
    pub at_source: FromUs,
    pub creditable: FromUs,
    pub received: Received,
    pub totals: Totals,
}

/// What a US return counts of a year's income arising in the US
/// (`Returns.usFromUS`).
fn us_from_us(m: &Received) -> FromUs {
    FromUs {
        wages: m.income.wages.us,
        dividends: m.income.dividends.us,
        pensions: m.income.pensions.us + us::count(&m.distributions, us::Counts::At(Source::Us)),
    }
}

/// The totals of the members' years from the `i`th on, everyone's in `each`.
pub fn totals_of(each: &Vec<Totals>, members: &Vec<usize>, i: usize) -> Totals {
    if i < members.len() {
        us::add(&each[members[i]], &totals_of(each, members, i + 1))
    } else {
        us::zero()
    }
}

/// Everyone's totals with their gain arising in Canada (`first`).
fn first_totals(input: &Input, reports: &Vec<Reported>) -> Vec<Totals> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        let first = us_received(input, p, &reports[p], Source::Canada);
        out.push(us::member_totals(&input.us_figures.limits, &first));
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
    first: &Vec<Totals>,
    p: usize,
    from: &FromUs,
) -> FromUs {
    match group_of(groups, p) {
        None => FromUs {
            wages: 0,
            dividends: 0,
            pensions: 0,
        },
        Some(g) => {
            let t = totals_of(first, &g.0, 0);
            let regular = us::regular_tax(&input.us_figures, g.1, &t);
            let gross = sub(us::gross(g.1, &t), us::absorbed(&t.capital));
            FromUs {
                wages: share(regular, from.wages, gross),
                dividends: share(regular, from.dividends, gross),
                pensions: share(regular, from.pensions, gross),
            }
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
fn at_source(input: &Input, p: usize, y: &Reported) -> FromUs {
    let rates = &input.us_figures;
    let married = input.people[p].us_view.spouse.is_some();
    FromUs {
        wages: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Wages)),
        dividends: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Dividends)),
        pensions: treaty::non_citizen_tax(rates, married, &from_us_items(&y.us, Kind::Pensions)),
    }
}

/// What Canada taxes by kind and source, without a gain or a deduction
/// (`Returns.caBaseAt`).
fn canada_base(input: &Input, y: &Reported) -> Income {
    let w = &input.wrappers;
    Income {
        wages: sources(w, &y.canada, Pick::Canada(Kind::Wages)),
        interest: sources(w, &y.canada, Pick::Canada(Kind::Interest)),
        dividends: sources(w, &y.canada, Pick::Canada(Kind::Dividends)),
        gains: nothing(),
        pensions: sources(w, &y.canada, Pick::Canada(Kind::Pensions)),
        benefits: sources(w, &y.canada, Pick::Canada(Kind::Benefits)),
    }
}

/// What Canada deducts and what it credits of the US tax on each kind arising
/// in the US (`deducted`, `creditable`).
fn relief(from: &FromUs, tax: &FromUs, at_source: &FromUs) -> (u128, FromUs) {
    let deducted = FromUs {
        wages: canada::over_fifteen(Kind::Wages, from.wages, tax.wages),
        dividends: canada::over_fifteen(Kind::Dividends, from.dividends, tax.dividends),
        pensions: canada::over_fifteen(Kind::Pensions, from.pensions, tax.pensions),
    };
    let w = canada::non_business_income_tax(Kind::Wages, from.wages, tax.wages, 0);
    let d = canada::non_business_income_tax(Kind::Dividends, from.dividends, tax.dividends, 0);
    let n = canada::non_business_income_tax(Kind::Pensions, from.pensions, tax.pensions, 0);
    (
        from_us_total(&deducted),
        FromUs {
            wages: min(w, at_source.wages),
            dividends: min(d, at_source.dividends),
            pensions: min(n, at_source.pensions),
        },
    )
}

/// A person's income as Canada reads it (`Returns.caIncome`).
fn canada_income(input: &Input, y: &Reported, deducted: u128) -> canada::Income {
    let w = &input.wrappers;
    let xs = &y.canada;
    canada::Income {
        employment: amount(w, xs, Pick::Employment, None),
        pension: amount(w, xs, Pick::Pension, None),
        arrangement: amount(w, xs, Pick::Arrangement, None),
        cpp: amount(w, xs, Pick::Cpp, None),
        oas: amount(w, xs, Pick::Oas, None),
        social_security: amount(w, xs, Pick::SocialSecurity, None),
        rrsp: amount(w, xs, Pick::Rrsp, None),
        rrif: 0,
        interest: sub(amount(w, xs, Pick::Interest, None), deducted),
        eligible: amount(w, xs, Pick::Eligible, None),
        other: amount(w, xs, Pick::Other, None),
        gains: to_nat(y.canada_gain),
        losses: loss(y.canada_gain),
        parental_ei: amount(w, xs, Pick::ParentalEi, None),
        top_up: amount(w, xs, Pick::TopUp, None),
    }
}

/// Canada's return (`filed`). A filer is alive during the year; their
/// membership says whether they survive it.
fn filed(
    input: &Input,
    reports: &Vec<Reported>,
    p: usize,
    foreign: u128,
    foreign_tax: u128,
    income: canada::Income,
) -> Return {
    let person = &input.people[p];
    let y = &reports[p];
    let rrsp = paid_total(&input.wrappers, &y.canadian, Of::Premium);
    Return {
        income,
        aged: 65 <= age(&person.born, input.year),
        rrsp_deduction: canada::deduction(rrsp, rrsp, person.carried.rrsp_room),
        foreign,
        foreign_tax,
        carried: list_sum(&person.carried.minimum, 0),
        net_capital_losses: person.carried.canada_losses,
        gifts: claimed_gifts(input, reports, p),
        donated: paid_total(&input.wrappers, &y.canadian, Of::Donated(false)),
        death_year: !person.facts.member,
    }
}

/// The base with the net gain in Canada, less what is deducted from US
/// dividends (`Returns.caBaseAt`).
fn base_with(b: &Income, net_gain: u128, deducted: u128) -> Income {
    Income {
        gains: all_at(net_gain, Source::Canada),
        dividends: PerSource {
            us: sub(b.dividends.us, deducted),
            ..b.dividends
        },
        ..*b
    }
}

/// One person's stages.
fn member(
    input: &Input,
    reports: &Vec<Reported>,
    groups: &Vec<(Vec<usize>, Filing)>,
    first: &Vec<Totals>,
    p: usize,
) -> Member {
    let person = &input.people[p];
    let y = &reports[p];
    let received = us_received(input, p, y, Source::Us);
    let us_tax = us_tax(input, groups, first, p, &us_from_us(&received));
    let at_source = at_source(input, p, y);
    let base = canada_base(input, y);
    let from = FromUs {
        wages: base.wages.us,
        dividends: base.dividends.us,
        pensions: base.pensions.us,
    };
    let (deducted, creditable) = relief(&from, &us_tax, &at_source);
    let filed = filed(
        input,
        reports,
        p,
        sub(from_us_total(&from), deducted),
        from_us_total(&creditable),
        canada_income(input, y, deducted),
    );
    let without = Return {
        foreign_tax: 0,
        ..filed
    };
    let net_gain = sub(
        canada::capital(&filed.income),
        canada::loss_deduction(&filed),
    );
    Member {
        abroad: person.facts.status.resident_in_canada,
        taxes: person.canada_view.taxes,
        us_gain: y.us_gain,
        ca_gain: y.canada_gain,
        short: person.us_short_gain as i128 - person.us_short_loss as i128,
        carried: person.carried.us_losses,
        before: canada::return_tax(&input.canada_rates, &without),
        after: canada::return_tax(&input.canada_rates, &filed),
        net_gain,
        base: base_with(&base, net_gain, deducted),
        us_tax,
        at_source,
        creditable,
        totals: us::member_totals(&input.us_figures.limits, &received),
        received,
        filed,
    }
}

/// Everyone's.
pub fn members(
    input: &Input,
    reports: &Vec<Reported>,
    groups: &Vec<(Vec<usize>, Filing)>,
) -> Vec<Member> {
    let first = first_totals(input, reports);
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        out.push(member(input, reports, groups, &first, p));
        p += 1;
    }
    out
}
