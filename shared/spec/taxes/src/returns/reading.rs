//! What each country's return reads of a person's payments
//! (`Law/Returns.lean`): the payments of the year, each with the treaty's
//! description of it and where it arises, and what they come to.
use super::{
    age, annuity, canada_amount, deferred_of, investment_in, item_of, item_treaty, pension, plan,
    read, same_deferring, social_security, wrapper, Input,
};
use crate::holding::days_in;
use crate::schedule::share;
use crate::treaty;
use crate::us::{self, Category, Deferring, Distribution, Plan, Received};
use crate::{
    copy_list, nothing, same_kind, same_source, same_wrapper, shelters, signed, sub, to_nat, Date,
    Flow, Gift, Income, Item, Kind, Payment, PerSource, Program, Realized, Shelters, Source,
    Wrapper,
};

/// What a country reads of a payment: the payment, the treaty's description
/// of it, and where it arises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub paid: Payment,
    pub item: treaty::Item,
    pub source: Source,
}

/// The payments to and from `p` dated in `year` (`Returns.paidTo`).
pub fn paid_to(year: u128, paid: &Vec<Payment>, p: usize) -> Vec<Payment> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < paid.len() {
        let x = paid[i];
        if x.person == p && x.date.year == year {
            out.push(x);
        }
        i += 1;
    }
    out
}

/// What a country that shelters `s` reads of payments (`Returns.items`).
pub fn items(
    wrappers: &Vec<Wrapper>,
    s: &Shelters,
    xs: &Vec<Payment>,
) -> Vec<(Payment, treaty::Item)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        match read(wrappers, s, &xs[i]) {
            None => {}
            Some(item) => out.push((xs[i], item)),
        }
        i += 1;
    }
    out
}

/// What payments of items like `item` come to.
fn gross(xs: &Vec<(Payment, treaty::Item)>, item: treaty::Item) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < xs.len() {
        sum += if treaty::same_item(xs[i].1, item) {
            xs[i].0.amount
        } else {
            0
        };
        i += 1;
    }
    sum
}

/// Each item with where it arises (`Returns.source`), by what `in_usd` pays
/// of items like it.
pub fn rows(
    abroad: bool,
    xs: &Vec<(Payment, treaty::Item)>,
    in_usd: &Vec<(Payment, treaty::Item)>,
) -> Vec<Row> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        let (paid, item) = xs[i];
        out.push(Row {
            paid,
            item,
            source: treaty::source(abroad, gross(in_usd, item), item),
        });
        i += 1;
    }
    out
}

/// What a part of a return counts of a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pick {
    /// Income of a kind (`Returns.usIncome`), and the qualified dividends.
    From(Kind),
    Qualified,
    /// What was deferred into a kind of plan (`Returns.deferredInto`).
    Deferred(Deferring),
    /// The benefits §86 reads of a resident of Canada, or of another person.
    Section86(bool),
    /// What Canada includes of a kind (`Returns.caBaseAt`), and the parts of
    /// its income (`Returns.caIncome`).
    Canada(Kind),
    Employment,
    ParentalEi,
    TopUp,
    Pension,
    Arrangement,
    Rrsp,
    Cpp,
    Oas,
    SocialSecurity,
    Interest,
    Eligible,
    Other,
}

fn counts(pick: Pick, r: &Row) -> bool {
    let item = item_of(&r.paid);
    match pick {
        Pick::From(k) => same_kind(treaty::kind(r.item), k),
        Pick::Qualified => match item {
            Some(Item::Dividends(_, _, qualified)) => {
                qualified && same_kind(treaty::kind(r.item), Kind::Dividends)
            }
            _ => false,
        },
        Pick::Deferred(_) => same_kind(treaty::kind(r.item), Kind::Wages),
        Pick::Section86(resident) => match r.item {
            treaty::Item::Benefits(b) => social_security(treaty::benefit(resident, b)),
            _ => false,
        },
        Pick::Canada(k) => same_kind(treaty::kind(r.item), k),
        Pick::Employment => match item {
            Some(Item::ParentalEi) => false,
            _ => same_kind(treaty::kind(r.item), Kind::Wages),
        },
        Pick::ParentalEi => matches!(item, Some(Item::ParentalEi)),
        Pick::TopUp => matches!(item, Some(Item::QualifyingTopUp)),
        Pick::Pension => treaty::same_item(r.item, treaty::Item::Pensions(true, true)),
        Pick::Arrangement => treaty::same_item(r.item, treaty::Item::Pensions(true, false)),
        Pick::Rrsp => treaty::same_item(r.item, treaty::Item::Pensions(false, false)),
        Pick::Cpp => matches!(item, Some(Item::Benefits(Program::Cpp))),
        Pick::Oas => matches!(item, Some(Item::Benefits(Program::Oas))),
        Pick::SocialSecurity => matches!(item, Some(Item::Benefits(Program::SocialSecurity))),
        Pick::Interest => {
            same_kind(treaty::kind(r.item), Kind::Interest)
                || treaty::same_item(r.item, treaty::Item::Dividends(true))
        }
        Pick::Eligible => matches!(item, Some(Item::Dividends(false, true, _))),
        Pick::Other => matches!(item, Some(Item::Dividends(false, false, _))),
    }
}

/// What a row is counted at.
fn worth(wrappers: &Vec<Wrapper>, pick: Pick, r: &Row) -> u128 {
    match pick {
        Pick::Deferred(k) => match deferred_of(wrappers, &r.paid) {
            Some((kind, a)) => {
                if same_deferring(kind, k) {
                    a
                } else {
                    0
                }
            }
            None => 0,
        },
        Pick::Canada(_) => canada_amount(&r.paid),
        _ => r.paid.amount,
    }
}

/// Whether a row arises at `s`, or anywhere if that is not asked.
fn arises(r: &Row, s: Option<Source>) -> bool {
    match s {
        None => true,
        Some(s) => same_source(r.source, s),
    }
}

/// What the rows arising at `s` come to, of what `pick` counts
/// (`Returns.amount`).
pub fn amount(wrappers: &Vec<Wrapper>, xs: &Vec<Row>, pick: Pick, s: Option<Source>) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < xs.len() {
        if counts(pick, &xs[i]) && arises(&xs[i], s) {
            sum += worth(wrappers, pick, &xs[i]);
        }
        i += 1;
    }
    sum
}

/// What the rows come to by source.
pub fn sources(wrappers: &Vec<Wrapper>, xs: &Vec<Row>, pick: Pick) -> PerSource<u128> {
    PerSource {
        us: amount(wrappers, xs, pick, Some(Source::Us)),
        canada: amount(wrappers, xs, pick, Some(Source::Canada)),
        resourced: amount(wrappers, xs, pick, Some(Source::Resourced)),
    }
}

/// What is counted of payments whether a country reads them or not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Of {
    /// `Returns.contributedTo`.
    Contributed(Wrapper),
    /// `Returns.premium`.
    Premium,
    /// `Returns.givenOf`, of cash only or all.
    Given(bool),
    /// `Returns.donated`, the losses or the gains.
    Donated(bool),
    /// `Returns.sponsoredWages`.
    Sponsored,
}

fn paid_worth(wrappers: &Vec<Wrapper>, of: Of, x: &Payment) -> u128 {
    match (of, x.flow) {
        (Of::Premium, _) => premium(wrappers, x),
        (Of::Contributed(w), Flow::Contributed) => {
            if same_wrapper(wrapper(wrappers, x.account), w) {
                x.amount
            } else {
                0
            }
        }
        (Of::Given(_), Flow::Given(Gift::Cash)) => x.amount,
        (Of::Given(false), Flow::Given(Gift::Securities(_))) => x.amount,
        (Of::Donated(loss), Flow::Given(Gift::Securities(gain))) => {
            if loss {
                crate::loss(gain)
            } else {
                to_nat(gain)
            }
        }
        (Of::Sponsored, Flow::Income(Item::Wages(_, _), Some(d))) => {
            if same_wrapper(wrapper(wrappers, d.plan), Wrapper::Elective) {
                x.amount
            } else {
                0
            }
        }
        _ => 0,
    }
}

/// What payments come to, of what `of` counts.
pub fn paid_total(wrappers: &Vec<Wrapper>, xs: &Vec<Payment>, of: Of) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < xs.len() {
        sum += paid_worth(wrappers, of, &xs[i]);
        i += 1;
    }
    sum
}

/// Refuses a date that is no day.
fn check_day(d: &Date) {
    assert!(1 <= d.month && d.month <= 12);
    assert!(1 <= d.day && d.day <= days_in(d.year, d.month));
}

/// Whether a person has attained 59½ on `date` (`Given.past59`).
pub fn past59(born: &Date, date: &Date) -> bool {
    check_day(born);
    check_day(date);
    let months = sub(12 * date.year + date.month, 12 * born.year + born.month);
    714 < months || (months == 714 && born.day <= date.day)
}

/// The retirement distribution a payment is, if it is one, with `investment`
/// in the contract of its account (`Returns.distribution`).
fn distribution(
    wrappers: &Vec<Wrapper>,
    born: &Date,
    abroad: bool,
    investment: u128,
    x: &Payment,
) -> Option<Distribution> {
    let (item, plan, investment, aged) = match x.flow {
        Flow::Withdrawn(worth) => {
            let from = wrapper(wrappers, x.account);
            match pension(from) {
                None => return None,
                Some(us_plan) => (
                    treaty::Item::Pensions(us_plan, false),
                    plan(from, worth, x.amount),
                    investment,
                    past59(born, &x.date),
                ),
            }
        }
        _ => match item_of(x) {
            None => return None,
            Some(i) => {
                let item = item_treaty(i);
                if !includes_annuity(abroad, item) {
                    return None;
                }
                (item, Plan::Benefit, 0, false)
            }
        },
    };
    Some(Distribution {
        plan,
        amount: x.amount,
        investment,
        aged,
        category: Category::Passive,
        source: treaty::source(abroad, x.amount, item),
    })
}

/// Whether the US includes an item as an annuity (`Returns.annuity`).
fn includes_annuity(abroad: bool, item: treaty::Item) -> bool {
    match item {
        treaty::Item::Pensions(_, _) => true,
        treaty::Item::Benefits(b) => annuity(treaty::benefit(abroad, b)),
        _ => false,
    }
}

/// What a payment pays into an RRSP (`Returns.premium`).
fn premium(wrappers: &Vec<Wrapper>, x: &Payment) -> u128 {
    match x.flow {
        Flow::Contributed => {
            if same_wrapper(wrapper(wrappers, x.account), Wrapper::Rrsp) {
                x.amount
            } else {
                0
            }
        }
        _ => 0,
    }
}

/// What Canada includes of a payment, in its own list's money: of what a US plan
/// pays, the share the US does (`Returns.included`).
fn included(wrappers: &Vec<Wrapper>, x: &Payment, d: &Option<Distribution>) -> u128 {
    match pension(wrapper(wrappers, x.account)) {
        Some(true) => match d {
            Some(d) => share(x.amount, us::taxable(d), d.amount),
            None => x.amount,
        },
        _ => x.amount,
    }
}

/// A person's retirement distributions in the year, what Canada includes of
/// each payment, and the investment in each account's contract left after them
/// (`Returns.distributions`).
fn distributions(
    wrappers: &Vec<Wrapper>,
    born: &Date,
    abroad: bool,
    investment: &Vec<u128>,
    xs: &Vec<Payment>,
    canadian: &Vec<Payment>,
) -> (Vec<Distribution>, Vec<Payment>, Vec<u128>) {
    assert!(canadian.len() == xs.len());
    let mut out = Vec::new();
    let mut seen = Vec::new();
    let mut investment = copy_list(investment);
    let mut i = 0;
    while i < xs.len() {
        let x = &xs[i];
        let held = investment_in(&investment, x.account);
        let d = distribution(wrappers, born, abroad, held, x);
        let mut c = canadian[i];
        c.amount = included(wrappers, &c, &d);
        seen.push(c);
        let excluded = match d {
            None => 0,
            Some(d) => {
                out.push(d);
                us::excluded(&d)
            }
        };
        let left = sub(held + premium(wrappers, x), excluded);
        if x.account < investment.len() {
            investment[x.account] = left;
        } else {
            assert!(left == 0);
        }
        i += 1;
    }
    (out, seen, investment)
}

/// What a country taxes of a person's record of gains in `year`, in the
/// accounts it does not shelter (`TaxTreatment.taxed`).
fn taxed(year: u128, s: &Shelters, wrappers: &Vec<Wrapper>, rs: &Vec<Realized>) -> i128 {
    let mut sum = 0;
    let mut i = 0;
    while i < rs.len() {
        let r = rs[i];
        if r.date.year == year && !shelters(s, wrapper(wrappers, r.account)) {
            sum += r.gain;
        }
        i += 1;
    }
    sum
}

/// A person's payments of the year, and what each country reads of them; the
/// gain each country's record realized for them (`Stage.xsUS`, `xsCA`); and
/// their retirement distributions, with the investment left (`Stage.plans`).
/// Canada reads its own list of the payments, `canadian`.
pub struct Reported {
    pub paid: Vec<Payment>,
    pub canadian: Vec<Payment>,
    pub distributions: Vec<Distribution>,
    pub investment: Vec<u128>,
    pub us: Vec<Row>,
    pub canada: Vec<Row>,
    pub us_gain: i128,
    pub canada_gain: i128,
}

/// What was reported of `p` in the year. Canada counts a loss on securities
/// given with their other capital losses (`Returns.of`).
pub fn reported(input: &Input, canadian: &Vec<Payment>, p: usize) -> Reported {
    let person = &input.people[p];
    let abroad = person.facts.status.resident_in_canada;
    let w = &input.wrappers;
    let paid = paid_to(input.year, &input.paid, p);
    let canadian = paid_to(input.year, canadian, p);
    let held = &person.carried.investment;
    let (distributions, seen, investment) =
        distributions(w, &person.born, abroad, held, &paid, &canadian);
    let us = items(w, &input.us_shelters, &paid);
    let in_usd = items(w, &input.canada_shelters, &paid);
    let canada = items(w, &input.canada_shelters, &seen);
    let lost = signed(paid_total(w, &canadian, Of::Donated(true)));
    Reported {
        us: rows(abroad, &us, &us),
        canada: rows(abroad, &canada, &in_usd),
        us_gain: taxed(input.year, &input.us_shelters, w, &person.us_gains),
        canada_gain: taxed(input.year, &input.canada_shelters, w, &person.canada_gains) - lost,
        paid,
        canadian,
        distributions,
        investment,
    }
}

/// Everyone's.
pub fn all_reported(input: &Input, canadian: &Vec<Payment>) -> Vec<Reported> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        out.push(reported(input, canadian, p));
        p += 1;
    }
    out
}

/// `x`, arising at `s` alone.
pub fn all_at(x: u128, s: Source) -> PerSource<u128> {
    let (us, canada, resourced) = match s {
        Source::Us => (x, 0, 0),
        Source::Canada => (0, x, 0),
        Source::Resourced => (0, 0, x),
    };
    PerSource {
        us,
        canada,
        resourced,
    }
}

/// A person's year as a US return reads it, their gain arising at `gain_at`
/// (`Returns.usReceived`).
pub fn us_received(input: &Input, p: usize, y: &Reported, gain_at: Source) -> Received {
    let person = &input.people[p];
    let abroad = person.facts.status.resident_in_canada;
    let w = &input.wrappers;
    Received {
        income: Income {
            wages: sources(w, &y.us, Pick::From(Kind::Wages)),
            interest: sources(w, &y.us, Pick::From(Kind::Interest)),
            dividends: sources(w, &y.us, Pick::From(Kind::Dividends)),
            gains: all_at(to_nat(y.us_gain), gain_at),
            pensions: nothing(),
            benefits: nothing(),
        },
        qualified: sources(w, &y.us, Pick::Qualified),
        deferred_elective: sources(w, &y.us, Pick::Deferred(Deferring::Elective)),
        deferred_governmental: sources(w, &y.us, Pick::Deferred(Deferring::Governmental)),
        sponsor_wages: person.carried.sponsor_wages,
        distributions: us::copy_distributions(&y.distributions),
        benefits: amount(w, &y.us, Pick::Section86(abroad), None),
        exempt_interest: 0,
        contribution: paid_total(w, &y.paid, Of::Contributed(Wrapper::Ira)),
        age: age(&person.born, input.year),
        loss: crate::loss(y.us_gain),
        carried: person.carried.us_losses,
        currency_loss: person.us_currency_loss,
        currency_gain: person.us_currency_gain,
        currency_abroad: abroad,
        short_gain: person.us_short_gain,
        short_loss: person.us_short_loss,
        gain_at,
        cash: paid_total(w, &y.paid, Of::Given(true)),
    }
}
