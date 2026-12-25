//! What each country's return reads of a person's payments
//! (`Law/Returns.lean`): the payments of the year, each with the treaty's
//! description of it and where it arises, and what they come to.
use super::{
    annuity, canada_amount, investment_in, item_of, item_treaty, pension, plan, read,
    social_security, wrapper, Input,
};
use crate::dates::days_in;
use crate::schedule::share;
use crate::treaty::{self, Benefit};
use crate::us;
use crate::us::foreign_tax_credit::Category;
use crate::us::retirement::{Distribution, Plan};
use crate::{
    copy_list, loss, same_kind, same_source, same_wrapper, shelters, sub, to_nat, Date, Flow, Item,
    Kind, Payment, PerSource, Program, Realized, Shelters, Source, Wrapper,
};

/// What a country reads of a payment: the payment, the treaty's description
/// of it, and where it arises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub paid: Payment,
    pub item: treaty::Item,
    pub source: Source,
}

/// The payments dated in `year`.
fn dated(year: u128, paid: &Vec<Payment>) -> Vec<Payment> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < paid.len() {
        let x = paid[i];
        if x.date.year == year {
            out.push(x);
        }
        i += 1;
    }
    out
}

/// The payments to and from `p`.
fn paid_to(paid: &Vec<Payment>, p: usize) -> Vec<Payment> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < paid.len() {
        let x = paid[i];
        if x.person == p {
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
pub fn rows(xs: &Vec<(Payment, treaty::Item)>, in_usd: &Vec<(Payment, treaty::Item)>) -> Vec<Row> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        let (paid, item) = xs[i];
        out.push(Row {
            paid,
            item,
            source: treaty::source(gross(in_usd, item), item),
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
    /// The benefits §86 reads of a resident of Canada, or of another person.
    Section86(bool),
    /// What Canada includes of a kind (`Returns.caArising`), and the parts of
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
        Pick::Cpp => {
            matches!(item, Some(Item::Benefits(Program::Cpp)))
                || treaty::same_item(r.item, treaty::Item::Benefits(Benefit::Us))
        }
        Pick::Oas => matches!(item, Some(Item::Benefits(Program::Oas))),
        Pick::SocialSecurity => treaty::same_item(r.item, treaty::Item::Benefits(Benefit::Us)),
        Pick::Interest => {
            same_kind(treaty::kind(r.item), Kind::Interest)
                || treaty::same_item(r.item, treaty::Item::Dividends(true))
        }
        Pick::Eligible => matches!(item, Some(Item::Dividends(false, true, _))),
        Pick::Other => matches!(item, Some(Item::Dividends(false, false, _))),
    }
}

/// What a row is counted at.
fn worth(pick: Pick, r: &Row) -> u128 {
    match pick {
        Pick::Canada(_) => canada_amount(&r.paid, r.item),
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
pub fn amount(xs: &Vec<Row>, pick: Pick, s: Option<Source>) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < xs.len() {
        if counts(pick, &xs[i]) && arises(&xs[i], s) {
            sum += worth(pick, &xs[i]);
        }
        i += 1;
    }
    sum
}

/// What the rows come to by source.
pub fn sources(xs: &Vec<Row>, pick: Pick) -> PerSource<u128> {
    PerSource {
        us: amount(xs, pick, Some(Source::Us)),
        canada: amount(xs, pick, Some(Source::Canada)),
        resourced: amount(xs, pick, Some(Source::Resourced)),
    }
}

/// What is counted of payments whether a country reads them or not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Of {
    /// `Returns.premium`.
    Premium,
    /// `Returns.givenOf`, of cash only or all.
    Given(bool),
}

fn paid_worth(wrappers: &Vec<Wrapper>, of: Of, x: &Payment) -> u128 {
    match (of, x.flow) {
        (Of::Premium, _) => premium(wrappers, x),
        (Of::Given(cash_only), Flow::Given(cash)) => {
            if !cash_only || cash {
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
fn distribution(input: &Input, investment: u128, x: &Payment) -> Option<Distribution> {
    let person = &input.people[x.person];
    let abroad = person.facts.status.resident_in_canada;
    let (item, plan, investment, aged) = match x.flow {
        Flow::Withdrawn(worth) => {
            let from = wrapper(&input.wrappers, x.account);
            match pension(from) {
                None => return None,
                Some(us_plan) => (
                    treaty::Item::Pensions(us_plan, false),
                    plan(from, worth, x.amount),
                    investment,
                    past59(&person.born, &x.date),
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
        source: treaty::source(x.amount, item),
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
            Some(d) => share(x.amount, us::retirement::taxable(d), d.amount),
            None => x.amount,
        },
        _ => x.amount,
    }
}

/// Everyone's payments `xs` in order: each retirement distribution and whose it
/// is, what Canada includes of each payment, and the investment in each
/// account's contract left after them (`Returns.distributions`).
fn distributions(
    input: &Input,
    xs: &Vec<Payment>,
    canadian: &Vec<Payment>,
) -> (Vec<(usize, Distribution)>, Vec<Payment>, Vec<u128>) {
    assert!(canadian.len() == xs.len());
    let mut out = Vec::new();
    let mut seen = Vec::new();
    let mut investment = copy_list(&input.investment);
    let mut i = 0;
    while i < xs.len() {
        let x = &xs[i];
        let held = investment_in(&investment, x.account);
        let d = distribution(input, held, x);
        let mut c = canadian[i];
        c.amount = included(&input.wrappers, &c, &d);
        seen.push(c);
        let excluded = match d {
            None => 0,
            Some(d) => {
                out.push((x.person, d));
                us::retirement::excluded(&d)
            }
        };
        let left = sub(held + premium(&input.wrappers, x), excluded);
        if x.account < investment.len() {
            investment[x.account] = left;
        } else {
            assert!(left == 0);
        }
        i += 1;
    }
    (out, seen, investment)
}

/// A person's.
fn distributions_to(all: &Vec<(usize, Distribution)>, p: usize) -> Vec<Distribution> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < all.len() {
        let (who, d) = all[i];
        if who == p {
            out.push(d);
        }
        i += 1;
    }
    out
}

/// Whether a country taxes a gain in `year`: it is realized then, in an account
/// it does not shelter (`TaxTreatment.taxed`).
fn is_taxed(year: u128, s: &Shelters, wrappers: &Vec<Wrapper>, r: &Realized) -> bool {
    r.date.year == year && !shelters(s, wrapper(wrappers, r.account))
}

/// What a country taxes of a person's record of gains in `year`, less their
/// losses.
pub fn net(year: u128, s: &Shelters, wrappers: &Vec<Wrapper>, rs: &Vec<Realized>) -> i128 {
    let mut sum = 0;
    let mut i = 0;
    while i < rs.len() {
        if is_taxed(year, s, wrappers, &rs[i]) {
            sum += rs[i].gain;
        }
        i += 1;
    }
    sum
}

/// The gains among them.
pub fn gains(year: u128, s: &Shelters, wrappers: &Vec<Wrapper>, rs: &Vec<Realized>) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < rs.len() {
        if is_taxed(year, s, wrappers, &rs[i]) {
            sum += to_nat(rs[i].gain);
        }
        i += 1;
    }
    sum
}

/// The losses.
pub fn losses(year: u128, s: &Shelters, wrappers: &Vec<Wrapper>, rs: &Vec<Realized>) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < rs.len() {
        if is_taxed(year, s, wrappers, &rs[i]) {
            sum += loss(rs[i].gain);
        }
        i += 1;
    }
    sum
}

/// A person's payments of the year, what each country reads of them, and their
/// retirement distributions. Canada reads its own list of the payments,
/// `canadian`.
pub struct Reported {
    pub paid: Vec<Payment>,
    pub canadian: Vec<Payment>,
    pub distributions: Vec<Distribution>,
    pub us: Vec<Row>,
    pub canada: Vec<Row>,
}

/// What was reported of `p` in the year. `seen` is what Canada includes of each
/// payment.
fn reported(
    input: &Input,
    paid: &Vec<Payment>,
    canadian: &Vec<Payment>,
    distributions: &Vec<(usize, Distribution)>,
    seen: &Vec<Payment>,
    p: usize,
) -> Reported {
    let w = &input.wrappers;
    let paid = paid_to(paid, p);
    let canadian = paid_to(canadian, p);
    let seen = paid_to(seen, p);
    let us = items(w, &input.us_shelters, &paid);
    let in_usd = items(w, &input.canada_shelters, &paid);
    let canada = items(w, &input.canada_shelters, &seen);
    Reported {
        us: rows(&us, &us),
        canada: rows(&canada, &in_usd),
        paid,
        canadian,
        distributions: distributions_to(distributions, p),
    }
}

/// Everyone's, and the investment left in each account's contract.
pub fn all_reported(input: &Input, canadian: &Vec<Payment>) -> (Vec<Reported>, Vec<u128>) {
    let paid = dated(input.year, &input.paid);
    let canadian = dated(input.year, canadian);
    let (distributions, seen, investment) = distributions(input, &paid, &canadian);
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        out.push(reported(input, &paid, &canadian, &distributions, &seen, p));
        p += 1;
    }
    (out, investment)
}
