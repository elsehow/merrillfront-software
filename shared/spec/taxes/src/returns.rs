//! A year's returns in both countries (`Law/Returns.lean`), and what they
//! set for the next year (`Law/Engine/Spec.lean`).
//!
//! People are numbered from 0, by their place in `Input::people`; accounts
//! by their place in `Input::wrappers`, and one past the end is ordinary.
//! `reading` is what was reported of each person, `filing` who files, and
//! `residents` each person's year as each country reads it; the returns are
//! the treaty's (`treaty_year`).

use crate::canada;
use crate::canada_year::{self, copy_carry};
use crate::treaty::{self, Benefit, Included};
use crate::treaty_year::{self, Year};
use crate::us;
use crate::us::carryover::Carried;
use crate::us::rates::Figures;
use crate::us::retirement::Plan;
use crate::{
    shelters, signed, sub, Date, Facts, Flow, Item, Legal, Payment, PerSource, Program, Realized,
    Shelters, Wrapper,
};

pub mod filing;
pub mod reading;
pub mod residents;

pub use reading::past59;

/// What one person carries from a year's returns to the next, in each country
/// (`Carry`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carry {
    pub us: us::year::Carry,
    pub canada: canada_year::Carry,
}

/// A person's year-end facts, birth date, each country's reading of them
/// and record of gains, prior carry, Canadian withholding and the household's
/// choices for claiming their gifts in Canada.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Person {
    pub facts: Facts,
    pub born: Date,
    pub us_view: Legal,
    pub canada_view: Legal,
    /// The long-term gains and losses, and the short-term ones.
    pub us_gains: Vec<Realized>,
    pub us_short: Vec<Realized>,
    /// Net §988 ordinary gain and loss, separate from capital gains and losses.
    pub us_currency_gain: u64,
    pub us_currency_loss: u64,
    pub canada_gains: Vec<Realized>,
    pub carried: Carry,
    pub withheld: u128,
}

/// What the engine is given for a year (`Engine.Input`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub year: u128,
    pub people: Vec<Person>,
    pub wrappers: Vec<Wrapper>,
    pub joint: bool,
    pub us_shelters: Shelters,
    pub canada_shelters: Shelters,
    pub us_figures: Figures,
    pub canada_rates: canada::Rates,
    pub paid: Vec<Payment>,
    /// The investment in each account's contract as the year begins.
    pub investment: Vec<u128>,
}

/// A year's returns (`Returns`), with the investment left in each account's
/// contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Returns {
    pub us: Vec<us::year::Assessed>,
    /// By person.
    pub canada: Vec<Option<canada_year::Assessed>>,
    pub carried: Vec<Carry>,
    pub investment: Vec<u128>,
}

/// Only the engine constructs a settled year (`Engine.Assessed`).
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assessed {
    pub year: Returns,
    pub refund: u128,
    pub us_base: u128,
    pub canada_base: u128,
}

// What a payment is, to each country

/// A payment from outside as the treaty describes it (`Item.treaty`).
pub fn item_treaty(i: Item) -> treaty::Item {
    match i {
        Item::Wages(in_us, brief) => treaty::Item::Wages(in_us, brief),
        // For the credit projection only, assume Canadian-source general
        // income. Neither FEIE nor US workdays are modeled on leave.
        Item::ParentalEi | Item::QualifyingTopUp => treaty::Item::Wages(false, false),
        Item::Interest(us_payer) => treaty::Item::Interest(us_payer),
        Item::Dividends(us_payer, _, _) => treaty::Item::Dividends(us_payer),
        Item::Benefits(program) => match program {
            Program::SocialSecurity => treaty::Item::Benefits(Benefit::Us),
            _ => treaty::Item::Benefits(Benefit::Canadian),
        },
        Item::UsPension => treaty::Item::Pensions(true, true),
    }
}

/// Which wrappers hold a pension, and whether its plan is in the US
/// (`Wrapper.pension`).
pub fn pension(w: Wrapper) -> Option<bool> {
    match w {
        Wrapper::Rrsp => Some(false),
        Wrapper::Ira => Some(true),
        Wrapper::Elective => Some(true),
        Wrapper::Governmental => Some(true),
        _ => None,
    }
}

/// What pays a withdrawal from a pension (`Wrapper.plan`).
pub fn plan(w: Wrapper, worth: u128, amount: u128) -> Plan {
    match w {
        Wrapper::Ira => Plan::Ira(sub(worth, amount)),
        Wrapper::Elective => Plan::Employer(sub(worth, amount)),
        Wrapper::Governmental => Plan::Governmental,
        Wrapper::Roth => Plan::Roth(true),
        _ => Plan::Canadian(worth),
    }
}

/// An account's wrapper; ordinary past the end.
pub fn wrapper(wrappers: &Vec<Wrapper>, account: usize) -> Wrapper {
    if account < wrappers.len() {
        wrappers[account]
    } else {
        Wrapper::Ordinary
    }
}

/// What a country that shelters `s` reads of a payment (`Payment.read`).
pub fn read(wrappers: &Vec<Wrapper>, s: &Shelters, x: &Payment) -> Option<treaty::Item> {
    match x.flow {
        Flow::Income(i) => Some(item_treaty(i)),
        Flow::Earned(i) => {
            if shelters(s, wrapper(wrappers, x.account)) {
                None
            } else {
                Some(item_treaty(i))
            }
        }
        Flow::Withdrawn(_) => match pension(wrapper(wrappers, x.account)) {
            None => None,
            Some(us_plan) => Some(treaty::Item::Pensions(us_plan, false)),
        },
        Flow::Contributed => None,
        Flow::Given(_) => None,
    }
}

/// What a payment from outside or from a security is (`Payment.item?`).
pub fn item_of(x: &Payment) -> Option<Item> {
    match x.flow {
        Flow::Income(i) => Some(i),
        Flow::Earned(i) => Some(i),
        _ => None,
    }
}

/// A person's age at the close of `year` (`Given.age`).
pub fn age(born: &Date, year: u128) -> u128 {
    sub(year, born.year)
}

/// Whether a benefit is included under §86.
pub fn social_security(i: Included) -> bool {
    match i {
        Included::SocialSecurity => true,
        _ => false,
    }
}

/// Whether a benefit is included as an annuity.
pub fn annuity(i: Included) -> bool {
    match i {
        Included::Annuity => true,
        _ => false,
    }
}

/// The investment in an account's contract.
pub fn investment_in(investment: &Vec<u128>, account: usize) -> u128 {
    if account < investment.len() {
        investment[account]
    } else {
        0
    }
}

/// What a payment the treaty describes as `i` is worth in Canada's taxable
/// income (`Returns.canadaAmount`).
pub fn canada_amount(x: &Payment, i: treaty::Item) -> u128 {
    match item_of(x) {
        Some(Item::Dividends(false, eligible, _)) => {
            x.amount
                + if eligible {
                    crate::schedule::rate_of(380000, x.amount)
                } else {
                    crate::schedule::rate_of(150000, x.amount)
                }
        }
        _ => sub(x.amount, treaty::exempt_in_canada(x.amount, i)),
    }
}

/// Refuses a person a country or their gifts give a spouse who is no one of
/// the `n` people, or whose carried amounts are not as many years as the law
/// carries them.
fn check_person(p: &Person, n: usize) {
    check_name(p.us_view.spouse, n);
    check_name(p.canada_view.spouse, n);
    let c = &p.carried;
    check_years(&c.us.foreign.passive);
    check_years(&c.us.foreign.general);
    assert!(c.canada.minimum.len() == 7);
    assert!(c.canada.gifts.len() == 5);
}

fn check_name(p: Option<usize>, n: usize) {
    match p {
        None => {}
        Some(p) => assert!(p < n),
    }
}

fn check_years(c: &PerSource<Carried>) {
    assert!(c.us.left.len() == 10);
    assert!(c.canada.left.len() == 10);
    assert!(c.resourced.left.len() == 10);
}

/// Refuses an input that means nothing: figures with a rate over 100%, or a
/// person `check_person` refuses.
fn check(input: &Input) {
    us::rates::check_figures(&input.us_figures);
    canada::check_rates(&input.canada_rates);
    let mut p = 0;
    while p < input.people.len() {
        check_person(&input.people[p], input.people.len());
        p += 1;
    }
}

/// What `p` carries out of Canada's return, or what they carried in.
fn canada_out(
    of: &Option<canada_year::Assessed>,
    carried: &canada_year::Carry,
) -> canada_year::Carry {
    match of {
        Some(r) => copy_carry(&r.carries),
        None => canada_year::Carry {
            owing: 0,
            ..copy_carry(carried)
        },
    }
}

/// What everyone carries out.
fn all_carried_out(input: &Input, both: &Year) -> Vec<Carry> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        let carried = &input.people[p].carried;
        out.push(Carry {
            us: us::year::carries(&both.us, p, &carried.us),
            canada: canada_out(&both.canada[p], &carried.canada),
        });
        p += 1;
    }
    out
}

/// A year's returns, read from what was reported (`Returns.of`).
pub fn assemble(input: &Input) -> Returns {
    check(input);
    let (reports, investment) = reading::all_reported(input, &input.paid);
    let groups = filing::us_groups(input, &filing::filers(input, true));
    let both = treaty_year::year(
        &input.us_figures,
        &input.canada_rates,
        &groups,
        &residents::residents(input, &reports),
    );
    Returns {
        carried: all_carried_out(input, &both),
        us: both.us,
        canada: both.canada,
        investment,
    }
}

/// What the year refunds of the year before's US tax (`Returns.refund`).
pub fn refund(r: &Returns) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < r.us.len() {
        sum += us::year::refund(&r.us[i]);
        i += 1;
    }
    sum
}

/// The base of the next year's US instalments (`Engine.usBase`).
pub fn us_base(r: &Returns) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < r.us.len() {
        let u = &r.us[i];
        sum += us::paying::prior_year(us::year::due(u), u.agi, us::rates::is_separate(u.filing));
        i += 1;
    }
    sum
}

/// Each country's tax on the returns (`Facts.ofYear`), the US's less what they
/// `refund` of the year before's.
pub fn net_due(r: &Returns, refund: u128) -> (i128, i128) {
    (signed(us_due(r)) - signed(refund), signed(canada_due(r)))
}

fn us_due(r: &Returns) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < r.us.len() {
        sum += us::year::due(&r.us[i]);
        i += 1;
    }
    sum
}

fn canada_due(r: &Returns) -> u128 {
    let mut sum = 0;
    let mut p = 0;
    while p < r.canada.len() {
        sum += match &r.canada[p] {
            Some(c) => canada_year::due(c),
            None => 0,
        };
        p += 1;
    }
    sum
}

/// What a net tax owing this year and the year before is to the next year's
/// instalments (`Engine.canadaBase`).
fn instalment_base(threshold: u128, owing: u128, before: u128) -> u128 {
    if owing <= threshold && before <= threshold {
        0
    } else {
        owing
    }
}

/// The base of the next year's Canadian instalments (`Engine.canadaBase`).
pub fn canada_base(input: &Input, r: &Returns) -> u128 {
    let threshold = input.canada_rates.instalment_threshold;
    let mut sum = 0;
    let mut p = 0;
    while p < r.canada.len() {
        let before = input.people[p].carried.canada.owing;
        sum += match &r.canada[p] {
            Some(c) => instalment_base(threshold, c.carries.owing, before),
            None => 0,
        };
        p += 1;
    }
    sum
}

/// The tax engine: a year's returns and what follows from them
/// (`Engine.Input.assess`).
pub fn assess(input: &Input) -> Assessed {
    settle(input, assemble(input))
}

/// Refunds and instalment bases for returns assembled for this input
/// (`Engine.Input.settle`).
pub fn settle(input: &Input, r: Returns) -> Assessed {
    Assessed {
        refund: refund(&r),
        us_base: us_base(&r),
        canada_base: canada_base(input, &r),
        year: r,
    }
}

/// Nothing carried (`Carry.none`).
pub fn carry_none() -> Carry {
    Carry {
        us: us::year::carry_none(),
        canada: canada_year::carry_none(),
    }
}
