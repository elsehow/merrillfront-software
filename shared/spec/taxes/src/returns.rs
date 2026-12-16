//! A year's returns in both countries (`Law/Returns.lean`), and what they
//! set for the next year (`Law/Engine/Spec.lean`).
//!
//! People are numbered from 0, by their place in `Input::people`; accounts
//! by their place in `Input::wrappers`, and one past the end is ordinary. A
//! list of payments to a person is a list of places in `Input::paid`, and of
//! what a country reads of them, each place with the treaty's description of
//! the payment.

use crate::canada::{self, Return};
use crate::schedule::{forward_both, forward_year, share, Moved as Forwarded};
use crate::treaty::{self, Benefit, Included};
use crate::us::{
    self, basket, carried_year, copy_carried, couple, limit_shares, Baskets, Carried, Category,
    Deferring, Distribution, Exception, Figures, Filing, Losses, Moved, Owed, PerCategory, Plan,
    Received, Recovery, Relief, Totals, Year,
};
use crate::{
    at, copy_list, income_total, min, same_kind, same_source, same_wrapper, shelters, sub, to_nat,
    Date, Facts, Flow, Gift, Income, Item, Kind, Legal, Payment, PerSource, Program, Realized,
    Shelters, Source, Wrapper,
};

/// What one person carries from a year's returns to the next (`Carry`):
/// unused foreign tax in each separate limitation, their investment in each
/// account's contract, by account, Canada's minimum tax carried, earliest
/// year first, their RRSP deduction limit, the wages their 401(k)'s sponsor
/// paid them, their net tax owing to Canada, and their capital losses
/// carried in the US and in Canada.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carry {
    pub foreign: PerCategory<PerSource<Carried>>,
    pub investment: Vec<u128>,
    pub minimum: Vec<u128>,
    pub rrsp_room: u128,
    pub sponsor_wages: u128,
    pub owing: u128,
    pub us_losses: Losses,
    pub canada_losses: u128,
    pub gifts: Vec<u128>,
}

/// What the household chooses of a person's gifts in Canada for the year
/// (`Canada.GiftClaim`): the spouse whose return claims them, `None` for
/// their own, and the most of the gifts it may claim that their own return
/// claims, `None` for all. The default claims their own, all of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GiftClaim {
    pub claimed_by: Option<usize>,
    pub up_to: Option<u128>,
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
    /// The long-term record and the short-term net for the year.
    pub us_gains: Vec<Realized>,
    pub us_short_gain: u64,
    pub us_short_loss: u64,
    /// Net §988 ordinary gain and loss, separate from capital gains and losses.
    pub us_currency_gain: u64,
    pub us_currency_loss: u64,
    pub canada_gains: Vec<Realized>,
    pub carried: Carry,
    pub withheld: u128,
    pub claim: GiftClaim,
}

/// The Canadian value of a payment and its deferral or pre-withdrawal
/// value, when the USD payment has one. A security gift already records its
/// gain in CAD. Its gain is carried over separately from these amounts.
#[derive(Clone, Copy)]
pub struct CanadaAmounts {
    pub amount: u128,
    pub deferral_or_account_value: u128,
}

/// A member's two dated tax-credit quotes, resolved from the payment date
/// or annual average under the respective country's law.
#[derive(Clone, Copy)]
pub struct CreditQuotes {
    pub usd_to_cad: crate::currency::Quote,
    pub cad_to_usd: crate::currency::Quote,
}

/// What the engine is given for a year (`Engine.Input`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub year: u128,
    pub people: Vec<Person>,
    pub wrappers: Vec<Wrapper>,
    pub joint: bool,
    pub joint_before: bool,
    pub us_shelters: Shelters,
    pub canada_shelters: Shelters,
    pub us_figures: Figures,
    pub canada_rates: canada::Rates,
    pub paid: Vec<Payment>,
}

/// A US return (`USReturn`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UsReturn {
    pub members: Vec<usize>,
    pub filing: Filing,
    pub years: Vec<(usize, Received)>,
    pub owed: Owed,
    pub agi: u128,
    pub carried: Vec<(usize, PerCategory<PerSource<(Carried, Moved)>>)>,
    pub losses: Vec<(usize, Losses)>,
}

/// A Canadian return (`CanadaReturn`), with the minimum tax its person
/// carries out and what the year did with it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanadaReturn {
    pub person: usize,
    pub filed: Return,
    pub federal: u128,
    pub provincial: u128,
    pub recovery: u128,
    pub contributions: u128,
    pub carried: Vec<u128>,
    pub moved: Forwarded,
    pub gifts: Vec<u128>,
    pub gifts_moved: Forwarded,
}

/// A year's returns (`Returns`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Returns {
    pub us: Vec<UsReturn>,
    pub canada: Vec<CanadaReturn>,
    pub carried: Vec<Carry>,
}

/// Only the engine constructs a settled year (`Engine.Assessed`).
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assessed {
    pub year: Returns,
    pub refund: u128,
    pub us_base: u128,
    pub canada_base: u128,
    pub carried: Vec<Carry>,
}

/// Something for each kind of income that can arise in the US for a resident
/// of Canada (`Returns.fromUS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FromUs {
    pub wages: u128,
    pub dividends: u128,
    pub pensions: u128,
}

/// All of it (`total fromUS`).
pub fn from_us_total(x: &FromUs) -> u128 {
    x.wages + (x.dividends + (x.pensions + 0))
}

/// Attach the CAD amounts to the same payment identity and flow as the USD
/// row, so both payment views can use one list of indices.
fn canadian_payment(payment: &Payment, ca: &CanadaAmounts) -> Payment {
    let flow = match payment.flow {
        Flow::Income(item, Some(deferral)) => Flow::Income(
            item,
            Some(crate::Deferral {
                plan: deferral.plan,
                amount: ca.deferral_or_account_value,
            }),
        ),
        Flow::Withdrawn(_) => Flow::Withdrawn(ca.deferral_or_account_value),
        other => other,
    };
    Payment {
        person: payment.person,
        date: payment.date,
        account: payment.account,
        amount: ca.amount,
        flow,
    }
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
        Wrapper::Elective => Plan::Employer(Recovery::Ratably(sub(worth, amount))),
        Wrapper::Governmental => Plan::Governmental,
        _ => Plan::Canadian(worth),
    }
}

/// Which kind of plan a member defers wages into (`Wrapper.deferring`).
pub fn deferring(w: Wrapper) -> Option<Deferring> {
    match w {
        Wrapper::Elective => Some(Deferring::Elective),
        Wrapper::Governmental => Some(Deferring::Governmental),
        _ => None,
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
        Flow::Income(i, _) => Some(item_treaty(i)),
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
        Flow::Income(i, _) => Some(i),
        Flow::Earned(i) => Some(i),
        _ => None,
    }
}

/// What a payment from outside defers before tax, and into which kind of plan
/// (`Payment.deferred`).
pub fn deferred_of(wrappers: &Vec<Wrapper>, x: &Payment) -> Option<(Deferring, u128)> {
    match x.flow {
        Flow::Income(_, d) => match d {
            None => None,
            Some(d) => match deferring(wrapper(wrappers, d.plan)) {
                None => None,
                Some(k) => Some((k, min(d.amount, x.amount))),
            },
        },
        _ => None,
    }
}

// What the household gives

/// A person's age at the close of `year` (`Given.age`).
pub fn age(born: &Date, year: u128) -> u128 {
    sub(year, born.year)
}

/// Whether a person has attained 59½ on `date` (`Given.past59`).
pub fn past59(born: &Date, date: &Date) -> bool {
    let months = sub(12 * date.year + date.month, 12 * born.year + born.month);
    714 < months || (months == 714 && born.day <= date.day)
}

// What each person was paid, and where it arises

/// The places of the payments to and from `p` dated in `year`
/// (`Returns.paidTo`).
pub fn paid_to(year: u128, paid: &Vec<Payment>, p: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < paid.len() {
        if paid[i].person == p && paid[i].date.year == year {
            out.push(i);
        }
        i += 1;
    }
    out
}

/// What a country that shelters `s` reads of the payments at `xs`, each with
/// the treaty's description (`Returns.items`).
pub fn items(
    wrappers: &Vec<Wrapper>,
    s: &Shelters,
    paid: &Vec<Payment>,
    xs: &Vec<usize>,
) -> Vec<(usize, treaty::Item)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        match read(wrappers, s, &paid[xs[i]]) {
            None => {}
            Some(item) => out.push((xs[i], item)),
        }
        i += 1;
    }
    out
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

/// Whether two kinds of plan are the same.
pub fn same_deferring(a: Deferring, b: Deferring) -> bool {
    match a {
        Deferring::Elective => match b {
            Deferring::Elective => true,
            Deferring::Governmental => false,
        },
        Deferring::Governmental => match b {
            Deferring::Elective => false,
            Deferring::Governmental => true,
        },
    }
}

/// What the items from the `i`th on pay of items like `item`.
fn gross_from(
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    item: treaty::Item,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let here = if treaty::same_item(xs[i].1, item) {
            paid[xs[i].0].amount
        } else {
            0
        };
        here + gross_from(paid, xs, item, i + 1)
    } else {
        0
    }
}

/// Where an item of a person arises (`Returns.source`).
pub fn source(
    abroad: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    item: treaty::Item,
) -> Source {
    treaty::source(abroad, gross_from(paid, xs, item, 0), item)
}

/// A person's income of kind `k` from source `s`, of the kinds a US return
/// reads as income, from the `i`th item on (`Returns.usIncome`).
fn us_income_from(
    abroad: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    k: Kind,
    s: Source,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let item = xs[i].1;
        let here = if same_kind(treaty::kind(item), k)
            && (same_kind(k, Kind::Wages)
                || same_kind(k, Kind::Interest)
                || same_kind(k, Kind::Dividends))
            && same_source(source(abroad, paid, xs, item), s)
        {
            paid[xs[i].0].amount
        } else {
            0
        };
        here + us_income_from(abroad, paid, xs, k, s, i + 1)
    } else {
        0
    }
}

/// Of a person's dividends from source `s`, the qualified ones, from the
/// `i`th item on (`Returns.usQualified`).
fn us_qualified_from(
    abroad: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    s: Source,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let x = &paid[xs[i].0];
        let item = xs[i].1;
        let qualified = match item_of(x) {
            Some(Item::Dividends(_, _, q)) => q,
            _ => false,
        };
        let here = if qualified
            && same_kind(treaty::kind(item), Kind::Dividends)
            && same_source(source(abroad, paid, xs, item), s)
        {
            x.amount
        } else {
            0
        };
        here + us_qualified_from(abroad, paid, xs, s, i + 1)
    } else {
        0
    }
}

/// The social security benefits §86 reads, from the `i`th item on.
fn us_benefits_from(
    resident: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let here = match xs[i].1 {
            treaty::Item::Benefits(b) => {
                if social_security(treaty::benefit(resident, b)) {
                    paid[xs[i].0].amount
                } else {
                    0
                }
            }
            _ => 0,
        };
        here + us_benefits_from(resident, paid, xs, i + 1)
    } else {
        0
    }
}

/// A person's investment in an account's contract.
pub fn investment_in(investment: &Vec<u128>, account: usize) -> u128 {
    if account < investment.len() {
        investment[account]
    } else {
        0
    }
}

/// A person's retirement distributions in the year, with the investment in
/// each account's contract left after them (`Returns.distributions`).
pub fn distributions(
    wrappers: &Vec<Wrapper>,
    born: &Date,
    abroad: bool,
    resident: bool,
    investment: &Vec<u128>,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
) -> (Vec<Distribution>, Vec<u128>) {
    let mut out = Vec::new();
    let mut investment = copy_list(investment);
    let mut i = 0;
    while i < xs.len() {
        let x = paid[xs[i].0];
        match xs[i].1 {
            treaty::Item::Pensions(us_plan, periodic) => match x.flow {
                Flow::Withdrawn(worth) => {
                    let exception = if past59(born, &x.date) {
                        Some(Exception::Aged)
                    } else {
                        None
                    };
                    let d = Distribution {
                        plan: plan(wrapper(wrappers, x.account), worth, x.amount),
                        amount: x.amount,
                        investment: investment_in(&investment, x.account),
                        exception,
                        category: Category::Passive,
                        source: treaty::source(
                            abroad,
                            x.amount,
                            treaty::Item::Pensions(us_plan, periodic),
                        ),
                    };
                    if x.account < investment.len() {
                        investment[x.account] = sub(investment[x.account], us::excluded(&d));
                    }
                    out.push(d);
                }
                _ => {}
            },
            treaty::Item::Benefits(b) => {
                if annuity(treaty::benefit(resident, b)) {
                    out.push(Distribution {
                        plan: Plan::Benefit,
                        amount: x.amount,
                        investment: 0,
                        exception: None,
                        category: Category::Passive,
                        source: treaty::source(abroad, x.amount, treaty::Item::Benefits(b)),
                    });
                }
            }
            _ => {}
        }
        i += 1;
    }
    (out, investment)
}

/// What the payments at `xs` contributed to accounts of wrapper `w`
/// (`Returns.contributedTo`).
pub fn contributed_to(
    wrappers: &Vec<Wrapper>,
    paid: &Vec<Payment>,
    xs: &Vec<usize>,
    w: Wrapper,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let x = &paid[xs[i]];
        let here = match x.flow {
            Flow::Contributed => {
                if same_wrapper(wrapper(wrappers, x.account), w) {
                    x.amount
                } else {
                    0
                }
            }
            _ => 0,
        };
        here + contributed_to(wrappers, paid, xs, w, i + 1)
    } else {
        0
    }
}

/// What was given, by the payments at `xs` from the `i`th on, in cash only or
/// all of it (`Returns.givenOf`).
pub fn given_of(paid: &Vec<Payment>, xs: &Vec<usize>, cash_only: bool, i: usize) -> u128 {
    if i < xs.len() {
        let x = &paid[xs[i]];
        let here = match x.flow {
            Flow::Given(g) => match g {
                Gift::Cash => x.amount,
                Gift::Securities(_) => {
                    if cash_only {
                        0
                    } else {
                        x.amount
                    }
                }
            },
            _ => 0,
        };
        here + given_of(paid, xs, cash_only, i + 1)
    } else {
        0
    }
}

/// Canada's capital gains, or losses, on the securities given, by the
/// payments at `xs` from the `i`th on (`Returns.donated`).
pub fn donated(paid: &Vec<Payment>, xs: &Vec<usize>, loss: bool, i: usize) -> u128 {
    if i < xs.len() {
        let x = &paid[xs[i]];
        let here = match x.flow {
            Flow::Given(g) => match g {
                Gift::Securities(gain) => {
                    if loss {
                        crate::loss(gain)
                    } else {
                        to_nat(gain)
                    }
                }
                _ => 0,
            },
            _ => 0,
        };
        here + donated(paid, xs, loss, i + 1)
    } else {
        0
    }
}

/// What a person deferred into plans of kind `k` out of wages arising at
/// `s`, from the `i`th item on (`Returns.deferredInto`).
fn deferred_into_from(
    wrappers: &Vec<Wrapper>,
    abroad: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    k: Deferring,
    s: Source,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let item = xs[i].1;
        let here = if same_kind(treaty::kind(item), Kind::Wages)
            && same_source(source(abroad, paid, xs, item), s)
        {
            match deferred_of(wrappers, &paid[xs[i].0]) {
                Some((kind, a)) => {
                    if same_deferring(kind, k) {
                        a
                    } else {
                        0
                    }
                }
                None => 0,
            }
        } else {
            0
        };
        here + deferred_into_from(wrappers, abroad, paid, xs, k, s, i + 1)
    } else {
        0
    }
}

fn us_income_sources(
    abroad: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    k: Kind,
) -> PerSource<u128> {
    PerSource {
        us: us_income_from(abroad, paid, xs, k, Source::Us, 0),
        canada: us_income_from(abroad, paid, xs, k, Source::Canada, 0),
        resourced: us_income_from(abroad, paid, xs, k, Source::Resourced, 0),
    }
}

fn deferred_sources(
    wrappers: &Vec<Wrapper>,
    abroad: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    k: Deferring,
) -> PerSource<u128> {
    PerSource {
        us: deferred_into_from(wrappers, abroad, paid, xs, k, Source::Us, 0),
        canada: deferred_into_from(wrappers, abroad, paid, xs, k, Source::Canada, 0),
        resourced: deferred_into_from(wrappers, abroad, paid, xs, k, Source::Resourced, 0),
    }
}

/// A gain arising at one source.
fn gain_sources(gain: u128, at: Source) -> PerSource<u128> {
    PerSource {
        us: if same_source(at, Source::Us) { gain } else { 0 },
        canada: if same_source(at, Source::Canada) {
            gain
        } else {
            0
        },
        resourced: if same_source(at, Source::Resourced) {
            gain
        } else {
            0
        },
    }
}

/// A person's year as a US return reads it (`Returns.usReceived`).
pub fn us_received(
    input: &Input,
    p: usize,
    xs: &Vec<(usize, treaty::Item)>,
    gain: i128,
    gain_at: Source,
    contributed: u128,
    cash: u128,
) -> Received {
    let person = &input.people[p];
    let abroad = person.facts.status.resident_in_canada;
    let paid = &input.paid;
    Received {
        income: Income {
            wages: us_income_sources(abroad, paid, xs, Kind::Wages),
            interest: us_income_sources(abroad, paid, xs, Kind::Interest),
            dividends: us_income_sources(abroad, paid, xs, Kind::Dividends),
            gains: gain_sources(to_nat(gain), gain_at),
            pensions: us_income_sources(abroad, paid, xs, Kind::Pensions),
            benefits: us_income_sources(abroad, paid, xs, Kind::Benefits),
        },
        qualified: PerSource {
            us: us_qualified_from(abroad, paid, xs, Source::Us, 0),
            canada: us_qualified_from(abroad, paid, xs, Source::Canada, 0),
            resourced: us_qualified_from(abroad, paid, xs, Source::Resourced, 0),
        },
        deferred_elective: deferred_sources(&input.wrappers, abroad, paid, xs, Deferring::Elective),
        deferred_governmental: deferred_sources(
            &input.wrappers,
            abroad,
            paid,
            xs,
            Deferring::Governmental,
        ),
        sponsor_wages: person.carried.sponsor_wages,
        distributions: distributions(
            &input.wrappers,
            &person.born,
            abroad,
            person.facts.status.resident_in_canada,
            &person.carried.investment,
            paid,
            xs,
        )
        .0,
        benefits: us_benefits_from(person.facts.status.resident_in_canada, paid, xs, 0),
        exempt_interest: 0,
        contribution: contributed,
        age: age(&person.born, input.year),
        loss: crate::loss(gain),
        carried: person.carried.us_losses,
        currency_loss: person.us_currency_loss,
        currency_gain: person.us_currency_gain,
        currency_abroad: abroad,
        short_gain: person.us_short_gain,
        short_loss: person.us_short_loss,
        gain_at,
        cash,
    }
}

/// What a US return counts of a member's income of a kind arising in the US
/// (`Returns.usFromUS`).
pub fn us_from_us(m: &Received) -> FromUs {
    FromUs {
        wages: m.income.wages.us,
        dividends: m.income.dividends.us,
        pensions: m.income.pensions.us + us::taxable_us_from(&m.distributions, 0),
    }
}

/// The wages the employer sponsoring a person's 401(k) or 403(b) paid them,
/// by the payments at `xs` (`Returns.sponsoredWages`).
pub fn sponsored_wages(
    wrappers: &Vec<Wrapper>,
    paid: &Vec<Payment>,
    xs: &Vec<usize>,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let x = &paid[xs[i]];
        let here = match x.flow {
            Flow::Income(Item::Wages(_, _), Some(d)) => {
                if same_wrapper(wrapper(wrappers, d.plan), Wrapper::Elective) {
                    x.amount
                } else {
                    0
                }
            }
            _ => 0,
        };
        here + sponsored_wages(wrappers, paid, xs, i + 1)
    } else {
        0
    }
}

// Canada's return's reading of a person

/// What an item is worth in Canada's taxable income (`Returns.canadaAmount`).
pub fn canada_amount(x: &Payment) -> u128 {
    match item_of(x) {
        Some(Item::Dividends(false, eligible, _)) => {
            x.amount
                + if eligible {
                    crate::schedule::rate_of(380000, x.amount)
                } else {
                    crate::schedule::rate_of(150000, x.amount)
                }
        }
        Some(Item::Benefits(Program::SocialSecurity)) => sub(
            x.amount,
            crate::schedule::rate_of(canada::FIFTEEN, x.amount),
        ),
        _ => x.amount,
    }
}

/// Which of a person's items Canada counts in each part of its income.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pick {
    Employment,
    ParentalEi,
    TopUp,
    Arrangement,
    Rrsp,
    Cpp,
    Oas,
    SocialSecurity,
    Interest,
    Eligible,
    Other,
}

/// Whether `pick` counts an item.
pub fn picks(pick: Pick, x: &Payment, item: treaty::Item) -> bool {
    match pick {
        Pick::Employment => match item_of(x) {
            Some(Item::ParentalEi) => false,
            _ => same_kind(treaty::kind(item), Kind::Wages),
        },
        Pick::ParentalEi => matches!(item_of(x), Some(Item::ParentalEi)),
        Pick::TopUp => matches!(item_of(x), Some(Item::QualifyingTopUp)),
        Pick::Arrangement => treaty::same_item(item, treaty::Item::Pensions(true, false)),
        Pick::Rrsp => treaty::same_item(item, treaty::Item::Pensions(false, false)),
        Pick::Cpp => match item_of(x) {
            Some(Item::Benefits(Program::Cpp)) => true,
            _ => false,
        },
        Pick::Oas => match item_of(x) {
            Some(Item::Benefits(Program::Oas)) => true,
            _ => false,
        },
        Pick::SocialSecurity => match item_of(x) {
            Some(Item::Benefits(Program::SocialSecurity)) => true,
            _ => false,
        },
        Pick::Interest => {
            same_kind(treaty::kind(item), Kind::Interest)
                || treaty::same_item(item, treaty::Item::Dividends(true))
        }
        Pick::Eligible => match item_of(x) {
            Some(Item::Dividends(false, true, _)) => true,
            _ => false,
        },
        Pick::Other => match item_of(x) {
            Some(Item::Dividends(false, false, _)) => true,
            _ => false,
        },
    }
}

/// What the items from the `i`th on pay of those `pick` counts
/// (`Returns.amount`).
pub fn picked_from(
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    pick: Pick,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let x = &paid[xs[i].0];
        let here = if picks(pick, x, xs[i].1) { x.amount } else { 0 };
        here + picked_from(paid, xs, pick, i + 1)
    } else {
        0
    }
}

/// A person's income as Canada reads it (`Returns.caIncome`).
pub fn ca_income(
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    gain: i128,
    deducted: u128,
) -> canada::Income {
    canada::Income {
        employment: picked_from(paid, xs, Pick::Employment, 0),
        pension: 0,
        arrangement: picked_from(paid, xs, Pick::Arrangement, 0),
        cpp: picked_from(paid, xs, Pick::Cpp, 0),
        oas: picked_from(paid, xs, Pick::Oas, 0),
        social_security: picked_from(paid, xs, Pick::SocialSecurity, 0),
        rrsp: picked_from(paid, xs, Pick::Rrsp, 0),
        rrif: 0,
        interest: sub(picked_from(paid, xs, Pick::Interest, 0), deducted),
        eligible: picked_from(paid, xs, Pick::Eligible, 0),
        other: picked_from(paid, xs, Pick::Other, 0),
        gains: to_nat(gain),
        losses: crate::loss(gain),
        parental_ei: picked_from(paid, xs, Pick::ParentalEi, 0),
        top_up: picked_from(paid, xs, Pick::TopUp, 0),
    }
}

/// Canada's amounts of the items from the `i`th on of kind `k` arising at
/// `s`.
fn ca_amount_from(
    abroad: bool,
    paid: &Vec<Payment>,
    in_usd: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    k: Kind,
    s: Source,
    i: usize,
) -> u128 {
    if i < xs.len() {
        let item = xs[i].1;
        let here = if same_kind(treaty::kind(item), k)
            && same_source(source(abroad, in_usd, xs, item), s)
        {
            canada_amount(&paid[xs[i].0])
        } else {
            0
        };
        here + ca_amount_from(abroad, paid, in_usd, xs, k, s, i + 1)
    } else {
        0
    }
}

fn ca_base_sources(
    abroad: bool,
    paid: &Vec<Payment>,
    in_usd: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    k: Kind,
    deducted: u128,
) -> PerSource<u128> {
    PerSource {
        us: sub(
            ca_amount_from(abroad, paid, in_usd, xs, k, Source::Us, 0),
            if same_kind(k, Kind::Dividends) {
                deducted
            } else {
                0
            },
        ),
        canada: ca_amount_from(abroad, paid, in_usd, xs, k, Source::Canada, 0),
        resourced: ca_amount_from(abroad, paid, in_usd, xs, k, Source::Resourced, 0),
    }
}

/// Canada's income by kind and source. Both payment views use the same row
/// positions and item identities. Canada reads CAD cash values; the treaty
/// tests gross wages against its USD threshold. Pass the Canadian inclusion
/// remaining after the loss deduction, in the same units as the payments.
pub fn ca_base_at(
    abroad: bool,
    paid: &Vec<Payment>,
    in_usd: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    net_gain: u128,
    gain_at: Source,
    deducted: u128,
) -> Income {
    Income {
        wages: ca_base_sources(abroad, paid, in_usd, xs, Kind::Wages, deducted),
        interest: ca_base_sources(abroad, paid, in_usd, xs, Kind::Interest, deducted),
        dividends: ca_base_sources(abroad, paid, in_usd, xs, Kind::Dividends, deducted),
        gains: gain_sources(net_gain, gain_at),
        pensions: ca_base_sources(abroad, paid, in_usd, xs, Kind::Pensions, deducted),
        benefits: ca_base_sources(abroad, paid, in_usd, xs, Kind::Benefits, deducted),
    }
}

/// Canada's income by kind and source in the common-unit assembler.
pub fn ca_base(
    abroad: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    net_gain: u128,
    gain_at: Source,
    deducted: u128,
) -> Income {
    ca_base_at(abroad, paid, paid, xs, net_gain, gain_at, deducted)
}

// Who files, and how

/// What a country taxes of a person's record of gains in `year`, in the
/// accounts it does not shelter, from the `i`th on (`TaxTreatment.taxed`).
pub fn taxed(
    year: u128,
    s: &Shelters,
    wrappers: &Vec<Wrapper>,
    rs: &Vec<Realized>,
    i: usize,
) -> i128 {
    if i < rs.len() {
        let r = &rs[i];
        let here = if r.date.year == year && !shelters(s, wrapper(wrappers, r.account)) {
            r.gain
        } else {
            0
        };
        here + taxed(year, s, wrappers, rs, i + 1)
    } else {
        0
    }
}

/// A married member or a person with a US ordinary currency result to report.
fn also_files(person: &Person, married: bool, us: bool) -> bool {
    person.facts.member && married
        || us
            && (person.us_currency_gain != 0
                || person.us_currency_loss != 0
                || person.us_short_gain != 0
                || person.us_short_loss != 0)
}

/// Whom a country files for (`Returns.filers`).
pub fn filers(
    people: &Vec<Person>,
    views: &Vec<Legal>,
    paid: &Vec<Vec<usize>>,
    gain: &Vec<i128>,
    us: bool,
) -> Vec<usize> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < people.len() {
        let view = views[p];
        let married = match view.spouse {
            Some(_) => true,
            None => false,
        };
        if view.taxes && (0 < paid[p].len() || gain[p] != 0 || also_files(&people[p], married, us))
        {
            out.push(p);
        }
        p += 1;
    }
    out
}

/// Whether `x` is in `v`.
pub fn contains(v: &Vec<usize>, x: usize) -> bool {
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// The place of `x` in `v`, or its length if it is not there (`List.idxOf`).
pub fn idx_of(v: &Vec<usize>, x: usize) -> usize {
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            return i;
        }
        i += 1;
    }
    v.len()
}

/// A filer's spouse for the US, if they file too.
fn partner(views: &Vec<Legal>, filers: &Vec<usize>, q: usize) -> Option<usize> {
    match views[q].spouse {
        Some(s) => {
            if contains(filers, s) {
                Some(s)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The US's returns for the year (`Returns.usGroups`).
pub fn us_groups(
    views: &Vec<Legal>,
    filers: &Vec<usize>,
    joint: bool,
) -> Vec<(Vec<usize>, Filing)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < filers.len() {
        let p = filers[i];
        match partner(views, filers, p) {
            None => {
                let mut members = Vec::new();
                members.push(p);
                out.push((members, Filing::Other));
            }
            Some(q) => {
                let mutual = match partner(views, filers, q) {
                    Some(r) => r == p,
                    None => false,
                };
                if joint && mutual && q != p {
                    if idx_of(filers, p) < idx_of(filers, q) {
                        let mut members = Vec::new();
                        members.push(p);
                        members.push(q);
                        out.push((members, Filing::Joint));
                    }
                } else {
                    let mut members = Vec::new();
                    members.push(p);
                    out.push((members, Filing::Separate));
                }
            }
        }
        i += 1;
    }
    out
}

/// The place of the first group with `p` in it.
pub fn group_of(groups: &Vec<(Vec<usize>, Filing)>, p: usize) -> Option<usize> {
    let mut i = 0;
    while i < groups.len() {
        if contains(&groups[i].0, p) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The totals of the members' years from the `i`th on, each given
/// (`US.totals`).
pub fn totals_of(each: &Vec<Totals>, members: &Vec<usize>, i: usize) -> Totals {
    if i < members.len() {
        us::add(&each[members[i]], &totals_of(each, members, i + 1))
    } else {
        us::zero()
    }
}

/// The year's per-person figures, in the treaty's order.
struct Year1 {
    /// What each country reads of each person's payments.
    xs_us: Vec<Vec<(usize, treaty::Item)>>,
    /// The places of each person's payments in the year.
    paid: Vec<Vec<usize>>,
    us_gain: Vec<i128>,
    ca_gain: Vec<i128>,
    /// Canada's return of each person, as filed.
    filed: Vec<Return>,
    gain_at: Vec<Source>,
    /// The treaty's credit on each kind arising in the US.
    treaty: Vec<FromUs>,
    /// Canada's tax on each category's income from each source, for §904.
    canada_paid: Vec<Baskets>,
}

/// No quote is the existing common unit. A native amount is converted only
/// after its allocation and within the annual engine's arithmetic bounds.
fn credit_amount(amount: u128, quote: Option<crate::currency::Quote>) -> u128 {
    match quote {
        None => amount,
        Some(q) => crate::currency::convert_positive(amount, q.numerator, q.denominator),
    }
}

/// Canada's tax on a category's income from a source, for §904
/// (`canadaPaid`).
fn canada_paid_on(
    left: &FromUs,
    before: u128,
    base: &Income,
    c: Category,
    s: Source,
    quote: Option<crate::currency::Quote>,
) -> u128 {
    if same_source(s, Source::Us) {
        match c {
            Category::Passive => left.dividends + (left.pensions + 0),
            Category::General => left.wages + 0,
        }
    } else {
        credit_amount(us::tax_on(before, base, c, s), quote)
    }
}

fn canada_paid_sources(
    left: &FromUs,
    before: u128,
    base: &Income,
    c: Category,
    quote: Option<crate::currency::Quote>,
) -> PerSource<u128> {
    PerSource {
        us: canada_paid_on(left, before, base, c, Source::Us, quote),
        canada: canada_paid_on(left, before, base, c, Source::Canada, quote),
        resourced: canada_paid_on(left, before, base, c, Source::Resourced, quote),
    }
}

/// The US tax each person's income arising in the US bears, by kind, at their
/// return's regular tax (`usTax`), from what each person's year would be with
/// their gain arising in Canada (`first`).
fn us_tax(
    input: &Input,
    xs_us: &Vec<Vec<(usize, treaty::Item)>>,
    paid: &Vec<Vec<usize>>,
    us_gain: &Vec<i128>,
    groups: &Vec<(Vec<usize>, Filing)>,
) -> Vec<FromUs> {
    let n = input.people.len();
    let mut totals = Vec::new();
    let mut from = Vec::new();
    let mut p = 0;
    while p < n {
        let contributed = contributed_to(&input.wrappers, &input.paid, &paid[p], Wrapper::Ira, 0);
        let cash = given_of(&input.paid, &paid[p], true, 0);
        let first = us_received(
            input,
            p,
            &xs_us[p],
            us_gain[p],
            Source::Canada,
            contributed,
            cash,
        );
        totals.push(us::member_totals(&input.us_figures.limits, &first));
        from.push(us_from_us(&first));
        p += 1;
    }
    let mut out = Vec::new();
    let mut p = 0;
    while p < n {
        match group_of(groups, p) {
            None => out.push(FromUs {
                wages: 0,
                dividends: 0,
                pensions: 0,
            }),
            Some(g) => {
                let filing = groups[g].1;
                let t = totals_of(&totals, &groups[g].0, 0);
                let regular = us::regular_tax(&input.us_figures, filing, &t);
                // The return's gross income, its gains net of the capital
                // losses that absorb them (s. 126(1)(b)(i), (7)).
                let gross = sub(us::gross(filing, &t), us::absorbed(&t.capital));
                out.push(FromUs {
                    wages: share(regular, from[p].wages, gross),
                    dividends: share(regular, from[p].dividends, gross),
                    pensions: share(regular, from[p].pensions, gross),
                });
            }
        }
        p += 1;
    }
    out
}

/// The amounts and items of kind `k` of a person's arising in the US.
fn from_us_items(
    abroad: bool,
    paid: &Vec<Payment>,
    xs: &Vec<(usize, treaty::Item)>,
    k: Kind,
) -> Vec<(u128, treaty::Item)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        let item = xs[i].1;
        if same_kind(treaty::kind(item), k)
            && same_source(source(abroad, paid, xs, item), Source::Us)
        {
            out.push((paid[xs[i].0].amount, item));
        }
        i += 1;
    }
    out
}

/// What the US would tax a non-citizen on each kind of a person's income
/// arising in the US (`atSource`).
fn at_source(input: &Input, p: usize, xs: &Vec<(usize, treaty::Item)>) -> FromUs {
    let abroad = input.people[p].facts.status.resident_in_canada;
    let married = match input.people[p].us_view.spouse {
        Some(_) => true,
        None => false,
    };
    FromUs {
        wages: treaty::non_citizen_tax(
            &input.us_figures,
            married,
            &from_us_items(abroad, &input.paid, xs, Kind::Wages),
        ),
        dividends: treaty::non_citizen_tax(
            &input.us_figures,
            married,
            &from_us_items(abroad, &input.paid, xs, Kind::Dividends),
        ),
        pensions: treaty::non_citizen_tax(
            &input.us_figures,
            married,
            &from_us_items(abroad, &input.paid, xs, Kind::Pensions),
        ),
    }
}

/// The year's per-person figures, in the treaty's order (`Returns.assemble`'s
/// `let`s, up to `canadaPaid`).
fn year1(input: &Input) -> Year1 {
    year1_at(input, &input.paid, None)
}

fn year1_at(input: &Input, paid_ca: &Vec<Payment>, quotes: Option<&Vec<CreditQuotes>>) -> Year1 {
    let n = input.people.len();
    let mut paid = Vec::new();
    let mut xs_us = Vec::new();
    let mut xs_ca = Vec::new();
    let mut us_gain = Vec::new();
    let mut ca_gain = Vec::new();
    let mut p = 0;
    while p < n {
        let mine = paid_to(input.year, &input.paid, p);
        xs_us.push(items(
            &input.wrappers,
            &input.us_shelters,
            &input.paid,
            &mine,
        ));
        xs_ca.push(items(
            &input.wrappers,
            &input.canada_shelters,
            paid_ca,
            &mine,
        ));
        let lost = donated(paid_ca, &mine, true, 0);
        paid.push(mine);
        us_gain.push(taxed(
            input.year,
            &input.us_shelters,
            &input.wrappers,
            &input.people[p].us_gains,
            0,
        ));
        ca_gain.push(
            taxed(
                input.year,
                &input.canada_shelters,
                &input.wrappers,
                &input.people[p].canada_gains,
                0,
            ) - (lost as i128),
        );
        p += 1;
    }
    let us_views = views(&input.people, true);
    let groups = us_groups(
        &us_views,
        &filers(&input.people, &us_views, &paid, &us_gain, true),
        input.joint,
    );
    let tax = us_tax(input, &xs_us, &paid, &us_gain, &groups);
    let mut filed = Vec::new();
    let mut gain_at = Vec::new();
    let mut treaty_credit = Vec::new();
    let mut canada_paid = Vec::new();
    let mut p = 0;
    while p < n {
        let person = &input.people[p];
        let abroad = person.facts.status.resident_in_canada;
        let xs = &xs_ca[p];
        let (to_ca, to_us) = match quotes {
            None => (None, None),
            Some(quotes) => (Some(quotes[p].usd_to_cad), Some(quotes[p].cad_to_usd)),
        };
        // What Canada credits of the US tax, after s. 20(11), up to the
        // non-citizen tax.
        let source_tax = at_source(input, p, &xs_us[p]);
        let from_us = ca_base_at(abroad, paid_ca, &input.paid, xs, 0, Source::Canada, 0);
        let us_tax = tax[p];
        let ca_from_us = FromUs {
            wages: from_us.wages.us,
            dividends: from_us.dividends.us,
            pensions: from_us.pensions.us,
        };
        let us_tax_cad = FromUs {
            wages: credit_amount(us_tax.wages, to_ca),
            dividends: credit_amount(us_tax.dividends, to_ca),
            pensions: credit_amount(us_tax.pensions, to_ca),
        };
        let source_tax_cad = FromUs {
            wages: credit_amount(source_tax.wages, to_ca),
            dividends: credit_amount(source_tax.dividends, to_ca),
            pensions: credit_amount(source_tax.pensions, to_ca),
        };
        let deducted = canada::over_fifteen(Kind::Wages, ca_from_us.wages, us_tax_cad.wages)
            + (canada::over_fifteen(Kind::Dividends, ca_from_us.dividends, us_tax_cad.dividends)
                + (canada::over_fifteen(Kind::Pensions, ca_from_us.pensions, us_tax_cad.pensions)
                    + 0));
        let creditable = FromUs {
            wages: min(
                canada::non_business_income_tax(Kind::Wages, ca_from_us.wages, us_tax_cad.wages, 0),
                source_tax_cad.wages,
            ),
            dividends: min(
                canada::non_business_income_tax(
                    Kind::Dividends,
                    ca_from_us.dividends,
                    us_tax_cad.dividends,
                    0,
                ),
                source_tax_cad.dividends,
            ),
            pensions: min(
                canada::non_business_income_tax(
                    Kind::Pensions,
                    ca_from_us.pensions,
                    us_tax_cad.pensions,
                    0,
                ),
                source_tax_cad.pensions,
            ),
        };
        let rrsp = contributed_to(&input.wrappers, paid_ca, &paid[p], Wrapper::Rrsp, 0);
        let x = Return {
            income: ca_income(paid_ca, xs, ca_gain[p], deducted),
            aged: 65 <= age(&person.born, input.year),
            rrsp_deduction: canada::deduction(rrsp, rrsp, person.carried.rrsp_room),
            foreign: sub(from_us_total(&ca_from_us), deducted),
            foreign_tax: from_us_total(&creditable),
            carried: crate::list_sum(&person.carried.minimum, 0),
            net_capital_losses: person.carried.canada_losses,
            gifts: claimed_gifts(&input.people, paid_ca, &paid, p),
            donated: donated(paid_ca, &paid[p], false, 0),
            // A filer is alive during the year. Member records survival at year end.
            death_year: !person.facts.member,
        };
        let mut untaxed = x;
        untaxed.foreign_tax = 0;
        let b = canada::return_tax(&input.canada_rates, &untaxed);
        let a = canada::return_tax(&input.canada_rates, &x);
        // Allocate Canadian tax only to the inclusion left after carried losses.
        // The annual share estimates tax paid on the gain for §865(g)(2).
        let net_gain = sub(canada::capital(&x.income), canada::loss_deduction(&x));
        let whole = income_total(&ca_base_at(
            abroad,
            paid_ca,
            &input.paid,
            xs,
            net_gain,
            Source::Canada,
            deducted,
        ));
        let at = treaty::source(
            abroad,
            to_nat(us_gain[p] + person.us_short_gain as i128 - person.us_short_loss as i128),
            treaty::Item::Gains(credit_amount(share(b, net_gain, whole), to_us)),
        );
        let base = ca_base_at(abroad, paid_ca, &input.paid, xs, net_gain, at, deducted);
        // The treaty's credits on each kind arising in the US.
        let total = income_total(&base);
        let canada_on = FromUs {
            wages: credit_amount(share(b, base.wages.us, total), to_us),
            dividends: credit_amount(share(b, base.dividends.us, total), to_us),
            pensions: credit_amount(share(b, base.pensions.us, total), to_us),
        };
        let all = from_us_total(&creditable);
        let credited = FromUs {
            wages: credit_amount(share(sub(b, a), creditable.wages, all), to_us),
            dividends: credit_amount(share(sub(b, a), creditable.dividends, all), to_us),
            pensions: credit_amount(share(sub(b, a), creditable.pensions, all), to_us),
        };
        treaty_credit.push(FromUs {
            wages: treaty::us_credit(
                us_tax.wages,
                source_tax.wages,
                canada_on.wages,
                credited.wages,
            ),
            dividends: treaty::us_credit(
                us_tax.dividends,
                source_tax.dividends,
                canada_on.dividends,
                credited.dividends,
            ),
            pensions: treaty::us_credit(
                us_tax.pensions,
                source_tax.pensions,
                canada_on.pensions,
                credited.pensions,
            ),
        });
        let left = FromUs {
            wages: treaty::leftover(
                us_tax.wages,
                source_tax.wages,
                canada_on.wages,
                credited.wages,
            ),
            dividends: treaty::leftover(
                us_tax.dividends,
                source_tax.dividends,
                canada_on.dividends,
                credited.dividends,
            ),
            pensions: treaty::leftover(
                us_tax.pensions,
                source_tax.pensions,
                canada_on.pensions,
                credited.pensions,
            ),
        };
        canada_paid.push(PerCategory {
            passive: canada_paid_sources(&left, b, &base, Category::Passive, to_us),
            general: canada_paid_sources(&left, b, &base, Category::General, to_us),
        });
        filed.push(x);
        gain_at.push(at);
        p += 1;
    }
    Year1 {
        xs_us,
        paid,
        us_gain,
        ca_gain,
        filed,
        gain_at,
        treaty: treaty_credit,
        canada_paid,
    }
}

/// What each country reads of each person.
fn views(people: &Vec<Person>, us: bool) -> Vec<Legal> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < people.len() {
        out.push(if us {
            people[p].us_view
        } else {
            people[p].canada_view
        });
        p += 1;
    }
    out
}

/// The year's US return of each member of a group (`received`).
fn received_of(input: &Input, y: &Year1, p: usize) -> Received {
    let contributed = contributed_to(&input.wrappers, &input.paid, &y.paid[p], Wrapper::Ira, 0);
    let cash = given_of(&input.paid, &y.paid[p], true, 0);
    us_received(
        input,
        p,
        &y.xs_us[p],
        y.us_gain[p],
        y.gain_at[p],
        contributed,
        cash,
    )
}

/// The limit on a category's income from a source (`limit`).
fn limit_on(
    regular: u128,
    taxable: u128,
    filing: Filing,
    t: &Totals,
    c: Category,
    s: Source,
) -> u128 {
    if same_source(s, Source::Us) {
        0
    } else {
        share(regular, us::bears(filing, t, taxable, c, s), taxable)
    }
}

/// The foreign tax paid on a member's category's income from a source, US
/// tax among Canada's (`paidOn`).
fn paid_on(canada_paid: &Baskets, c: Category, s: Source) -> u128 {
    if same_source(s, Source::Us) {
        0
    } else {
        basket(canada_paid, c, s)
            + if same_source(s, Source::Canada) {
                basket(canada_paid, c, Source::Us)
            } else {
                0
            }
    }
}

/// What the year does with one member's carried tax in a category from a
/// source (`carriedOn`, one member).
fn carried_one(carried: &Carried, limit: u128, paid: u128) -> (Carried, Moved) {
    carried_year(
        carried,
        &Year {
            limit,
            paid,
            relief: Relief::Credit,
        },
    )
}

/// What the year does with two spouses' carried tax in a category from a
/// source (`carriedOn`, two members).
fn carried_two(
    a: &Carried,
    b: &Carried,
    limit: u128,
    income_a: u128,
    income_b: u128,
    paid_a: u128,
    paid_b: u128,
    joint_before: bool,
) -> ((Carried, Moved), (Carried, Moved)) {
    let shares = limit_shares(limit, income_a, income_b);
    let ((ca, cb), (ma, mb)) = couple(
        a,
        b,
        &Year {
            limit: shares.0,
            paid: paid_a,
            relief: Relief::Credit,
        },
        &Year {
            limit: shares.1,
            paid: paid_b,
            relief: Relief::Credit,
        },
        true,
        joint_before,
    );
    ((ca, ma), (cb, mb))
}

/// What each member of a US return carries out of the capital losses `out`
/// it carries out, each member's totals in `each` (`lossesOn`).
fn losses_on(members: &Vec<usize>, out: &Losses, each: &Vec<Totals>) -> Vec<(usize, Losses)> {
    let mut v = Vec::new();
    if members.len() == 1 {
        v.push((members[0], *out));
    } else if members.len() == 2 {
        let (a, b) = us::split(out, &each[members[0]].capital, &each[members[1]].capital);
        v.push((members[0], a));
        v.push((members[1], b));
    }
    v
}

/// Split an admitted foreign gain between two passive baskets after
/// domestic loss reduction. Round the Canadian share down and conserve the
/// remaining cent in the treaty basket. The caller supplies the section 904
/// weights and a total no greater than their sum.
pub fn canadian_part(admitted: u128, canada: u128, total: u128) -> u128 {
    share(admitted, canada, total)
}

/// Treas. Reg. §1.865-2(a)(3)(i). The highest rate is in millionths.
pub fn foreign_stock_loss(abroad: bool, taxable: bool, highest: u32) -> bool {
    abroad && taxable && highest >= 100_000
}

/// §1.904(b)-1(a)(1). Only an excess of net foreign gain over worldwide
/// net gain reduces positive categories. Domestic loss is already net.
pub fn stock_reduction(gains: u128, foreign_loss: u128, domestic_loss: u128) -> u128 {
    min(sub(gains, foreign_loss), domestic_loss)
}

pub mod sales;

/// Only the income used by the foreign tax credit changes. The annual
/// capital character, taxable base and investment income are unchanged.
fn assign_basis(each: &mut Vec<Totals>, members: &Vec<usize>, baskets: &Vec<Baskets>) {
    let mut i = 0;
    while i < members.len() {
        let p = members[i];
        each[p].foreign = baskets[p];
        i += 1;
    }
}

/// One group's US return (`usReturns`' body).
fn us_return(
    input: &Input,
    y: &Year1,
    members: &Vec<usize>,
    filing: Filing,
    assigned: Option<&Vec<Baskets>>,
) -> UsReturn {
    let mut years = Vec::new();
    let mut each = Vec::new();
    let n = input.people.len();
    let mut p = 0;
    while p < n {
        each.push(us::zero());
        p += 1;
    }
    let mut i = 0;
    while i < members.len() {
        let m = members[i];
        let r = received_of(input, y, m);
        each[m] = us::member_totals(&input.us_figures.limits, &r);
        years.push((m, r));
        i += 1;
    }
    if let Some(baskets) = assigned {
        assign_basis(&mut each, members, baskets);
    }
    let t = totals_of(&each, members, 0);
    let regular = us::regular_tax(&input.us_figures, filing, &t);
    let taxable = us::taxable_income(&input.us_figures, filing, &t);
    let carried = carried_on(input, y, members, &each, regular, taxable, filing, &t);
    let paid = PerCategory {
        passive: paid_sources(y, members, &carried, Category::Passive),
        general: paid_sources(y, members, &carried, Category::General),
    };
    let mut credit = 0;
    let mut i = 0;
    while i < members.len() {
        credit += from_us_total(&y.treaty[members[i]]);
        i += 1;
    }
    UsReturn {
        members: copy_members(members),
        filing,
        years,
        owed: us::owed(&input.us_figures, filing, &t, &paid, credit),
        agi: us::agi(filing, &t),
        carried,
        losses: losses_on(
            members,
            &us::losses_out(&input.us_figures, filing, &t),
            &each,
        ),
    }
}

fn copy_members(v: &Vec<usize>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < v.len() {
        out.push(v[i]);
        i += 1;
    }
    out
}

/// The foreign tax on a category's income from each source the group's
/// return credits: Canada's on each member's, and each member's carried tax
/// absorbed (`paid`).
fn paid_sources(
    y: &Year1,
    members: &Vec<usize>,
    carried: &Vec<(usize, PerCategory<PerSource<(Carried, Moved)>>)>,
    c: Category,
) -> PerSource<u128> {
    PerSource {
        us: paid_in(y, members, carried, c, Source::Us),
        canada: paid_in(y, members, carried, c, Source::Canada),
        resourced: paid_in(y, members, carried, c, Source::Resourced),
    }
}

fn paid_in(
    y: &Year1,
    members: &Vec<usize>,
    carried: &Vec<(usize, PerCategory<PerSource<(Carried, Moved)>>)>,
    c: Category,
    s: Source,
) -> u128 {
    let mut canada = 0;
    let mut i = 0;
    while i < members.len() {
        canada += basket(&y.canada_paid[members[i]], c, s);
        i += 1;
    }
    let mut absorbed = 0;
    let mut i = 0;
    while i < carried.len() {
        absorbed += at(in_category_pair(&carried[i].1, c), s).1.absorbed;
        i += 1;
    }
    canada + absorbed
}

fn in_category_pair(
    x: &PerCategory<PerSource<(Carried, Moved)>>,
    c: Category,
) -> &PerSource<(Carried, Moved)> {
    us::in_category(x, c)
}

/// What the year does with each member's carried tax on a return
/// (`Returns.carriedOn`).
fn carried_on(
    input: &Input,
    y: &Year1,
    members: &Vec<usize>,
    each: &Vec<Totals>,
    regular: u128,
    taxable: u128,
    filing: Filing,
    t: &Totals,
) -> Vec<(usize, PerCategory<PerSource<(Carried, Moved)>>)> {
    let mut out = Vec::new();
    if members.len() == 1 {
        let a = members[0];
        let ca = &input.people[a].carried.foreign;
        let pa = &y.canada_paid[a];
        out.push((
            a,
            PerCategory {
                passive: PerSource {
                    us: carried_one(
                        &ca.passive.us,
                        limit_on(regular, taxable, filing, t, Category::Passive, Source::Us),
                        paid_on(pa, Category::Passive, Source::Us),
                    ),
                    canada: carried_one(
                        &ca.passive.canada,
                        limit_on(
                            regular,
                            taxable,
                            filing,
                            t,
                            Category::Passive,
                            Source::Canada,
                        ),
                        paid_on(pa, Category::Passive, Source::Canada),
                    ),
                    resourced: carried_one(
                        &ca.passive.resourced,
                        limit_on(
                            regular,
                            taxable,
                            filing,
                            t,
                            Category::Passive,
                            Source::Resourced,
                        ),
                        paid_on(pa, Category::Passive, Source::Resourced),
                    ),
                },
                general: PerSource {
                    us: carried_one(
                        &ca.general.us,
                        limit_on(regular, taxable, filing, t, Category::General, Source::Us),
                        paid_on(pa, Category::General, Source::Us),
                    ),
                    canada: carried_one(
                        &ca.general.canada,
                        limit_on(
                            regular,
                            taxable,
                            filing,
                            t,
                            Category::General,
                            Source::Canada,
                        ),
                        paid_on(pa, Category::General, Source::Canada),
                    ),
                    resourced: carried_one(
                        &ca.general.resourced,
                        limit_on(
                            regular,
                            taxable,
                            filing,
                            t,
                            Category::General,
                            Source::Resourced,
                        ),
                        paid_on(pa, Category::General, Source::Resourced),
                    ),
                },
            },
        ));
    } else if members.len() == 2 {
        let a = members[0];
        let b = members[1];
        let jb = input.joint_before;
        let (pu_a, pu_b) = two(
            input,
            y,
            a,
            b,
            each,
            regular,
            taxable,
            filing,
            t,
            Category::Passive,
            Source::Us,
            jb,
        );
        let (pc_a, pc_b) = two(
            input,
            y,
            a,
            b,
            each,
            regular,
            taxable,
            filing,
            t,
            Category::Passive,
            Source::Canada,
            jb,
        );
        let (pr_a, pr_b) = two(
            input,
            y,
            a,
            b,
            each,
            regular,
            taxable,
            filing,
            t,
            Category::Passive,
            Source::Resourced,
            jb,
        );
        let (gu_a, gu_b) = two(
            input,
            y,
            a,
            b,
            each,
            regular,
            taxable,
            filing,
            t,
            Category::General,
            Source::Us,
            jb,
        );
        let (gc_a, gc_b) = two(
            input,
            y,
            a,
            b,
            each,
            regular,
            taxable,
            filing,
            t,
            Category::General,
            Source::Canada,
            jb,
        );
        let (gr_a, gr_b) = two(
            input,
            y,
            a,
            b,
            each,
            regular,
            taxable,
            filing,
            t,
            Category::General,
            Source::Resourced,
            jb,
        );
        out.push((
            a,
            PerCategory {
                passive: PerSource {
                    us: pu_a,
                    canada: pc_a,
                    resourced: pr_a,
                },
                general: PerSource {
                    us: gu_a,
                    canada: gc_a,
                    resourced: gr_a,
                },
            },
        ));
        out.push((
            b,
            PerCategory {
                passive: PerSource {
                    us: pu_b,
                    canada: pc_b,
                    resourced: pr_b,
                },
                general: PerSource {
                    us: gu_b,
                    canada: gc_b,
                    resourced: gr_b,
                },
            },
        ));
    }
    out
}

/// Two spouses' year in one category from one source.
fn two(
    input: &Input,
    y: &Year1,
    a: usize,
    b: usize,
    each: &Vec<Totals>,
    regular: u128,
    taxable: u128,
    filing: Filing,
    t: &Totals,
    c: Category,
    s: Source,
    joint_before: bool,
) -> ((Carried, Moved), (Carried, Moved)) {
    carried_two(
        at(us::in_category(&input.people[a].carried.foreign, c), s),
        at(us::in_category(&input.people[b].carried.foreign, c), s),
        limit_on(regular, taxable, filing, t, c, s),
        basket(&each[a].foreign, c, s),
        basket(&each[b].foreign, c, s),
        paid_on(&y.canada_paid[a], c, s),
        paid_on(&y.canada_paid[b], c, s),
        joint_before,
    )
}

fn copy_foreign(f: &PerCategory<PerSource<Carried>>) -> PerCategory<PerSource<Carried>> {
    PerCategory {
        passive: PerSource {
            us: copy_carried(&f.passive.us),
            canada: copy_carried(&f.passive.canada),
            resourced: copy_carried(&f.passive.resourced),
        },
        general: PerSource {
            us: copy_carried(&f.general.us),
            canada: copy_carried(&f.general.canada),
            resourced: copy_carried(&f.general.resourced),
        },
    }
}

fn carried_out_of(f: &PerCategory<PerSource<(Carried, Moved)>>) -> PerCategory<PerSource<Carried>> {
    PerCategory {
        passive: PerSource {
            us: copy_carried(&f.passive.us.0),
            canada: copy_carried(&f.passive.canada.0),
            resourced: copy_carried(&f.passive.resourced.0),
        },
        general: PerSource {
            us: copy_carried(&f.general.us.0),
            canada: copy_carried(&f.general.canada.0),
            resourced: copy_carried(&f.general.resourced.0),
        },
    }
}

/// The place of the first entry for `p` in a return's members' carried tax.
fn entry_of<T>(c: &Vec<(usize, T)>, p: usize) -> Option<usize> {
    let mut j = 0;
    while j < c.len() {
        if c[j].0 == p {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// What a person carries out of the US returns: what the first entry for
/// them says, or what they carried in.
fn foreign_out(
    us_returns: &Vec<UsReturn>,
    p: usize,
    carried: &PerCategory<PerSource<Carried>>,
) -> PerCategory<PerSource<Carried>> {
    let mut i = 0;
    while i < us_returns.len() {
        match entry_of(&us_returns[i].carried, p) {
            Some(j) => return carried_out_of(&us_returns[i].carried[j].1),
            None => {}
        }
        i += 1;
    }
    copy_foreign(carried)
}

/// The capital losses a person carries out of the US returns: what the
/// first entry for them says, or what they carried in.
fn losses_out_of(us_returns: &Vec<UsReturn>, p: usize, carried: &Losses) -> Losses {
    let mut i = 0;
    while i < us_returns.len() {
        match entry_of(&us_returns[i].losses, p) {
            Some(j) => return us_returns[i].losses[j].1,
            None => {}
        }
        i += 1;
    }
    *carried
}

/// The place of the first Canadian return of `p`.
fn canada_of(canada: &Vec<CanadaReturn>, p: usize) -> Option<usize> {
    let mut i = 0;
    while i < canada.len() {
        if canada[i].person == p {
            return Some(i);
        }
        i += 1;
    }
    None
}

// Whose return claims each person's gifts in Canada

/// Whether `spouse` names `p` (`spouse == some p`).
pub fn names(spouse: Option<usize>, p: usize) -> bool {
    match spouse {
        Some(s) => s == p,
        None => false,
    }
}

/// Whether `p` and `s` may claim each other's gifts (`Returns.giftSpouses`).
pub fn gift_spouses(people: &Vec<Person>, p: usize, s: usize) -> bool {
    let a = &people[p];
    let b = &people[s];
    names(a.canada_view.spouse, s)
        && names(b.canada_view.spouse, p)
        && a.canada_view.taxes
        && b.canada_view.taxes
        && a.facts.member
        && b.facts.member
}

/// Whose return claims `q`'s gifts (`Returns.claimant`).
pub fn claimant(people: &Vec<Person>, q: usize) -> usize {
    match people[q].claim.claimed_by {
        Some(s) => {
            if gift_spouses(people, q, s) {
                s
            } else {
                q
            }
        }
        None => q,
    }
}

/// The spouse whose gifts `c`'s return claims (`Returns.partnerOf`).
pub fn partner_of(people: &Vec<Person>, c: usize) -> Option<usize> {
    match people[c].canada_view.spouse {
        Some(s) => {
            if s != c && claimant(people, s) == c {
                Some(s)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The gifts of `q` a return may claim (`Returns.giftsOf`): what they carry
/// in, and what they gave in the year.
pub fn gifts_of(
    people: &Vec<Person>,
    all: &Vec<Payment>,
    paid: &Vec<Vec<usize>>,
    q: usize,
) -> (Vec<u128>, u128) {
    (
        crate::copy_list(&people[q].carried.gifts),
        given_of(all, &paid[q], false, 0),
    )
}

/// The gifts `c`'s return may claim of its own person (`Returns.ownGifts`).
pub fn own_gifts(
    people: &Vec<Person>,
    all: &Vec<Payment>,
    paid: &Vec<Vec<usize>>,
    c: usize,
) -> (Vec<u128>, u128) {
    if claimant(people, c) == c {
        gifts_of(people, all, paid, c)
    } else {
        (zeros(5), 0)
    }
}

/// The gifts `c`'s return may claim of its spouse (`Returns.partnerGifts`).
pub fn partner_gifts(
    people: &Vec<Person>,
    all: &Vec<Payment>,
    paid: &Vec<Vec<usize>>,
    c: usize,
) -> (Vec<u128>, u128) {
    match partner_of(people, c) {
        Some(s) => gifts_of(people, all, paid, s),
        None => (zeros(5), 0),
    }
}

/// The gifts `c`'s return claims (`Returns.claimedGifts`).
pub fn claimed_gifts(
    people: &Vec<Person>,
    all: &Vec<Payment>,
    paid: &Vec<Vec<usize>>,
    c: usize,
) -> u128 {
    let own = own_gifts(people, all, paid, c);
    let other = partner_gifts(people, all, paid, c);
    let may = crate::list_sum(&own.0, 0) + own.1 + (crate::list_sum(&other.0, 0) + other.1);
    match people[c].claim.up_to {
        Some(u) => min(u, may),
        None => may,
    }
}

/// What `q` carries out of their gifts, and what the year did with them
/// (`Returns.giftsOut`).
pub fn gifts_out(
    people: &Vec<Person>,
    all: &Vec<Payment>,
    paid: &Vec<Vec<usize>>,
    rates: &canada::Rates,
    filed: &Vec<Return>,
    q: usize,
) -> (Vec<u128>, Forwarded) {
    let c = claimant(people, q);
    let own = own_gifts(people, all, paid, c);
    let other = partner_gifts(people, all, paid, c);
    let (mine, theirs) = forward_both(
        &own.0,
        &other.0,
        canada::total_gifts(rates, &filed[c]),
        own.1,
        other.1,
    );
    if q == c {
        mine
    } else {
        theirs
    }
}

/// A year's returns (`Returns.assemble`).
pub fn assemble(input: &Input) -> Returns {
    let y = year1(input);
    assemble_from(input, &input.paid, &y, None)
}

/// Assemble returns from paired payments and selected native-currency
/// credit quotes. Misaligned inputs and zero quote terms are refused. The
/// USD rows determine dates, account identities and flow classifications;
/// both countries compute their returns in their own units.
pub fn assemble_native(
    input: &Input,
    ca_amounts: &Vec<CanadaAmounts>,
    quotes: &Vec<CreditQuotes>,
) -> Option<Returns> {
    if input.paid.len() != ca_amounts.len() || input.people.len() != quotes.len() {
        return None;
    }
    let mut i = 0;
    while i < quotes.len() {
        let q = quotes[i];
        if q.usd_to_cad.numerator == 0
            || q.usd_to_cad.denominator == 0
            || q.cad_to_usd.numerator == 0
            || q.cad_to_usd.denominator == 0
        {
            return None;
        }
        i += 1;
    }
    let mut paid_ca = Vec::new();
    let mut i = 0;
    while i < ca_amounts.len() {
        paid_ca.push(canadian_payment(&input.paid[i], &ca_amounts[i]));
        i += 1;
    }
    let y = year1_at(input, &paid_ca, Some(quotes));
    Some(assemble_from(input, &paid_ca, &y, None))
}

/// File the returns and carry the year out from its assessed treaty stage.
/// Canadian gifts use the Canadian payment view, and US carries use USD.
fn assemble_from(
    input: &Input,
    canadian_payments: &Vec<Payment>,
    y: &Year1,
    assigned: Option<&Vec<Baskets>>,
) -> Returns {
    let us_views = views(&input.people, true);
    let ca_views = views(&input.people, false);
    let groups = us_groups(
        &us_views,
        &filers(&input.people, &us_views, &y.paid, &y.us_gain, true),
        input.joint,
    );
    let mut us_returns = Vec::new();
    let mut g = 0;
    while g < groups.len() {
        us_returns.push(us_return(input, y, &groups[g].0, groups[g].1, assigned));
        g += 1;
    }
    let ca_filers = filers(&input.people, &ca_views, &y.paid, &y.ca_gain, false);
    let mut ca_returns = Vec::new();
    let mut i = 0;
    while i < ca_filers.len() {
        let p = ca_filers[i];
        let x = &y.filed[p];
        let (left, moved) = forward_year(
            &input.people[p].carried.minimum,
            canada::carry_room(&input.canada_rates, x),
            canada::additional_tax(&input.canada_rates, x),
        );
        let (gifts, gifts_moved) = gifts_out(
            &input.people,
            canadian_payments,
            &y.paid,
            &input.canada_rates,
            &y.filed,
            p,
        );
        ca_returns.push(CanadaReturn {
            person: p,
            filed: *x,
            federal: canada::federal(&input.canada_rates, x),
            provincial: canada::provincial(&input.canada_rates, x),
            recovery: canada::recovery(&input.canada_rates, x),
            contributions: canada::contributions(
                &input.canada_rates.payroll,
                x.income.employment,
                x.income.top_up,
            ),
            carried: left,
            moved,
            gifts,
            gifts_moved,
        });
        i += 1;
    }
    let mut carried = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        let person = &input.people[p];
        let mine = canada_of(&ca_returns, p);
        carried.push(Carry {
            foreign: foreign_out(&us_returns, p, &person.carried.foreign),
            investment: distributions(
                &input.wrappers,
                &person.born,
                person.facts.status.resident_in_canada,
                person.facts.status.resident_in_canada,
                &person.carried.investment,
                &input.paid,
                &y.xs_us[p],
            )
            .1,
            minimum: match mine {
                Some(i) => copy_list(&ca_returns[i].carried),
                None => copy_list(&person.carried.minimum),
            },
            rrsp_room: match mine {
                Some(i) => {
                    let x = &ca_returns[i].filed;
                    sub(person.carried.rrsp_room, x.rrsp_deduction)
                        + canada::new_room(input.canada_rates.rrsp_limit, x.income.employment, 0)
                }
                None => person.carried.rrsp_room,
            },
            sponsor_wages: sponsored_wages(&input.wrappers, &input.paid, &y.paid[p], 0),
            owing: 0,
            us_losses: losses_out_of(&us_returns, p, &person.carried.us_losses),
            canada_losses: match mine {
                Some(i) => canada::losses_out(&ca_returns[i].filed),
                None => person.carried.canada_losses,
            },
            gifts: match mine {
                Some(i) => copy_list(&ca_returns[i].gifts),
                None => copy_list(&person.carried.gifts),
            },
        });
        p += 1;
    }
    Returns {
        us: us_returns,
        canada: ca_returns,
        carried,
    }
}

/// What the year refunds of the year before's US tax (`Returns.refund`).
pub fn refund(r: &Returns) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < r.us.len() {
        let c = &r.us[i].carried;
        let mut j = 0;
        while j < c.len() {
            let x = &c[j].1;
            sum += x.passive.canada.1.back
                + (x.passive.resourced.1.back
                    + (x.general.canada.1.back + (x.general.resourced.1.back + 0)));
            j += 1;
        }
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
        sum += us::prior_year(us::owed_total(&u.owed), u.agi, us::is_separate(u.filing));
        i += 1;
    }
    sum
}

/// What a person owes Canada for the year, net (`Engine.canadaOwing`).
pub fn canada_owing(input: &Input, c: &CanadaReturn) -> u128 {
    sub(
        c.federal + c.provincial + c.recovery,
        input.people[c.person].withheld,
    )
}

/// The base of the next year's Canadian instalments (`Engine.canadaBase`).
pub fn canada_base(input: &Input, r: &Returns) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < r.canada.len() {
        let c = &r.canada[i];
        let owing = canada_owing(input, c);
        let threshold = input.canada_rates.instalment_threshold;
        let exempt = owing <= threshold && input.people[c.person].carried.owing <= threshold;
        sum += if exempt { 0 } else { owing };
        i += 1;
    }
    sum
}

fn copy_carry(c: &Carry, owing: u128) -> Carry {
    Carry {
        foreign: copy_foreign(&c.foreign),
        investment: copy_list(&c.investment),
        minimum: copy_list(&c.minimum),
        rrsp_room: c.rrsp_room,
        sponsor_wages: c.sponsor_wages,
        owing,
        us_losses: c.us_losses,
        canada_losses: c.canada_losses,
        gifts: copy_list(&c.gifts),
    }
}

/// The tax engine: a year's returns and what follows from them
/// (`Engine.Input.assess`).
pub fn assess(input: &Input) -> Assessed {
    settle(input, assemble(input))
}

/// Refunds, instalment bases and carry for returns assembled for this input
/// (`Engine.Input.settle`). The caller supplies one carry per person and
/// at most one Canadian return per person.
pub fn settle(input: &Input, r: Returns) -> Assessed {
    let mut carried = Vec::new();
    let mut p = 0;
    while p < r.carried.len() {
        let owing = match canada_of(&r.canada, p) {
            Some(i) => canada_owing(input, &r.canada[i]),
            None => 0,
        };
        carried.push(copy_carry(&r.carried[p], owing));
        p += 1;
    }
    let refund = refund(&r);
    let us_base = us_base(&r);
    let canada_base = canada_base(input, &r);
    Assessed {
        year: r,
        refund,
        us_base,
        canada_base,
        carried,
    }
}

/// Nothing carried (`Carry.none`), for an input with `accounts` accounts.
pub fn carry_none(accounts: usize) -> Carry {
    let none = Carried {
        left: zeros(10),
        room: 0,
    };
    let mut investment = Vec::new();
    let mut i = 0;
    while i < accounts {
        investment.push(0);
        i += 1;
    }
    Carry {
        foreign: PerCategory {
            passive: PerSource {
                us: copy_carried(&none),
                canada: copy_carried(&none),
                resourced: copy_carried(&none),
            },
            general: PerSource {
                us: copy_carried(&none),
                canada: copy_carried(&none),
                resourced: copy_carried(&none),
            },
        },
        investment,
        minimum: zeros(7),
        rrsp_room: 0,
        sponsor_wages: 0,
        owing: 0,
        us_losses: Losses { short: 0, long: 0 },
        canada_losses: 0,
        gifts: zeros(5),
    }
}

/// `n` zeros.
pub fn zeros(n: usize) -> Vec<u128> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(0);
        i += 1;
    }
    out
}
