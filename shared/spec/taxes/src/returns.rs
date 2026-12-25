//! A year's returns in both countries (`Law/Returns.lean`), and what they
//! set for the next year (`Law/Engine/Spec.lean`).
//!
//! People are numbered from 0, by their place in `Input::people`; accounts
//! by their place in `Input::wrappers`, and one past the end is ordinary. The
//! modules follow the law's stages: what was reported of each person
//! (`reading`), who files (`filing`), each person's year up to their sales
//! (`treaty_stage`, `gifts`), their sales and the treaty's credits (`sales`),
//! the US returns (`us_returns`), and the Canadian returns and what each
//! person carries out (`carrying`).

use crate::canada::{self, Return};
use crate::schedule::{share, Moved as Forwarded};
use crate::treaty::{self, Benefit, Included};
use crate::us::{
    self, Carried, Deferring, Figures, Filing, Losses, Moved, Owed, PerCategory, Plan, Received,
    Recovery,
};
use crate::{
    copy_list, min, shelters, signed, sub, Date, Facts, Flow, Item, Legal, Payment, PerSource,
    Program, Realized, Shelters, Wrapper,
};

pub mod carrying;
pub mod filing;
pub mod gifts;
pub mod reading;
pub mod sales;
pub mod treaty_stage;
pub mod us_returns;

pub use reading::past59;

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
    /// Each person's dispositions in the year, by person in the units of the
    /// two books. A person past its end has none.
    pub sales: Vec<Vec<sales::Sale>>,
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

/// A year's returns (`Returns`), with what each person's dispositions came to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Returns {
    pub us: Vec<UsReturn>,
    pub canada: Vec<CanadaReturn>,
    pub carried: Vec<Carry>,
    pub sources: Vec<sales::Sources>,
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
        Wrapper::Elective => Plan::Employer(Recovery::Ratably(sub(worth, amount))),
        Wrapper::Governmental => Plan::Governmental,
        Wrapper::Roth => Plan::Roth(true),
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

/// A person's investment in an account's contract.
pub fn investment_in(investment: &Vec<u128>, account: usize) -> u128 {
    if account < investment.len() {
        investment[account]
    } else {
        0
    }
}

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

/// Refuses a person a country or their gifts give a spouse who is no one of
/// the `n` people, or whose carried amounts are not as many years as the law
/// carries them.
fn check_person(p: &Person, n: usize) {
    check_name(p.us_view.spouse, n);
    check_name(p.canada_view.spouse, n);
    check_name(p.claim.claimed_by, n);
    let c = &p.carried;
    check_years(&c.foreign.passive);
    check_years(&c.foreign.general);
    assert!(c.minimum.len() == 7);
    assert!(c.gifts.len() == 5);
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
    us::check_figures(&input.us_figures);
    canada::check_rates(&input.canada_rates);
    let mut p = 0;
    while p < input.people.len() {
        check_person(&input.people[p], input.people.len());
        p += 1;
    }
}

/// A year's returns, each disposition sourced on its own
/// (`Returns.assemble`), stage by stage.
pub fn assemble(input: &Input) -> Returns {
    check(input);
    let reports = reading::all_reported(input, &input.paid);
    let groups = filing::us_groups(input, &filing::filers(input, true));
    let members = treaty_stage::members(input, &reports, &groups);
    let rows = sales::members_sales(&members, &input.sales);
    let us_returns = us_returns::us_returns(input, &members, &rows, &groups);
    let filers = filing::filers(input, false);
    let ca_returns = carrying::canada_returns(input, &reports, &members, &filers);
    let carried = carrying::all_carried_out(input, &reports, &us_returns, &ca_returns);
    let mut sources = Vec::new();
    let mut p = 0;
    while p < rows.len() {
        sources.push(rows[p].sourced);
        p += 1;
    }
    Returns {
        us: us_returns,
        canada: ca_returns,
        carried,
        sources,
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

/// Each country's tax on the returns (`Facts.ofYear`), the US's less what they
/// `refund` of the year before's.
pub fn net_due(r: &Returns, refund: u128) -> (i128, i128) {
    (signed(us_due(r)) - signed(refund), signed(canada_due(r)))
}

fn us_due(r: &Returns) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < r.us.len() {
        sum += us::owed_total(&r.us[i].owed);
        i += 1;
    }
    sum
}

fn canada_due(r: &Returns) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < r.canada.len() {
        let c = &r.canada[i];
        sum += c.federal + c.provincial + c.recovery + c.contributions;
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
        foreign: carrying::left(None, &c.foreign),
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

/// What the person whose Canadian return `c` is owes for the year, if there is
/// one.
fn owing_of(input: &Input, c: Option<&CanadaReturn>) -> u128 {
    match c {
        Some(c) => canada_owing(input, c),
        None => 0,
    }
}

/// What each person carries out, with what they owe Canada
/// (`Engine.carriedOut`).
fn settled(input: &Input, r: &Returns) -> Vec<Carry> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < r.carried.len() {
        let owing = owing_of(input, carrying::canada_of(&r.canada, p));
        out.push(copy_carry(&r.carried[p], owing));
        p += 1;
    }
    out
}

/// Refunds, instalment bases and carry for returns assembled for this input
/// (`Engine.Input.settle`).
pub fn settle(input: &Input, r: Returns) -> Assessed {
    Assessed {
        refund: refund(&r),
        us_base: us_base(&r),
        canada_base: canada_base(input, &r),
        carried: settled(input, &r),
        year: r,
    }
}

/// No unused foreign tax carried from any source.
fn none_carried() -> PerSource<Carried> {
    PerSource {
        us: none_from(),
        canada: none_from(),
        resourced: none_from(),
    }
}

fn none_from() -> Carried {
    Carried {
        left: zeros(10),
        room: 0,
    }
}

/// Nothing carried (`Carry.none`), for an input with `accounts` accounts.
pub fn carry_none(accounts: usize) -> Carry {
    Carry {
        foreign: PerCategory {
            passive: none_carried(),
            general: none_carried(),
        },
        investment: zeros(accounts),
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
