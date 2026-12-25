//! A US return (`Law/US/*`): the year's figures, a member's year, a return's
//! tax in its parts, and unused foreign tax carried per member.

use crate::schedule::{
    absorb, absorb_both, absorb_pair, check, credit, head, owed_all, rate_at, rate_of, share,
    shift, Schedule,
};
use crate::{all_sources, at, div, min, sub, Income, PerSource, Source, Status};

/// How a US return is filed (`US.Filing`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Filing {
    Joint,
    Separate,
    Other,
}

/// Something for each filing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PerFiling<T> {
    pub joint: T,
    pub separate: T,
    pub other: T,
}

/// What `x` holds for `f`.
pub fn filed<T>(x: &PerFiling<T>, f: Filing) -> &T {
    match f {
        Filing::Joint => &x.joint,
        Filing::Separate => &x.separate,
        Filing::Other => &x.other,
    }
}

/// §55(d)(1), (2) for one filing (`US.Exemption`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exemption {
    pub amount: u128,
    pub phase_out_from: u128,
}

/// The year's limits on saving for retirement before tax (`US.Limits`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub deferral: u128,
    pub catch_up: u128,
    pub catch_up_at60: u128,
    pub roth_catch_up: u128,
    pub ira: u128,
    pub ira_catch_up: u128,
}

/// The US's figures for a tax year (`US.Figures`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Figures {
    pub ordinary: PerFiling<Schedule>,
    pub capital_gains: PerFiling<Schedule>,
    pub basic_deduction: PerFiling<u128>,
    pub aged_deduction: PerFiling<u128>,
    pub senior: u128,
    pub exemption: PerFiling<Exemption>,
    pub phase_out: u128,
    pub minimum: PerFiling<Schedule>,
    pub limits: Limits,
}

fn check_filings(x: &PerFiling<Schedule>) {
    check(&x.joint);
    check(&x.separate);
    check(&x.other);
}

/// Refuses figures with a rate over 100%.
pub fn check_figures(y: &Figures) {
    check_filings(&y.ordinary);
    check_filings(&y.capital_gains);
    check_filings(&y.minimum);
    assert!(y.phase_out <= 1000000);
}

/// The catch-up of a member of `age` (`Limits.catchUpAt`).
pub fn catch_up_at(l: &Limits, age: u128) -> u128 {
    if 60 <= age && age <= 63 {
        l.catch_up_at60
    } else if 50 <= age {
        l.catch_up
    } else {
        0
    }
}

/// §219(b)(5): the deductible amount of a member of `age` (`Limits.iraAt`).
pub fn ira_at(l: &Limits, age: u128) -> u128 {
    l.ira + if 50 <= age { l.ira_catch_up } else { 0 }
}

/// The separate limitation categories (`US.Category`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Category {
    Passive,
    General,
}

/// Whether two categories are the same.
pub fn same_category(a: Category, b: Category) -> bool {
    match a {
        Category::Passive => match b {
            Category::Passive => true,
            Category::General => false,
        },
        Category::General => match b {
            Category::Passive => false,
            Category::General => true,
        },
    }
}

/// Whether a return is a married person's separate one.
pub fn is_separate(f: Filing) -> bool {
    match f {
        Filing::Separate => true,
        _ => false,
    }
}

/// Something for each category.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerCategory<T> {
    pub passive: T,
    pub general: T,
}

/// What `x` holds for `c`.
pub fn in_category<T>(x: &PerCategory<T>, c: Category) -> &T {
    match c {
        Category::Passive => &x.passive,
        Category::General => &x.general,
    }
}

/// An amount for each category and source.
pub type Baskets = PerCategory<PerSource<u128>>;

/// `x c s`.
pub fn basket(x: &Baskets, c: Category, s: Source) -> u128 {
    *at(in_category(x, c), s)
}

/// A category's income from a source (`US.foreignIn`).
pub fn foreign_in(i: &Income, c: Category, s: Source) -> u128 {
    match c {
        Category::General => *at(&i.wages, s),
        Category::Passive => {
            *at(&i.interest, s)
                + *at(&i.dividends, s)
                + *at(&i.gains, s)
                + *at(&i.pensions, s)
                + *at(&i.benefits, s)
        }
    }
}

/// Of the share of `tax` that `base`'s income bears, a category's from a
/// source (`US.taxOn`).
pub fn tax_on(tax: u128, base: &Income, c: Category, s: Source) -> u128 {
    share(tax, foreign_in(base, c, s), crate::income_total(base))
}

/// The credit on the four baskets (`US.creditOn`): passive and general, from
/// Canada, with US-source tax there, and re-sourced.
pub fn credit_on(tax: u128, whole: u128, foreign: &Baskets, paid: &Baskets) -> u128 {
    credit(
        tax,
        whole,
        foreign.passive.canada,
        paid.passive.canada + paid.passive.us,
    ) + credit(
        tax,
        whole,
        foreign.passive.resourced,
        paid.passive.resourced,
    ) + credit(
        tax,
        whole,
        foreign.general.canada,
        paid.general.canada + paid.general.us,
    ) + credit(
        tax,
        whole,
        foreign.general.resourced,
        paid.general.resourced,
    )
}

/// Whether a sale's gain arises at home (`US.saleAtHome`).
pub fn sale_at_home(us_person: bool, home_abroad: bool, gain: u128, paid: u128) -> bool {
    !home_abroad || (us_person && 10 * paid < gain)
}

/// How basis is recovered from an employer plan's distribution
/// (`US.Recovery`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Recovery {
    Ratably(u128),
    Monthly(u128, u128, u128),
}

/// What pays a retirement distribution (`US.Plan`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plan {
    Employer(Recovery),
    Governmental,
    Ira(u128),
    Roth(bool),
    Canadian(u128),
    Benefit,
}

/// An exception to §72(t) (`US.Exception`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exception {
    Aged,
    AfterDeath,
    SeparatedAt55,
    Converted,
}

/// A retirement distribution (`US.Distribution`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Distribution {
    pub plan: Plan,
    pub amount: u128,
    pub investment: u128,
    pub exception: Option<Exception>,
    pub category: Category,
    pub source: Source,
}

/// `Plan.qualifiedRetirement`.
pub fn qualified_retirement(p: Plan) -> bool {
    match p {
        Plan::Employer(_) => true,
        Plan::Ira(_) => true,
        Plan::Roth(_) => true,
        _ => false,
    }
}

/// `Exception.applies`.
pub fn applies(e: Exception, p: Plan) -> bool {
    match e {
        Exception::SeparatedAt55 => match p {
            Plan::Ira(_) => false,
            Plan::Roth(_) => false,
            _ => true,
        },
        _ => true,
    }
}

/// The part of a distribution excluded (`Distribution.excluded`).
pub fn excluded(d: &Distribution) -> u128 {
    match d.plan {
        Plan::Employer(r) => min(
            d.investment,
            match r {
                Recovery::Ratably(after) => share(d.amount, d.investment, after + d.amount),
                Recovery::Monthly(cost, anticipated, months) => {
                    min(d.amount, months * div(cost, anticipated))
                }
            },
        ),
        Plan::Ira(after) => min(
            d.investment,
            share(d.amount, d.investment, after + d.amount),
        ),
        Plan::Roth(qualified) => {
            if qualified {
                d.amount
            } else {
                min(d.amount, d.investment)
            }
        }
        Plan::Canadian(value) => min(
            d.investment,
            sub(d.amount, min(d.amount, sub(value, d.investment))),
        ),
        Plan::Governmental => 0,
        Plan::Benefit => 0,
    }
}

/// The part included (`Distribution.taxable`).
pub fn taxable(d: &Distribution) -> u128 {
    sub(d.amount, excluded(d))
}

/// The part §72(t) reaches (`Distribution.early`).
pub fn early(d: &Distribution) -> u128 {
    let excepted = match d.exception {
        None => false,
        Some(e) => applies(e, d.plan),
    };
    if qualified_retirement(d.plan) && !excepted {
        taxable(d)
    } else {
        0
    }
}

/// Which kind of plan a member defers wages into (`US.Deferring`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deferring {
    Elective,
    Governmental,
}

/// The most of a year's deferrals into a kind of plan excluded
/// (`Limits.deferralAt`).
pub fn deferral_at(l: &Limits, k: Deferring, age: u128, prior: u128) -> u128 {
    match k {
        Deferring::Elective => {
            l.deferral
                + if l.roth_catch_up < prior {
                    0
                } else {
                    catch_up_at(l, age)
                }
        }
        Deferring::Governmental => l.deferral,
    }
}

/// One member's year, as a US return reads it (`US.Received`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Received {
    pub income: Income,
    pub qualified: PerSource<u128>,
    pub deferred_elective: PerSource<u128>,
    pub deferred_governmental: PerSource<u128>,
    pub sponsor_wages: u128,
    pub distributions: Vec<Distribution>,
    pub benefits: u128,
    pub exempt_interest: u128,
    pub contribution: u128,
    pub age: u128,
    pub loss: u128,
    pub carried: Losses,
    pub cash: u128,
    pub currency_loss: u64,
    pub currency_gain: u64,
    pub currency_abroad: bool,
    pub short_gain: u64,
    pub short_loss: u64,
    pub gain_at: Source,
}

/// What a member deferred into a kind of plan, by source.
pub fn deferred(m: &Received, k: Deferring) -> &PerSource<u128> {
    match k {
        Deferring::Elective => &m.deferred_elective,
        Deferring::Governmental => &m.deferred_governmental,
    }
}

/// The deferrals excluded from gross income (`Received.excludedAt`).
pub fn excluded_at(l: &Limits, m: &Received, k: Deferring, s: Source) -> u128 {
    let d = deferred(m, k);
    min(
        *at(d, s),
        share(
            deferral_at(l, k, m.age, m.sponsor_wages),
            *at(d, s),
            all_sources(d),
        ),
    )
}

/// The deferrals excluded out of wages from a source (`Received.excludedFrom`).
pub fn excluded_from(l: &Limits, m: &Received, s: Source) -> u128 {
    excluded_at(l, m, Deferring::Elective, s) + excluded_at(l, m, Deferring::Governmental, s)
}

// Capital losses (`US/CapitalLoss.lean`)

/// Capital losses carried into a year (`US.Losses`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Losses {
    pub short: u128,
    pub long: u128,
}

/// A return's capital gains and losses for a year (`US.Capital`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capital {
    pub long_gain: u128,
    pub short_gain: u128,
    pub short: u128,
    pub long: u128,
}

/// §1211(b)(1): $3,000, or $1,500 separately (`US.lossLimit`).
pub fn loss_limit(f: Filing) -> u128 {
    match f {
        Filing::Separate => 150000,
        _ => 300000,
    }
}

/// §1222(11)'s net capital gain (`Capital.netGain`).
pub fn long_taxable(c: &Capital) -> u128 {
    sub(sub(c.long_gain, c.long), sub(c.short, c.short_gain))
}

/// The net short-term gain taxed at ordinary rates (§1222).
pub fn short_taxable(c: &Capital) -> u128 {
    sub(sub(c.short_gain, c.short), sub(c.long, c.long_gain))
}

/// The losses' excess over the gains (`Capital.excess`).
pub fn capital_excess(c: &Capital) -> u128 {
    sub(c.short + c.long, c.long_gain + c.short_gain)
}

/// What the losses absorb of the gains (`Capital.absorbed`).
pub fn absorbed(c: &Capital) -> u128 {
    min(c.long_gain + c.short_gain, c.short + c.long)
}

/// §1211(b): what is allowed against other income (`Capital.allowed`).
pub fn capital_allowed(f: Filing, c: &Capital) -> u128 {
    min(loss_limit(f), capital_excess(c))
}

/// §1212(b)(1): what the year carries to the next (`Capital.carriedOut`).
pub fn carried_out(c: &Capital, deemed: u128) -> Losses {
    Losses {
        short: sub(
            sub(sub(c.short, c.short_gain), deemed),
            sub(c.long_gain, c.long),
        ),
        long: sub(
            sub(c.long, c.long_gain),
            sub(c.short_gain + deemed, c.short),
        ),
    }
}

/// Two spouses' parts of a joint return's carryover (`Losses.split`).
pub fn split(out: &Losses, a: &Capital, b: &Capital) -> (Losses, Losses) {
    let s = limit_shares(out.short, a.short, b.short);
    let l = limit_shares(out.long, a.long, b.long);
    (
        Losses {
            short: s.0,
            long: l.0,
        },
        Losses {
            short: s.1,
            long: l.1,
        },
    )
}

/// What a return reads of its members, added up (`US.Totals`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Totals {
    pub wages: u128,
    pub ordinary: u128,
    pub qualified: u128,
    pub capital: Capital,
    pub benefits: u128,
    pub exempt: u128,
    pub contributions: u128,
    pub investment: u128,
    pub early: u128,
    pub aged: u128,
    pub foreign: Baskets,
    /// Gross income in each category from each source that §1(h) taxes:
    /// qualified dividends and long-term gains (`Totals.preferredIn`).
    pub preferred: Baskets,
    pub cash: u128,
    pub currency_loss: u128,
    /// Capital losses from outside the US (`Totals.foreignLoss`).
    pub foreign_loss: u128,
    /// Passive income arising in Canada before any loss, besides the gains
    /// of sales (`Totals.ownIncome`), and those gains (`Totals.ownGain`).
    pub own_income: u128,
    pub own_gain: u128,
}

pub fn zero() -> Totals {
    Totals {
        wages: 0,
        ordinary: 0,
        qualified: 0,
        capital: Capital {
            long_gain: 0,
            short_gain: 0,
            short: 0,
            long: 0,
        },
        benefits: 0,
        exempt: 0,
        contributions: 0,
        investment: 0,
        early: 0,
        aged: 0,
        foreign: PerCategory {
            passive: crate::nothing(),
            general: crate::nothing(),
        },
        preferred: PerCategory {
            passive: crate::nothing(),
            general: crate::nothing(),
        },
        cash: 0,
        currency_loss: 0,
        foreign_loss: 0,
        own_income: 0,
        own_gain: 0,
    }
}

fn add_sources(a: &PerSource<u128>, b: &PerSource<u128>) -> PerSource<u128> {
    PerSource {
        us: a.us + b.us,
        canada: a.canada + b.canada,
        resourced: a.resourced + b.resourced,
    }
}

/// `Totals.add`.
pub fn add(t: &Totals, u: &Totals) -> Totals {
    Totals {
        wages: t.wages + u.wages,
        ordinary: t.ordinary + u.ordinary,
        qualified: t.qualified + u.qualified,
        capital: Capital {
            long_gain: t.capital.long_gain + u.capital.long_gain,
            short_gain: t.capital.short_gain + u.capital.short_gain,
            short: t.capital.short + u.capital.short,
            long: t.capital.long + u.capital.long,
        },
        benefits: t.benefits + u.benefits,
        exempt: t.exempt + u.exempt,
        contributions: t.contributions + u.contributions,
        investment: t.investment + u.investment,
        early: t.early + u.early,
        aged: t.aged + u.aged,
        foreign: PerCategory {
            passive: add_sources(&t.foreign.passive, &u.foreign.passive),
            general: add_sources(&t.foreign.general, &u.foreign.general),
        },
        preferred: PerCategory {
            passive: add_sources(&t.preferred.passive, &u.preferred.passive),
            general: add_sources(&t.preferred.general, &u.preferred.general),
        },
        cash: t.cash + u.cash,
        currency_loss: t.currency_loss + u.currency_loss,
        foreign_loss: t.foreign_loss + u.foreign_loss,
        own_income: t.own_income + u.own_income,
        own_gain: t.own_gain + u.own_gain,
    }
}

/// The distributions' parts included, from the `i`th on.
fn taxable_from(ds: &Vec<Distribution>, i: usize) -> u128 {
    if i < ds.len() {
        taxable(&ds[i]) + taxable_from(ds, i + 1)
    } else {
        0
    }
}

/// The parts included of the distributions from a Canadian plan, from the
/// `i`th on.
fn canadian_from(ds: &Vec<Distribution>, i: usize) -> u128 {
    if i < ds.len() {
        let d = &ds[i];
        let here = match d.plan {
            Plan::Canadian(_) => taxable(d),
            _ => 0,
        };
        here + canadian_from(ds, i + 1)
    } else {
        0
    }
}

/// The parts §72(t) reaches, from the `i`th on.
fn early_from(ds: &Vec<Distribution>, i: usize) -> u128 {
    if i < ds.len() {
        early(&ds[i]) + early_from(ds, i + 1)
    } else {
        0
    }
}

/// The parts included of the distributions of category `c` from source `s`,
/// from the `i`th on.
fn taxable_in_from(ds: &Vec<Distribution>, c: Category, s: Source, i: usize) -> u128 {
    if i < ds.len() {
        let d = ds[i];
        let here = if same_category(d.category, c) && crate::same_source(d.source, s) {
            taxable(&d)
        } else {
            0
        };
        here + taxable_in_from(ds, c, s, i + 1)
    } else {
        0
    }
}

/// The parts included of the distributions arising in the US, from the `i`th
/// on.
pub fn taxable_us_from(ds: &Vec<Distribution>, i: usize) -> u128 {
    if i < ds.len() {
        let d = ds[i];
        let here = if crate::same_source(d.source, Source::Us) {
            taxable(&d)
        } else {
            0
        };
        here + taxable_us_from(ds, i + 1)
    } else {
        0
    }
}

/// A member's net investment income (`US.netInvestmentIncome`).
pub fn net_investment_income(i: &Income) -> u128 {
    all_sources(&i.interest) + all_sources(&i.dividends) + all_sources(&i.gains)
}

/// Net investment currency gains are passive, sourced by tax home (§988(a)(3)).
fn currency_in(m: &Received, c: Category, s: Source) -> u128 {
    let source = if m.currency_abroad {
        Source::Canada
    } else {
        Source::Us
    };
    if same_category(c, Category::Passive) && crate::same_source(s, source) {
        m.currency_gain as u128
    } else {
        0
    }
}

fn short_in(m: &Received, c: Category, s: Source) -> u128 {
    if same_category(c, Category::Passive) && crate::same_source(s, m.gain_at) {
        m.short_gain as u128
    } else {
        0
    }
}

fn foreign_of(l: &Limits, m: &Received, c: Category, s: Source) -> u128 {
    sub(
        foreign_in(&m.income, c, s),
        if same_category(c, Category::General) {
            excluded_from(l, m, s)
        } else {
            0
        },
    ) + taxable_in_from(&m.distributions, c, s, 0)
        + currency_in(m, c, s)
        + short_in(m, c, s)
}

fn foreign_sources(l: &Limits, m: &Received, c: Category) -> PerSource<u128> {
    PerSource {
        us: foreign_of(l, m, c, Source::Us),
        canada: foreign_of(l, m, c, Source::Canada),
        resourced: foreign_of(l, m, c, Source::Resourced),
    }
}

/// What one member's year adds to a return (`Received.totals`).
pub fn member_totals(l: &Limits, m: &Received) -> Totals {
    let i = &m.income;
    let qualified = all_sources(&m.qualified);
    let currency = m.currency_gain as u128;
    let foreign = foreign_sources(l, m, Category::Passive);
    Totals {
        wages: sub(
            all_sources(&i.wages),
            excluded_from(l, m, Source::Us)
                + excluded_from(l, m, Source::Canada)
                + excluded_from(l, m, Source::Resourced),
        ),
        ordinary: sub(
            all_sources(&i.interest)
                + all_sources(&i.dividends)
                + all_sources(&i.pensions)
                + all_sources(&i.benefits),
            qualified,
        ) + taxable_from(&m.distributions, 0)
            + currency,
        qualified,
        capital: Capital {
            long_gain: all_sources(&i.gains),
            short_gain: m.short_gain as u128,
            short: m.carried.short + m.short_loss as u128,
            long: m.loss + m.carried.long,
        },
        benefits: m.benefits,
        exempt: m.exempt_interest,
        contributions: min(m.contribution, ira_at(l, m.age)),
        investment: net_investment_income(i)
            + canadian_from(&m.distributions, 0)
            + currency
            + m.short_gain as u128,
        early: early_from(&m.distributions, 0),
        aged: if 65 <= m.age { 1 } else { 0 },
        foreign: PerCategory {
            passive: foreign,
            general: foreign_sources(l, m, Category::General),
        },
        preferred: PerCategory {
            passive: add_sources(&m.qualified, &i.gains),
            general: crate::nothing(),
        },
        cash: m.cash,
        currency_loss: m.currency_loss as u128,
        foreign_loss: 0,
        own_income: foreign.canada,
        own_gain: 0,
    }
}

// Taxable income

/// §219(b)(1)(B), (c): the IRA deduction (`US.deducted`).
pub fn deducted(t: &Totals) -> u128 {
    min(t.contributions, t.wages)
}

/// Adjusted net capital gain (`Totals.preferred`).
pub fn preferred(t: &Totals) -> u128 {
    t.qualified + long_taxable(&t.capital)
}

/// Gross income but for benefits, before the losses allowed, less the IRA
/// deduction (`US.beforeLoss`).
pub fn before_loss(t: &Totals) -> u128 {
    sub(
        t.wages + t.ordinary + preferred(t) + short_taxable(&t.capital),
        deducted(t),
    )
}

/// Adjusted gross income without §86 (`US.withoutBenefits`).
pub fn without_benefits(f: Filing, t: &Totals) -> u128 {
    sub(
        sub(before_loss(t), capital_allowed(f, &t.capital)),
        t.currency_loss,
    )
}

/// §86(c)'s base amount (`US.baseAmount`).
pub fn base_amount(f: Filing) -> u128 {
    match f {
        Filing::Joint => 3200000,
        Filing::Separate => 0,
        Filing::Other => 2500000,
    }
}

/// §86(c)(2)'s adjusted base amount (`US.adjustedBase`).
pub fn adjusted_base(f: Filing) -> u128 {
    match f {
        Filing::Joint => 4400000,
        Filing::Separate => 0,
        Filing::Other => 3400000,
    }
}

/// §86(a), (b): the benefits included (`US.inclusion`).
pub fn inclusion(base: u128, adjusted: u128, magi: u128, benefits: u128) -> u128 {
    let half = benefits / 2;
    let first = min(half, sub(magi + half, base) / 2);
    if magi + half <= adjusted {
        first
    } else {
        min(
            85 * sub(magi + half, adjusted) / 100 + min(first, sub(adjusted, base) / 2),
            85 * benefits / 100,
        )
    }
}

/// `US.included`.
pub fn included(f: Filing, magi: u128, benefits: u128) -> u128 {
    inclusion(base_amount(f), adjusted_base(f), magi, benefits)
}

/// §86: the benefits included (`US.benefitsIncluded`).
pub fn benefits_included(f: Filing, t: &Totals) -> u128 {
    included(f, without_benefits(f, t) + t.exempt, t.benefits)
}

/// Adjusted gross income (`US.agi`).
pub fn agi(f: Filing, t: &Totals) -> u128 {
    sub(
        sub(
            before_loss(t) + benefits_included(f, t),
            capital_allowed(f, &t.capital),
        ),
        t.currency_loss,
    )
}

/// The standard deduction (`US.standard`).
pub fn standard(y: &Figures, f: Filing, t: &Totals) -> u128 {
    *filed(&y.basic_deduction, f) + t.aged * *filed(&y.aged_deduction, f)
}

/// Where the deduction for seniors starts to phase out (`US.seniorFrom`).
pub fn senior_from(f: Filing) -> u128 {
    match f {
        Filing::Joint => 15000000,
        _ => 7500000,
    }
}

/// The exemption allowed at `amti` (`Exemption.allowed`).
pub fn allowed(e: &Exemption, rate: u128, amti: u128) -> u128 {
    sub(e.amount, rate_of(rate, sub(amti, e.phase_out_from)))
}

/// Where the exemption is gone (`Exemption.nilFrom`).
pub fn nil_from(e: &Exemption, rate: u128) -> u128 {
    e.phase_out_from + div(e.amount * 1000000, rate)
}

/// §55(d)(2)'s increase on a separate return (`Exemption.separate`).
pub fn separate(e: &Exemption, rate: u128, amti: u128) -> u128 {
    min(rate_of(rate, sub(amti, nil_from(e, rate))), e.amount)
}

/// The deduction for seniors (`US.senior`).
pub fn senior(y: &Figures, f: Filing, t: &Totals) -> u128 {
    if is_separate(f) {
        0
    } else {
        let e = Exemption {
            amount: y.senior,
            phase_out_from: senior_from(f),
        };
        t.aged * allowed(&e, 60000, agi(f, t))
    }
}

/// §170(p): $1,000, or $2,000 joint (`US.giftCap`).
pub fn gift_cap(f: Filing) -> u128 {
    match f {
        Filing::Joint => 200000,
        _ => 100000,
    }
}

/// §170(p)'s deduction (`US.charitable`).
pub fn charitable(f: Filing, t: &Totals) -> u128 {
    min(gift_cap(f), min(t.cash, rate_of(600000, agi(f, t))))
}

/// Taxable income (`US.taxableIncome`).
pub fn taxable_income(y: &Figures, f: Filing, t: &Totals) -> u128 {
    sub(
        sub(sub(agi(f, t), standard(y, f, t)), senior(y, f, t)),
        charitable(f, t),
    )
}

/// §1212(b)(2): what is treated as a short-term capital gain (`US.deemed`).
pub fn deemed(y: &Figures, f: Filing, t: &Totals) -> u128 {
    min(
        capital_allowed(f, &t.capital),
        sub(
            sub(
                sub(before_loss(t) + benefits_included(f, t), t.currency_loss),
                standard(y, f, t),
            ),
            charitable(f, t),
        ),
    )
}

/// What the return carries out (`US.lossesOut`).
pub fn losses_out(y: &Figures, f: Filing, t: &Totals) -> Losses {
    carried_out(&t.capital, deemed(y, f, t))
}

/// Taxable income less the gain in it (`US.regularBase`).
pub fn regular_base(y: &Figures, f: Filing, t: &Totals) -> u128 {
    let taxable = taxable_income(y, f, t);
    sub(taxable, min(preferred(t), taxable))
}

/// §1(h)'s stacking (`US.stacked`).
pub fn stacked(s: &Schedule, c: &Schedule, base: u128, gain: u128, gain_base: u128) -> u128 {
    owed_all(s, base) + sub(owed_all(c, gain_base + gain), owed_all(c, gain_base))
}

/// The regular tax on taxable income with a gain in it (`US.gainsTax`).
pub fn gains_tax(s: &Schedule, c: &Schedule, taxable: u128, gain: u128) -> u128 {
    let g = min(gain, taxable);
    min(
        owed_all(s, taxable),
        stacked(s, c, sub(taxable, g), g, sub(taxable, g)),
    ) / 1000000
}

/// The regular tax (`US.regularTax`).
pub fn regular_tax(y: &Figures, f: Filing, t: &Totals) -> u128 {
    gains_tax(
        filed(&y.ordinary, f),
        filed(&y.capital_gains, f),
        taxable_income(y, f, t),
        preferred(t),
    )
}

/// A separate return's increase (`US.increase`).
pub fn increase(y: &Figures, f: Filing, agi: u128) -> u128 {
    if is_separate(f) {
        separate(filed(&y.exemption, f), y.phase_out, agi)
    } else {
        0
    }
}

/// Alternative minimum taxable income (`US.amti`).
pub fn amti(y: &Figures, f: Filing, t: &Totals) -> u128 {
    let a = sub(agi(f, t), charitable(f, t));
    a + increase(y, f, a)
}

/// The taxable excess (`US.taxableExcess`).
pub fn taxable_excess(y: &Figures, f: Filing, t: &Totals) -> u128 {
    let a = amti(y, f, t);
    sub(a, allowed(filed(&y.exemption, f), y.phase_out, a))
}

/// The tentative minimum tax on an excess with a gain in it
/// (`US.tentative`).
pub fn tentative(m: &Schedule, c: &Schedule, excess: u128, gain: u128, regular_base: u128) -> u128 {
    let g = min(gain, excess);
    min(
        owed_all(m, excess),
        stacked(m, c, sub(excess, g), g, regular_base),
    ) / 1000000
}

/// The tentative minimum tax (`US.tentativeTax`).
pub fn tentative_tax(y: &Figures, f: Filing, t: &Totals) -> u128 {
    tentative(
        filed(&y.minimum, f),
        filed(&y.capital_gains, f),
        taxable_excess(y, f, t),
        preferred(t),
        regular_base(y, f, t),
    )
}

/// §1411(b)'s threshold (`US.threshold`).
pub fn threshold(f: Filing) -> u128 {
    match f {
        Filing::Joint => 25000000,
        Filing::Separate => 12500000,
        Filing::Other => 20000000,
    }
}

/// The NIIT (`US.niit`).
pub fn niit(f: Filing, magi: u128, nii: u128) -> u128 {
    rate_of(38000, min(nii, sub(magi, threshold(f))))
}

/// The NIIT, on adjusted gross income, the capital loss §1211(b) allows
/// taken off net investment income (`US.niitOn`).
pub fn niit_on(f: Filing, t: &Totals) -> u128 {
    niit(
        f,
        agi(f, t),
        sub(
            sub(
                sub(t.investment, absorbed(&t.capital)),
                capital_allowed(f, &t.capital),
            ),
            t.currency_loss,
        ),
    )
}

/// §72(t)(1): 10 percent of the part reached (`US.additional`).
pub fn additional(t: &Totals) -> u128 {
    rate_of(100000, t.early)
}

/// Gross income in a category from a source (`US.grossIn`).
pub fn gross_in(f: Filing, t: &Totals, c: Category, s: Source) -> u128 {
    basket(&t.foreign, c, s)
        + if same_category(c, Category::General) && crate::same_source(s, Source::Us) {
            benefits_included(f, t)
        } else {
            0
        }
}

/// Gross income (`US.gross`).
pub fn gross(f: Filing, t: &Totals) -> u128 {
    gross_in(f, t, Category::Passive, Source::Us)
        + gross_in(f, t, Category::Passive, Source::Canada)
        + gross_in(f, t, Category::Passive, Source::Resourced)
        + gross_in(f, t, Category::General, Source::Us)
        + gross_in(f, t, Category::General, Source::Canada)
        + gross_in(f, t, Category::General, Source::Resourced)
}

/// The part of `whole` a category's income from a source bears (`US.bears`).
pub fn bears(f: Filing, t: &Totals, whole: u128, c: Category, s: Source) -> u128 {
    share(whole, gross_in(f, t, c, s), gross(f, t))
}

fn bears_sources(f: Filing, t: &Totals, whole: u128, c: Category) -> PerSource<u128> {
    PerSource {
        us: bears(f, t, whole, c, Source::Us),
        canada: bears(f, t, whole, c, Source::Canada),
        resourced: bears(f, t, whole, c, Source::Resourced),
    }
}

/// `bears f t whole`, for every category and source.
pub fn bears_all(f: Filing, t: &Totals, whole: u128) -> Baskets {
    PerCategory {
        passive: bears_sources(f, t, whole, Category::Passive),
        general: bears_sources(f, t, whole, Category::General),
    }
}

// The regular credit's limit

/// The highest rate in effect under §1(h), 28 percent
/// (`US.highestGainRate`).
pub fn highest_gain_rate() -> u128 {
    280000
}

/// How much of `part` of a gain the regular credit's limit counts, at the
/// highest §1 rate `top` (`US.counted`). The gain's tax, in millionths, is
/// shared as its whole millionths per cent of gain and the rest, so that no
/// product exceeds the gain times itself.
pub fn counted(top: u128, rates: &Schedule, below: u128, gain: u128, part: u128) -> u128 {
    let tax = sub(owed_all(rates, below + gain), owed_all(rates, below));
    let each = div(tax, gain);
    div(
        each * min(part, gain) + share(sub(tax, each * gain), part, gain),
        top,
    )
}

/// The adjusted net capital gain §1(h) taxes on the return
/// (`US.preferredTaxed`).
pub fn preferred_taxed(y: &Figures, f: Filing, t: &Totals) -> u128 {
    min(preferred(t), taxable_income(y, f, t))
}

/// A capital gain rate differential (`US.differential`).
pub fn differential(y: &Figures, f: Filing, t: &Totals) -> bool {
    let base = regular_base(y, f, t);
    let ordinary = filed(&y.ordinary, f);
    0 < base
        && stacked(
            ordinary,
            filed(&y.capital_gains, f),
            base,
            preferred_taxed(y, f, t),
            base,
        ) < owed_all(ordinary, taxable_income(y, f, t))
}

/// Gross income in all categories from all sources that §1(h) taxes.
fn preferred_total(t: &Totals) -> u128 {
    crate::all_sources(&t.preferred.passive) + crate::all_sources(&t.preferred.general)
}

/// A basket's part of the return's capital gain and qualified dividends
/// (`US.gainPart`).
pub fn gain_part(y: &Figures, f: Filing, t: &Totals, c: Category, s: Source) -> u128 {
    share(
        preferred_taxed(y, f, t),
        basket(&t.preferred, c, s),
        preferred_total(t),
    )
}

/// The return's net capital gain and qualified dividends from outside the US
/// (`US.foreignPreferred`).
pub fn foreign_preferred(y: &Figures, f: Filing, t: &Totals) -> u128 {
    gain_part(y, f, t, Category::Passive, Source::Canada)
        + gain_part(y, f, t, Category::Passive, Source::Resourced)
        + gain_part(y, f, t, Category::General, Source::Canada)
        + gain_part(y, f, t, Category::General, Source::Resourced)
}

/// How much of `part` of the gain the limit counts (`US.countedPart`).
pub fn counted_part(y: &Figures, f: Filing, t: &Totals, part: u128) -> u128 {
    let ordinary = filed(&y.ordinary, f);
    counted(
        ordinary.top,
        filed(&y.capital_gains, f),
        regular_base(y, f, t),
        preferred_taxed(y, f, t),
        part,
    )
}

/// Eligible to elect out of the adjustment, and so taken to
/// (`US.electsOut`).
pub fn elects_out(y: &Figures, f: Filing, t: &Totals) -> bool {
    let ordinary = filed(&y.ordinary, f);
    let minimum = filed(&y.minimum, f);
    let excess = taxable_excess(y, f, t);
    rate_at(
        &ordinary.bands,
        0,
        ordinary.top,
        sub(regular_base(y, f, t), 1),
    ) <= highest_gain_rate()
        && foreign_preferred(y, f, t) < 2000000
        && (tentative_tax(y, f, t) <= regular_tax(y, f, t)
            || rate_at(
                &minimum.bands,
                0,
                minimum.top,
                sub(sub(excess, min(preferred(t), excess)), 1),
            ) <= 260000)
}

/// The limit adjusts the gain (`US.adjusts`).
pub fn adjusts(y: &Figures, f: Filing, t: &Totals) -> bool {
    differential(y, f, t) && !elects_out(y, f, t)
}

/// The regular credit's limit: the whole it divides by and each basket's
/// taxable income in it (`US.limitWhole`, `US.limitIncome`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limit {
    pub whole: u128,
    pub income: Baskets,
}

fn less_uncounted(
    y: &Figures,
    f: Filing,
    t: &Totals,
    shares: &Baskets,
    c: Category,
    s: Source,
) -> u128 {
    let part = gain_part(y, f, t, c, s);
    sub(basket(shares, c, s), sub(part, counted_part(y, f, t, part)))
}

fn less_uncounted_sources(
    y: &Figures,
    f: Filing,
    t: &Totals,
    shares: &Baskets,
    c: Category,
) -> PerSource<u128> {
    PerSource {
        us: less_uncounted(y, f, t, shares, c, Source::Us),
        canada: less_uncounted(y, f, t, shares, c, Source::Canada),
        resourced: less_uncounted(y, f, t, shares, c, Source::Resourced),
    }
}

/// Whether a foreign capital loss is adjusted (`US.lossApplies`).
pub fn loss_applies(t: &Totals) -> bool {
    0 < t.foreign_loss && 0 < long_taxable(&t.capital)
}

/// The long-term gain the foreign losses offset (`US.lossOffset`).
pub fn loss_offset(t: &Totals) -> u128 {
    min(t.foreign_loss, sub(preferred_total(t), preferred(t)))
}

/// How much of the offset loss the limit does not count
/// (`US.lossUncounted`): it counts at the average rate of the top slice of
/// the gain, the part the loss offsets of the gains before it.
fn loss_uncounted(t: &Totals, top: u128, rates: &Schedule, below: u128, gain: u128) -> u128 {
    let offset = loss_offset(t);
    let slice = share(gain, offset, long_taxable(&t.capital) + offset);
    let tax = sub(
        owed_all(rates, below + gain),
        owed_all(rates, below + sub(gain, slice)),
    );
    let each = div(tax, slice);
    let rest = share(offset, sub(tax, each * slice), slice);
    sub(offset, div(each * offset + rest, top))
}

/// The uncounted part of a basket's gain (`US.basketUncounted`).
fn basket_uncounted(t: &Totals, gain: u128, uncounted: u128, cell: u128) -> u128 {
    let part = share(gain + loss_offset(t), cell, preferred_total(t));
    share(part, uncounted, gain)
}

/// Each basket's income in a limit when a foreign capital loss is adjusted
/// (`US.withLoss`): `shares` is what each bears of the return's income, and
/// `spread` what of the unadjusted loss was spread over the others, and
/// `back` what of the offset loss is not counted.
fn with_loss(
    t: &Totals,
    shares: &Baskets,
    spread: u128,
    gain: u128,
    uncounted: u128,
    back: u128,
) -> Baskets {
    let p = &t.preferred;
    let (held, more) = (&shares.passive, &shares.general);
    let have = held.canada + back;
    let need = spread + basket_uncounted(t, gain, uncounted, p.passive.canada);
    let left = min(spread, sub(need, have));
    let others = held.resourced + more.canada + more.resourced;
    let a = sub(
        held.resourced + share(spread, held.resourced, others),
        basket_uncounted(t, gain, uncounted, p.passive.resourced),
    );
    let b = sub(
        more.canada + share(spread, more.canada, others),
        basket_uncounted(t, gain, uncounted, p.general.canada),
    );
    let c = sub(
        more.resourced + share(spread, more.resourced, others),
        basket_uncounted(t, gain, uncounted, p.general.resourced),
    );
    let total = a + b + c;
    PerCategory {
        passive: PerSource {
            us: held.us,
            canada: sub(have, need),
            resourced: sub(a, share(left, a, total)),
        },
        general: PerSource {
            us: more.us,
            canada: sub(b, share(left, b, total)),
            resourced: sub(c, share(left, c, total)),
        },
    }
}

/// The unadjusted loss spread over the other baskets (`US.lossSpread`).
fn loss_spread(f: Filing, t: &Totals, whole: u128) -> u128 {
    share(
        sub(t.foreign_loss, t.own_income + t.own_gain),
        whole,
        gross(f, t),
    )
}

/// The regular credit's limit (`US.limitWhole`, `US.limitIncome`).
pub fn limit(y: &Figures, f: Filing, t: &Totals) -> Limit {
    let taxable = taxable_income(y, f, t);
    let shares = bears_all(f, t, taxable);
    if adjusts(y, f, t) {
        let gain = preferred_taxed(y, f, t);
        let count = counted_part(y, f, t, gain);
        Limit {
            whole: regular_base(y, f, t) + count,
            income: if loss_applies(t) {
                let spread = loss_spread(f, t, taxable);
                let back = loss_uncounted(
                    t,
                    filed(&y.ordinary, f).top,
                    filed(&y.capital_gains, f),
                    regular_base(y, f, t),
                    gain,
                );
                with_loss(t, &shares, spread, gain, sub(gain, count), back)
            } else {
                PerCategory {
                    passive: less_uncounted_sources(y, f, t, &shares, Category::Passive),
                    general: less_uncounted_sources(y, f, t, &shares, Category::General),
                }
            },
        }
    } else {
        Limit {
            whole: taxable,
            income: shares,
        }
    }
}

/// The regular tax's foreign tax credit (`US.regularCredit`).
pub fn regular_credit(regular: u128, l: &Limit, paid: &Baskets) -> u128 {
    min(regular, credit_on(regular, l.whole, &l.income, paid))
}

// The minimum tax's credit's limit

/// The adjusted net capital gain in the taxable excess (`US.amtGain`).
pub fn amt_gain(y: &Figures, f: Filing, t: &Totals) -> u128 {
    min(preferred(t), taxable_excess(y, f, t))
}

/// A capital gain rate differential in the minimum tax
/// (`US.amtDifferential`).
pub fn amt_differential(y: &Figures, f: Filing, t: &Totals) -> bool {
    let excess = taxable_excess(y, f, t);
    let gain = amt_gain(y, f, t);
    let minimum = filed(&y.minimum, f);
    0 < sub(excess, gain)
        && stacked(
            minimum,
            filed(&y.capital_gains, f),
            sub(excess, gain),
            gain,
            regular_base(y, f, t),
        ) < owed_all(minimum, excess)
}

/// A basket's part of the gain in the taxable excess (`US.amtGainPart`).
pub fn amt_gain_part(y: &Figures, f: Filing, t: &Totals, c: Category, s: Source) -> u128 {
    share(
        amt_gain(y, f, t),
        basket(&t.preferred, c, s),
        preferred_total(t),
    )
}

/// The gain in the taxable excess from outside the US
/// (`US.amtForeignPreferred`).
pub fn amt_foreign_preferred(y: &Figures, f: Filing, t: &Totals) -> u128 {
    amt_gain_part(y, f, t, Category::Passive, Source::Canada)
        + amt_gain_part(y, f, t, Category::Passive, Source::Resourced)
        + amt_gain_part(y, f, t, Category::General, Source::Canada)
        + amt_gain_part(y, f, t, Category::General, Source::Resourced)
}

/// How much of `part` of the gain the minimum tax's limit counts
/// (`US.amtCountedPart`).
pub fn amt_counted_part(y: &Figures, f: Filing, t: &Totals, part: u128) -> u128 {
    counted(
        filed(&y.minimum, f).top,
        filed(&y.capital_gains, f),
        regular_base(y, f, t),
        amt_gain(y, f, t),
        part,
    )
}

/// Eligible to make no adjustment in the minimum tax's limit, and so taken
/// to (`US.amtElectsOut`).
pub fn amt_elects_out(y: &Figures, f: Filing, t: &Totals) -> bool {
    let ordinary = filed(&y.ordinary, f);
    let minimum = filed(&y.minimum, f);
    rate_at(
        &ordinary.bands,
        0,
        ordinary.top,
        sub(regular_base(y, f, t), 1),
    ) <= highest_gain_rate()
        && amt_foreign_preferred(y, f, t) < 2000000
        && rate_at(
            &minimum.bands,
            0,
            minimum.top,
            sub(sub(taxable_excess(y, f, t), amt_gain(y, f, t)), 1),
        ) <= 260000
}

/// The minimum tax's limit adjusts the gain (`US.amtAdjusts`).
pub fn amt_adjusts(y: &Figures, f: Filing, t: &Totals) -> bool {
    amt_differential(y, f, t) && !amt_elects_out(y, f, t)
}

fn amt_less_uncounted(
    y: &Figures,
    f: Filing,
    t: &Totals,
    shares: &Baskets,
    c: Category,
    s: Source,
) -> u128 {
    let part = amt_gain_part(y, f, t, c, s);
    sub(
        basket(shares, c, s),
        sub(part, amt_counted_part(y, f, t, part)),
    )
}

fn amt_less_uncounted_sources(
    y: &Figures,
    f: Filing,
    t: &Totals,
    shares: &Baskets,
    c: Category,
) -> PerSource<u128> {
    PerSource {
        us: amt_less_uncounted(y, f, t, shares, c, Source::Us),
        canada: amt_less_uncounted(y, f, t, shares, c, Source::Canada),
        resourced: amt_less_uncounted(y, f, t, shares, c, Source::Resourced),
    }
}

/// The minimum tax's credit's limit (`US.amtLimitWhole`,
/// `US.amtLimitIncome`).
pub fn amt_limit(y: &Figures, f: Filing, t: &Totals) -> Limit {
    let a = amti(y, f, t);
    let shares = bears_all(f, t, a);
    if amt_adjusts(y, f, t) {
        let gain = amt_gain(y, f, t);
        let uncounted = sub(gain, amt_counted_part(y, f, t, gain));
        Limit {
            whole: sub(a, uncounted),
            income: if loss_applies(t) {
                let spread = loss_spread(f, t, a);
                let back = loss_uncounted(
                    t,
                    filed(&y.minimum, f).top,
                    filed(&y.capital_gains, f),
                    regular_base(y, f, t),
                    gain,
                );
                with_loss(t, &shares, spread, gain, uncounted, back)
            } else {
                PerCategory {
                    passive: amt_less_uncounted_sources(y, f, t, &shares, Category::Passive),
                    general: amt_less_uncounted_sources(y, f, t, &shares, Category::General),
                }
            },
        }
    } else {
        Limit {
            whole: a,
            income: shares,
        }
    }
}

/// The minimum tax's foreign tax credit (`US.amtCredit`): the regular
/// credit's rule on the tentative minimum tax and its limit.
pub fn amt_credit(tentative: u128, l: &Limit, paid: &Baskets) -> u128 {
    regular_credit(tentative, l, paid)
}

/// A return's tax, in its parts (`US.Owed`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owed {
    pub regular: u128,
    pub credit: u128,
    pub minimum: u128,
    pub niit: u128,
    pub additional: u128,
}

/// The tax owed (`Owed.total`).
pub fn owed_total(o: &Owed) -> u128 {
    sub(o.regular, o.credit) + o.minimum + o.niit + o.additional
}

/// A return's tax for the year, from its members' years added up
/// (`US.owed`, whose `t` is `totals y.limits members`).
pub fn owed(y: &Figures, f: Filing, t: &Totals, paid: &Baskets, treaty: u128) -> Owed {
    let regular = regular_tax(y, f, t);
    let foreign = regular_credit(regular, &limit(y, f, t), paid);
    let credit = foreign + min(treaty, sub(regular, foreign));
    let tentative = tentative_tax(y, f, t);
    let minimum_credit = amt_credit(tentative, &amt_limit(y, f, t), paid);
    Owed {
        regular,
        credit,
        minimum: sub(sub(tentative, minimum_credit), sub(regular, credit)),
        niit: niit_on(f, t),
        additional: additional(t),
    }
}

// Carryover

/// Whether a year's foreign tax is credited or deducted (`US.Relief`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relief {
    Credit,
    Deduction,
}

/// Unused foreign tax carried, from the earliest year, and the room left in
/// the year before (`US.Carried`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carried {
    pub left: Vec<u128>,
    pub room: u128,
}

/// A copy of what is carried.
pub fn copy_carried(c: &Carried) -> Carried {
    Carried {
        left: crate::copy_list(&c.left),
        room: c.room,
    }
}

/// A year's limit and the foreign tax paid in it (`US.Year`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Year {
    pub limit: u128,
    pub paid: u128,
    pub relief: Relief,
}

/// `Year.unused`.
pub fn unused(y: &Year) -> u128 {
    if match y.relief {
        Relief::Credit => true,
        Relief::Deduction => false,
    } {
        sub(y.paid, y.limit)
    } else {
        0
    }
}

/// `Year.excess`.
pub fn excess(y: &Year) -> u128 {
    sub(y.limit, y.paid)
}

/// What a year did with carried tax (`US.Moved`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Moved {
    pub unused: u128,
    pub absorbed: u128,
    pub back: u128,
    pub expired: u128,
}

/// One taxpayer's year (`Carried.year`).
pub fn carried_year(c: &Carried, y: &Year) -> (Carried, Moved) {
    let (left, room) = absorb(excess(y), &c.left);
    let u = unused(y);
    (
        Carried {
            left: shift(&left, sub(u, c.room)),
            room,
        },
        Moved {
            unused: u,
            absorbed: sub(excess(y), room),
            back: min(u, c.room),
            expired: head(&left),
        },
    )
}

/// Two spouses' limit, by their incomes (`US.limitShares`).
pub fn limit_shares(limit: u128, first: u128, second: u128) -> (u128, u128) {
    let s = share(limit, first, first + second);
    (s, sub(limit, s))
}

/// Two spouses' year on a joint return (`Carried.couple`).
pub fn couple(
    a: &Carried,
    b: &Carried,
    ya: &Year,
    yb: &Year,
    shared: bool,
    shared_back: bool,
) -> ((Carried, Carried), (Moved, Moved)) {
    let net = absorb_pair(shared, unused(ya), unused(yb), excess(ya), excess(yb));
    let carried = absorb_both(shared, net.1, &a.left, &b.left);
    let back = absorb_pair(shared_back, (net.0).0, (net.0).1, a.room, b.room);
    let left_a = &(carried.0).0;
    let left_b = &(carried.0).1;
    (
        (
            Carried {
                left: shift(left_a, (back.0).0),
                room: (carried.1).0,
            },
            Carried {
                left: shift(left_b, (back.0).1),
                room: (carried.1).1,
            },
        ),
        (
            Moved {
                unused: (net.0).0,
                absorbed: sub(crate::list_sum(&a.left, 0), crate::list_sum(left_a, 0)),
                back: sub((net.0).0, (back.0).0),
                expired: head(left_a),
            },
            Moved {
                unused: (net.0).1,
                absorbed: sub(crate::list_sum(&b.left, 0), crate::list_sum(left_b, 0)),
                back: sub((net.0).1, (back.0).1),
                expired: head(left_b),
            },
        ),
    )
}

/// The year before's part of the required annual payment
/// (`US.priorYear`).
pub fn prior_year(tax: u128, agi: u128, separate: bool) -> u128 {
    let threshold = if separate { 7500000 } else { 15000000 };
    if threshold < agi {
        tax * 110 / 100
    } else {
        tax
    }
}

/// Whether a death gives what the dead person had a new cost, its worth that
/// day (`Law/US/Death.lean`): always, whoever died and whoever survives.
pub fn at_death(_died: Status, _spouse: Option<Status>) -> bool {
    true
}
