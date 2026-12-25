//! A US return's tax for a year (`Law/US/Return.lean`): what it reads of its
//! members, its taxable income, its tax in parts and the credits' limits.

use crate::schedule::{owed_all, rate_of, share, Schedule};
use crate::us::capital_gains::{gains_tax, stacked};
use crate::us::capital_loss::{
    absorbed, capital_allowed, carried_out, long_taxable, short_taxable, Capital, Losses,
};
use crate::us::foreign_tax_credit::{
    basket, counted, credit_on, foreign_in, same_category, Baskets, Category, PerCategory,
};
use crate::us::minimum_tax::{allowed, separate, tentative};
use crate::us::net_investment_income::niit;
use crate::us::rates::{filed, is_separate, rate_at, Exemption, Figures, Filing};
use crate::us::retirement::{early, taxable, Distribution, Plan};
use crate::us::social_security::included;
use crate::{add_sources, all_sources, div, min, sub, Income, PerSource, Source};

/// One member's year, as a US return reads it (`US.Received`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Received {
    pub income: Income,
    pub qualified: PerSource<u128>,
    pub distributions: Vec<Distribution>,
    pub benefits: u128,
    pub age: u128,
    pub loss: u128,
    pub carried: Losses,
    pub cash: u128,
    pub currency_loss: u64,
    pub currency_gain: u64,
    pub abroad: bool,
    pub short_gain: u128,
    pub short_loss: u128,
}

/// What a return reads of its members, added up (`US.Totals`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Totals {
    pub wages: u128,
    pub ordinary: u128,
    pub qualified: u128,
    pub capital: Capital,
    pub benefits: u128,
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

/// The members' totals from the `i`th on, added up (`US.totals`).
pub fn total(each: &Vec<Totals>, i: usize) -> Totals {
    if i < each.len() {
        add(&each[i], &total(each, i + 1))
    } else {
        zero()
    }
}

/// What a return counts of each distribution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Counts {
    /// The part included.
    Taxable,
    /// The part included, from a Canadian plan.
    Canadian,
    /// The part §72(t) reaches.
    Early,
    /// The part included, of a category from a source.
    In(Category, Source),
    /// The part included, from a source.
    At(Source),
}

fn counts(d: &Distribution, what: Counts) -> u128 {
    let included = match what {
        Counts::Early => return early(d),
        Counts::Taxable => true,
        Counts::Canadian => match d.plan {
            Plan::Canadian(_) => true,
            _ => false,
        },
        Counts::In(c, s) => same_category(d.category, c) && crate::same_source(d.source, s),
        Counts::At(s) => crate::same_source(d.source, s),
    };
    if included {
        taxable(d)
    } else {
        0
    }
}

/// What a return counts of all the distributions.
pub fn count(ds: &Vec<Distribution>, what: Counts) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < ds.len() {
        sum += counts(&ds[i], what);
        i += 1;
    }
    sum
}

/// Net investment currency gains are passive, sourced by tax home (§988(a)(3)).
fn currency_in(m: &Received, c: Category, s: Source) -> u128 {
    let source = if m.abroad { Source::Canada } else { Source::Us };
    if same_category(c, Category::Passive) && crate::same_source(s, source) {
        m.currency_gain as u128
    } else {
        0
    }
}

fn short_in(m: &Received, c: Category, s: Source) -> u128 {
    if same_category(c, Category::Passive) && crate::same_source(s, Source::Us) {
        m.short_gain
    } else {
        0
    }
}

fn foreign_of(m: &Received, c: Category, s: Source) -> u128 {
    foreign_in(&m.income, c, s)
        + count(&m.distributions, Counts::In(c, s))
        + currency_in(m, c, s)
        + short_in(m, c, s)
}

fn foreign_sources(m: &Received, c: Category) -> PerSource<u128> {
    PerSource {
        us: foreign_of(m, c, Source::Us),
        canada: foreign_of(m, c, Source::Canada),
        resourced: foreign_of(m, c, Source::Resourced),
    }
}

fn ordinary_of(m: &Received) -> u128 {
    let i = &m.income;
    let income = all_sources(&i.interest)
        + all_sources(&i.dividends)
        + all_sources(&i.pensions)
        + all_sources(&i.benefits);
    let included = count(&m.distributions, Counts::Taxable);
    sub(income, all_sources(&m.qualified)) + included + m.currency_gain as u128
}

fn investment_of(m: &Received) -> u128 {
    let i = &m.income;
    // §1411(c)(1): interest, dividends and net gain (`netInvestmentIncome`).
    let net = all_sources(&i.interest) + all_sources(&i.dividends) + all_sources(&i.gains);
    let canadian = count(&m.distributions, Counts::Canadian);
    net + canadian + m.currency_gain as u128 + m.short_gain
}

/// What one member's year adds to a return (`Received.totals`).
pub fn member_totals(m: &Received) -> Totals {
    let passive = foreign_sources(m, Category::Passive);
    Totals {
        wages: all_sources(&m.income.wages),
        ordinary: ordinary_of(m),
        qualified: all_sources(&m.qualified),
        capital: Capital {
            long_gain: all_sources(&m.income.gains),
            short_gain: m.short_gain,
            short: m.carried.short + m.short_loss,
            long: m.loss + m.carried.long,
        },
        benefits: m.benefits,
        investment: investment_of(m),
        early: count(&m.distributions, Counts::Early),
        aged: if 65 <= m.age { 1 } else { 0 },
        foreign: PerCategory {
            passive,
            general: foreign_sources(m, Category::General),
        },
        preferred: PerCategory {
            passive: add_sources(&m.qualified, &m.income.gains),
            general: crate::nothing(),
        },
        cash: m.cash,
        currency_loss: m.currency_loss as u128,
        foreign_loss: 0,
        own_income: passive.canada,
        own_gain: 0,
    }
}

// Taxable income

/// Adjusted net capital gain (`Totals.preferred`).
pub fn preferred(t: &Totals) -> u128 {
    t.qualified + long_taxable(&t.capital)
}

/// Gross income but for benefits, before the losses allowed (`US.beforeLoss`).
pub fn before_loss(t: &Totals) -> u128 {
    t.wages + t.ordinary + preferred(t) + short_taxable(&t.capital)
}

/// Adjusted gross income without §86 (`US.withoutBenefits`).
pub fn without_benefits(f: Filing, t: &Totals) -> u128 {
    sub(
        sub(before_loss(t), capital_allowed(f, &t.capital)),
        t.currency_loss,
    )
}

/// §86: the benefits included (`US.benefitsIncluded`).
pub fn benefits_included(f: Filing, t: &Totals) -> u128 {
    included(f, without_benefits(f, t), t.benefits)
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
    sub(offset, div(div(offset * tax, slice), top))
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
/// (`US.owed`, whose `t` is `totals members`).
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
