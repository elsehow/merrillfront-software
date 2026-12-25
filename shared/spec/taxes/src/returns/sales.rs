//! What each person's sales come to and the treaty's credits that follow,
//! one person at a time: `StockSales.classify`, and `Returns.Stage` from
//! `pool` to `opening`.
use super::treaty_stage::Member;
use super::{foreign_stock_loss, from_us_total, FromUs};
use crate::schedule::share;
use crate::treaty;
use crate::us::{self, Baskets, Category, PerCategory};
use crate::{income_total, min, same_source, sub, to_nat, Income, PerSource, Source};

/// A recognized portfolio stock disposition in the units of the two books.
/// `long` is the part of the US gain held long-term (§1222): all of it or
/// none for one sale; for the aggregate of an owner's unmatched gains, their
/// long-term part. A payment is USD cents. None means forecast.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sale {
    pub us: i128,
    pub canada: i128,
    pub long: i128,
    pub paid_us: Option<u128>,
    pub loss_rule: LossRule,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LossRule {
    pub taxable_abroad: bool,
    pub highest_rate_ppm: u32,
}

impl Sale {
    /// Planning assumption for ordinary taxable stock in British Columbia.
    /// Half inclusion at the 53.5% top combined marginal rate.
    pub fn projection(us: i128, canada: i128, long: i128) -> Self {
        Self {
            us,
            canada,
            long,
            paid_us: None,
            loss_rule: LossRule {
                taxable_abroad: true,
                highest_rate_ppm: 267_500,
            },
        }
    }
}

#[derive(Default, Debug, Clone, Copy, PartialEq, Eq)]
pub struct Sources {
    pub canadian_gain: u128,
    pub treaty_gain: u128,
    pub domestic_gain: u128,
    pub foreign_loss: u128,
    pub domestic_loss: u128,
    pub estimated: usize,
    /// The long-term part of each source's gains (§1222).
    pub canadian_long: u128,
    pub treaty_long: u128,
    pub domestic_long: u128,
}

/// The payment test is applied to a gain before netting. An observed
/// payment replaces the estimate, including a reported zero.
pub fn gain_source(
    abroad: bool,
    gain: u128,
    paid: Option<u128>,
    pool: u128,
    weight: u128,
    positive: u128,
) -> Source {
    // Article XXIV does not re-source the domestic stock of a US resident.
    if !abroad {
        return Source::Us;
    }
    let payment = match paid {
        Some(amount) => amount,
        None => share(pool, weight, positive),
    };
    treaty::source(abroad, gain, treaty::Item::Gains(payment))
}

/// Gains and losses by source before netting (`StockSales.Classification`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Classification {
    pub canadian_gain: u128,
    pub treaty_gain: u128,
    pub domestic_gain: u128,
    pub foreign_loss: u128,
    pub domestic_loss: u128,
    pub canadian_weight: u128,
    pub estimated: usize,
    pub canadian_long: u128,
    pub treaty_long: u128,
    pub domestic_long: u128,
}

const NONE: Classification = Classification {
    canadian_gain: 0,
    treaty_gain: 0,
    domestic_gain: 0,
    foreign_loss: 0,
    domestic_loss: 0,
    canadian_weight: 0,
    estimated: 0,
    canadian_long: 0,
    treaty_long: 0,
    domestic_long: 0,
};

/// `Classification.add`.
fn add(a: Classification, b: Classification) -> Classification {
    Classification {
        canadian_gain: a.canadian_gain + b.canadian_gain,
        treaty_gain: a.treaty_gain + b.treaty_gain,
        domestic_gain: a.domestic_gain + b.domestic_gain,
        foreign_loss: a.foreign_loss + b.foreign_loss,
        domestic_loss: a.domestic_loss + b.domestic_loss,
        canadian_weight: a.canadian_weight + b.canadian_weight,
        estimated: a.estimated + b.estimated,
        canadian_long: a.canadian_long + b.canadian_long,
        treaty_long: a.treaty_long + b.treaty_long,
        domestic_long: a.domestic_long + b.domestic_long,
    }
}

/// One disposition's source (`StockSales.classify`).
fn classify(abroad: bool, pool: u128, positive: u128, sale: Sale) -> Classification {
    let canadian_weight = to_nat(sale.canada);
    if sale.us <= 0 {
        let lost = crate::loss(sale.us);
        let rule = sale.loss_rule;
        return if foreign_stock_loss(abroad, rule.taxable_abroad, rule.highest_rate_ppm) {
            Classification {
                foreign_loss: lost,
                canadian_weight,
                ..NONE
            }
        } else {
            Classification {
                domestic_loss: lost,
                canadian_weight,
                ..NONE
            }
        };
    }
    let gain = to_nat(sale.us);
    let long = min(gain, to_nat(sale.long));
    let estimated = if abroad && sale.paid_us.is_none() {
        1
    } else {
        0
    };
    match gain_source(abroad, gain, sale.paid_us, pool, canadian_weight, positive) {
        Source::Canada => Classification {
            canadian_gain: gain,
            canadian_weight,
            estimated,
            canadian_long: long,
            ..NONE
        },
        Source::Resourced => Classification {
            treaty_gain: gain,
            estimated,
            treaty_long: long,
            ..NONE
        },
        Source::Us => Classification {
            domestic_gain: gain,
            estimated,
            domestic_long: long,
            ..NONE
        },
    }
}

/// `StockSales.classifyAll`.
fn classify_all(abroad: bool, pool: u128, positive: u128, sales: &Vec<Sale>) -> Classification {
    let mut all = NONE;
    let mut i = 0;
    while i < sales.len() {
        all = add(all, classify(abroad, pool, positive, sales[i]));
        i += 1;
    }
    all
}

/// A person's sales together: their US and Canadian gains, the long-term part
/// of the US gains, and the Canadian gains above nothing.
struct Together {
    us: i128,
    canada: i128,
    long: i128,
    positive: u128,
}

fn together(sales: &Vec<Sale>) -> Together {
    let mut t = Together {
        us: 0,
        canada: 0,
        long: 0,
        positive: 0,
    };
    let mut i = 0;
    while i < sales.len() {
        let s = sales[i];
        t = Together {
            us: t.us + s.us,
            canada: t.canada + s.canada,
            long: t.long + s.long,
            positive: t.positive + to_nat(s.canada),
        };
        i += 1;
    }
    t
}

/// The year's gains no sale accounts for (`StockSales.residual`).
fn residual(us: i128, canada: i128, long: i128) -> Option<Sale> {
    if us == 0 && canada == 0 {
        None
    } else {
        Some(Sale::projection(us, canada, long))
    }
}

/// `sourced`, `opening`, `treaty` and `canadaPaid`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemberSales {
    pub sourced: Sources,
    pub opening: Baskets,
    pub treaty: FromUs,
    pub canada_paid: Baskets,
}

/// `Classification.withCarried`.
fn with_carried(c: Classification, abroad: bool, carried: u128) -> Sources {
    Sources {
        canadian_gain: c.canadian_gain,
        treaty_gain: c.treaty_gain,
        domestic_gain: c.domestic_gain,
        foreign_loss: c.foreign_loss + if abroad { carried } else { 0 },
        domestic_loss: c.domestic_loss + if abroad { 0 } else { carried },
        estimated: c.estimated,
        canadian_long: c.canadian_long,
        treaty_long: c.treaty_long,
        domestic_long: c.domestic_long,
    }
}

/// `usCredit` of one kind: the treaty's credit, and what is left of Canada's tax.
fn us_credit(
    m: &Member,
    us_tax: u128,
    at_source: u128,
    income: u128,
    total: u128,
    creditable: u128,
) -> (u128, u128) {
    let canada_on = share(m.before, income, total);
    let credited = share(
        sub(m.before, m.after),
        creditable,
        from_us_total(&m.creditable),
    );
    (
        treaty::us_credit(us_tax, at_source, canada_on, credited),
        treaty::leftover(us_tax, at_source, canada_on, credited),
    )
}

/// Canada's tax on a category's income from a source, for §904
/// (`canadaPaid`).
fn canada_paid_on(left: &FromUs, before: u128, base: &Income, c: Category, s: Source) -> u128 {
    if same_source(s, Source::Us) {
        match c {
            Category::Passive => left.dividends + (left.pensions + 0),
            Category::General => left.wages + 0,
        }
    } else {
        us::tax_on(before, base, c, s)
    }
}

fn canada_paid_sources(left: &FromUs, before: u128, base: &Income, c: Category) -> PerSource<u128> {
    PerSource {
        us: canada_paid_on(left, before, base, c, Source::Us),
        canada: canada_paid_on(left, before, base, c, Source::Canada),
        resourced: canada_paid_on(left, before, base, c, Source::Resourced),
    }
}

/// `treaty` and `canadaPaid`, none for a person Canada does not tax.
fn credits(m: &Member, base: &Income) -> (FromUs, Baskets) {
    if !m.taxes {
        let none = FromUs {
            wages: 0,
            dividends: 0,
            pensions: 0,
        };
        return (none, us::zero().foreign);
    }
    let total = income_total(base);
    let w = us_credit(
        m,
        m.us_tax.wages,
        m.at_source.wages,
        base.wages.us,
        total,
        m.creditable.wages,
    );
    let d = us_credit(
        m,
        m.us_tax.dividends,
        m.at_source.dividends,
        base.dividends.us,
        total,
        m.creditable.dividends,
    );
    let n = us_credit(
        m,
        m.us_tax.pensions,
        m.at_source.pensions,
        base.pensions.us,
        total,
        m.creditable.pensions,
    );
    let left = FromUs {
        wages: w.1,
        dividends: d.1,
        pensions: n.1,
    };
    (
        FromUs {
            wages: w.0,
            dividends: d.0,
            pensions: n.0,
        },
        PerCategory {
            passive: canada_paid_sources(&left, m.before, base, Category::Passive),
            general: canada_paid_sources(&left, m.before, base, Category::General),
        },
    )
}

/// `opening`: the receipt's foreign income, the year's gains replaced by the
/// gains the sales source.
fn opening(m: &Member, r: &Sources) -> Baskets {
    let gains = to_nat(m.us_gain) + to_nat(m.short);
    PerCategory {
        passive: PerSource {
            us: sub(m.totals.foreign.passive.us, gains) + r.domestic_gain,
            canada: m.totals.foreign.passive.canada + r.canadian_gain,
            resourced: m.totals.foreign.passive.resourced + r.treaty_gain,
        },
        general: m.totals.foreign.general,
    }
}

/// The estimate of Canada's tax on a person's gains (`pool`).
fn pool(m: &Member) -> u128 {
    if m.taxes {
        share(m.before, m.net_gain, income_total(&m.base))
    } else {
        0
    }
}

/// The gains above nothing in Canada of the sales and what is left over (`positive`).
fn positive(t: &Together, rest: Option<Sale>) -> u128 {
    match rest {
        None => t.positive,
        Some(s) => t.positive + to_nat(s.canada),
    }
}

/// `classified`: the sales, then what is left over.
fn classified(m: &Member, positive: u128, sales: &Vec<Sale>, rest: Option<Sale>) -> Classification {
    let pool = pool(m);
    let c = classify_all(m.abroad, pool, positive, sales);
    match rest {
        None => c,
        Some(s) => add(c, classify(m.abroad, pool, positive, s)),
    }
}

/// `base`: Canada's income, its net gain split as the sales source it.
fn base(m: &Member, weight: u128, positive: u128) -> Income {
    let ordinary = share(m.net_gain, weight, positive);
    Income {
        gains: PerSource {
            us: 0,
            canada: ordinary,
            resourced: sub(m.net_gain, ordinary),
        },
        ..m.base
    }
}

/// One person's stages from `pool` to `opening`.
pub fn member_sales(m: &Member, sales: &Vec<Sale>) -> MemberSales {
    let t = together(sales);
    let rest = residual(
        m.short + m.us_gain - t.us,
        m.ca_gain - t.canada,
        m.us_gain - t.long,
    );
    let positive = positive(&t, rest);
    let c = classified(m, positive, sales, rest);
    let sourced = with_carried(c, m.abroad, m.carried.short + m.carried.long);
    let (treaty, canada_paid) = credits(m, &base(m, c.canadian_weight, positive));
    MemberSales {
        opening: opening(m, &sourced),
        sourced,
        treaty,
        canada_paid,
    }
}

/// Everyone's. A person past the end of `sales` has none.
pub fn members_sales(members: &Vec<Member>, sales: &Vec<Vec<Sale>>) -> Vec<MemberSales> {
    let empty = Vec::new();
    let mut out = Vec::new();
    let mut p = 0;
    while p < members.len() {
        out.push(member_sales(
            &members[p],
            if p < sales.len() { &sales[p] } else { &empty },
        ));
        p += 1;
    }
    out
}
