//! Sale evidence for the shared annual assembler. See Law/US/StockSales.lean.
//! This adapter supplies the passive credit weights only. The regular and
//! minimum tax, separate limitations, carryovers and both returns continue
//! through the original assembler.
use super::*;

/// A recognized portfolio stock disposition in the units of the two books.
/// `long` is the part of the US gain held long-term (§1222): all of it or
/// none for one sale; for the aggregate of an owner's unmatched gains, their
/// long-term part. A payment is USD cents. None means forecast.
#[derive(Clone, Copy, Debug)]
pub struct Sale {
    pub us: i128,
    pub canada: i128,
    pub long: i128,
    pub paid_us: Option<u128>,
    pub loss_rule: LossRule,
}

#[derive(Clone, Copy, Debug)]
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

/// Positive capital weights and unused losses in each category after
/// the capital gain limitation. Losses supplied here are allowable now.
/// The residual cent goes to the treaty category (StockSales.split).
pub fn capital_weights(
    canada: u128,
    treaty: u128,
    foreign_loss: u128,
    domestic_loss: u128,
) -> (u128, u128, u128, u128) {
    let same = min(foreign_loss, canada);
    let ordinary = canada - same;
    let positive = ordinary + treaty;
    let cut = stock_reduction(canada + treaty, foreign_loss, domestic_loss);
    let admitted = positive - cut;
    let first = canadian_part(admitted, ordinary, positive);
    (
        first,
        admitted - first,
        foreign_loss - same,
        domestic_loss - cut,
    )
}

/// Classify one disposition before any netting.
fn classify_sale(
    sale: Sale,
    abroad: bool,
    pool: u128,
    positive: u128,
    row: &mut Sources,
    canadian_weight: &mut u128,
) {
    let weight = to_nat(sale.canada);
    if sale.us <= 0 {
        let rule = sale.loss_rule;
        let lost = if sale.us == 0 {
            0
        } else {
            // Shift before negating so even i128::MIN has a magnitude.
            (-(sale.us + 1)) as u128 + 1
        };
        if foreign_stock_loss(abroad, rule.taxable_abroad, rule.highest_rate_ppm) {
            row.foreign_loss += lost;
        } else {
            row.domestic_loss += lost;
        }
        // No corresponding US gain. Treat Canadian-only ordinary stock
        // income as passive in the residence country for projection.
        *canadian_weight += weight;
        return;
    }
    let gain = to_nat(sale.us);
    let long = min(gain, to_nat(sale.long));
    if abroad && sale.paid_us.is_none() {
        row.estimated += 1;
    }
    match gain_source(abroad, gain, sale.paid_us, pool, weight, positive) {
        Source::Canada => {
            row.canadian_gain += gain;
            row.canadian_long += long;
            *canadian_weight += weight;
        }
        Source::Resourced => {
            row.treaty_gain += gain;
            row.treaty_long += long;
        }
        Source::Us => {
            row.domestic_gain += gain;
            row.domestic_long += long;
        }
    }
}

/// The Canadian inclusion and tax pool are already net of Canadian losses.
/// For forecasts apportion that tax by positive Canadian gain. A supplied
/// payment controls the source test alone, never the size of the credit.
fn classify(
    sales: &Vec<Sale>,
    residual: Option<Sale>,
    abroad: bool,
    pool: u128,
) -> (Sources, u128, u128) {
    let mut positive = 0;
    let mut i = 0;
    while i < sales.len() {
        positive += to_nat(sales[i].canada);
        i += 1;
    }
    if let Some(sale) = residual {
        positive += to_nat(sale.canada);
    }
    let mut result = Sources {
        canadian_gain: 0,
        treaty_gain: 0,
        domestic_gain: 0,
        foreign_loss: 0,
        domestic_loss: 0,
        estimated: 0,
        canadian_long: 0,
        treaty_long: 0,
        domestic_long: 0,
    };
    let mut canadian_weight = 0;
    let mut i = 0;
    while i < sales.len() {
        classify_sale(
            sales[i],
            abroad,
            pool,
            positive,
            &mut result,
            &mut canadian_weight,
        );
        i += 1;
    }
    if let Some(sale) = residual {
        classify_sale(
            sale,
            abroad,
            pool,
            positive,
            &mut result,
            &mut canadian_weight,
        );
    }
    (result, canadian_weight, positive)
}

/// Apply a reduction in proportion to the positive balances. Assign the
/// rounding remainder against the remaining balances, never below zero.
fn reduce(cell: &mut u128, left: &mut u128, total: &mut u128) {
    let take = share(min(*left, *total), *cell, *total);
    *total -= *cell;
    *left -= take;
    *cell -= take;
}

fn allocate(members: &Vec<usize>, filing: Filing, rows: &Vec<Sources>, basis: &mut Vec<Baskets>) {
    let mut foreign_loss = 0;
    let mut domestic_loss = 0;
    let mut gains = 0;
    let mut domestic_gain = 0;
    let mut i = 0;
    while i < members.len() {
        let p = members[i];
        i += 1;
        let r = rows[p];
        foreign_loss += r.foreign_loss;
        domestic_loss += r.domestic_loss;
        gains += r.canadian_gain + r.treaty_gain + r.domestic_gain;
        domestic_gain += r.domestic_gain;
    }
    if foreign_loss + domestic_loss == 0 {
        return;
    }
    // §1211(b). Do not use suspended losses to reduce current income.
    // Where both sources have losses, allocate use ratably in this projection.
    let used = min(foreign_loss + domestic_loss, gains + us::loss_limit(filing));
    let used_foreign = share(used, foreign_loss, foreign_loss + domestic_loss);
    let used_domestic = used - used_foreign;

    let mut canada = 0;
    let mut treaty_gain = 0;
    let mut i = 0;
    while i < members.len() {
        let p = members[i];
        i += 1;
        let r = rows[p];
        basis[p].passive.us -= r.domestic_gain;
        basis[p].passive.canada -= r.canadian_gain;
        basis[p].passive.resourced -= r.treaty_gain;
        canada += r.canadian_gain;
        treaty_gain += r.treaty_gain;
    }
    // §1.904(b)-1(a). A loss in the ordinary foreign category is
    // applied there first. It cannot itself cap the treaty category.
    // A domestic loss reduces domestic gains before it limits foreign gain.
    let mut left_us = sub(domestic_gain, used_domestic);
    let net_domestic_loss = sub(used_domestic, domestic_gain);
    let (mut left_ca, mut left_treaty, foreign_rest, domestic_rest) =
        capital_weights(canada, treaty_gain, used_foreign, net_domestic_loss);
    let mut i = 0;
    while i < members.len() {
        let p = members[i];
        i += 1;
        let r = rows[p];
        let u = share(left_us, r.domestic_gain, domestic_gain);
        basis[p].passive.us += u;
        left_us -= u;
        domestic_gain -= r.domestic_gain;
        let c = share(left_ca, r.canadian_gain, canada);
        let t = share(left_treaty, r.treaty_gain, treaty_gain);
        basis[p].passive.canada += c;
        basis[p].passive.resourced += t;
        left_ca -= c;
        left_treaty -= t;
        canada -= r.canadian_gain;
        treaty_gain -= r.treaty_gain;
    }
    // §904(f)(5). Use the same-category base, then the other positive
    // foreign categories proportionately, then domestic income. The annual
    // projection does not maintain future recapture accounts.
    let mut local = 0;
    let mut other = 0;
    let mut domestic = 0;
    let mut p = 0;
    while p < basis.len() {
        if contains(members, p) {
            let b = &basis[p];
            local += b.passive.canada;
            other += b.passive.resourced;
            other += b.general.canada;
            other += b.general.resourced;
            domestic += b.passive.us;
            domestic += b.general.us;
        }
        p += 1;
    }
    // Visit each group in person-index order, matching the order in which
    // the balances were totaled. This fixes where the last cent is applied.
    let mut rest = foreign_rest;
    let mut p = 0;
    while p < basis.len() {
        if contains(members, p) {
            reduce(&mut basis[p].passive.canada, &mut rest, &mut local);
        }
        p += 1;
    }
    let mut p = 0;
    while p < basis.len() {
        if contains(members, p) {
            let b = &mut basis[p];
            reduce(&mut b.passive.resourced, &mut rest, &mut other);
            reduce(&mut b.general.canada, &mut rest, &mut other);
            reduce(&mut b.general.resourced, &mut rest, &mut other);
        }
        p += 1;
    }
    let mut left = rest + domestic_rest;
    let mut p = 0;
    while p < basis.len() {
        if contains(members, p) {
            let b = &mut basis[p];
            reduce(&mut b.passive.us, &mut left, &mut domestic);
            reduce(&mut b.general.us, &mut left, &mut domestic);
        }
        p += 1;
    }
}

fn without_aggregate(passive: PerSource<u128>, source: Source, gain: u128) -> PerSource<u128> {
    match source {
        Source::Canada => PerSource {
            canada: passive.canada - gain,
            ..passive
        },
        Source::Resourced => PerSource {
            resourced: passive.resourced - gain,
            ..passive
        },
        Source::Us => PerSource {
            us: passive.us - gain,
            ..passive
        },
    }
}

fn prepare(
    input: &Input,
    paid: &Vec<Payment>,
    sales: &[Vec<Sale>],
    y: &mut Year1,
) -> (Vec<Baskets>, Vec<Sources>) {
    let mut basis = Vec::new();
    let mut rows = Vec::new();
    let empty = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        let member = &input.people[p];
        let abroad = member.facts.status.resident_in_canada;
        let mut x = y.filed[p];
        let net = sub(canada::capital(&x.income), canada::loss_deduction(&x));
        // The preliminary treaty stage computes both views for every person.
        // A person outside the Canadian tax view owes no modeled Canadian
        // tax and cannot generate a credit from that hypothetical calculation.
        if !member.canada_view.taxes {
            y.canada_paid[p] = us::zero().foreign;
            y.treaty[p] = FromUs {
                wages: 0,
                dividends: 0,
                pensions: 0,
            };
        }
        let base = if net == 0 || !member.canada_view.taxes {
            None
        } else {
            let xs = items(&input.wrappers, &input.canada_shelters, paid, &y.paid[p]);
            let mut b = ca_base_at(abroad, paid, &input.paid, &xs, net, Source::Canada, 0);
            let from_us = b.wages.us + b.dividends.us + b.pensions.us;
            b.dividends.us = sub(b.dividends.us, sub(from_us, x.foreign));
            x.foreign_tax = 0;
            let tax = canada::return_tax(&input.canada_rates, &x);
            Some((b, tax))
        };
        let pool = match &base {
            Some((b, tax)) => share(*tax, net, income_total(b)),
            None => 0,
        };
        let linked = if p < sales.len() { &sales[p] } else { &empty };
        let mut given_us = 0;
        let mut given_ca = 0;
        let mut given_long = 0;
        let mut i = 0;
        while i < linked.len() {
            given_us += linked[i].us;
            given_ca += linked[i].canada;
            given_long += linked[i].long;
            i += 1;
        }
        let short = member.us_short_gain as i128 - member.us_short_loss as i128;
        let remaining_us = short + y.us_gain[p] - given_us;
        let ca = y.ca_gain[p] - given_ca;
        // An annual opening balance, unmatched deemed disposition or cent
        // difference is a proxy. Never attach a known tax payment to it.
        let residual = if remaining_us != 0 || ca != 0 {
            Some(Sale::projection(
                remaining_us,
                ca,
                y.us_gain[p] - given_long,
            ))
        } else {
            None
        };
        let (mut row, weight, positive) = classify(linked, residual, abroad, pool);
        let carry = &member.carried.us_losses;
        if abroad {
            row.foreign_loss += carry.short + carry.long;
        } else {
            row.domestic_loss += carry.short + carry.long;
        }
        if let Some((mut b, tax)) = base {
            b.gains.canada = canadian_part(net, weight, positive);
            b.gains.resourced = net - b.gains.canada;
            let passive = &mut y.canada_paid[p].passive;
            passive.canada = us::tax_on(tax, &b, Category::Passive, Source::Canada);
            passive.resourced = us::tax_on(tax, &b, Category::Passive, Source::Resourced);
        }
        if !abroad {
            y.gain_at[p] = Source::Us;
        }
        let received = received_of(input, y, p);
        let mut amounts = us::member_totals(&input.us_figures.limits, &received).foreign;
        let old = to_nat(y.us_gain[p]) + member.us_short_gain as u128;
        amounts.passive = without_aggregate(amounts.passive, y.gain_at[p], old);
        amounts.passive.us += row.domestic_gain;
        amounts.passive.canada += row.canadian_gain;
        amounts.passive.resourced += row.treaty_gain;
        basis.push(amounts);
        rows.push(row);
        p += 1;
    }
    let legal = views(&input.people, true);
    let groups = us_groups(
        &legal,
        &filers(&input.people, &legal, &y.paid, &y.us_gain, true),
        input.joint,
    );
    let mut g = 0;
    while g < groups.len() {
        allocate(&groups[g].0, groups[g].1, &rows, &mut basis);
        g += 1;
    }
    (basis, rows)
}

/// The common-unit projection. Opening aggregates with no linked trades
/// are explicitly treated as one estimated residual per owner.
pub fn project(input: &Input, sales: &[Vec<Sale>]) -> (Returns, Vec<Sources>) {
    let mut y = year1(input);
    let (basis, rows) = prepare(input, &input.paid, sales, &mut y);
    let preferred = preferred_cells(input, &y, &rows);
    (
        assemble_from(input, &input.paid, &y, Some((&basis, &preferred))),
        rows,
    )
}

/// Each person's gross income that §1(h) taxes, by category and source:
/// their qualified dividends, and the long-term part of the gains their
/// sales source in each place.
fn preferred_cells(input: &Input, y: &Year1, rows: &Vec<Sources>) -> Vec<Baskets> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        let q = received_of(input, y, p).qualified;
        let r = rows[p];
        out.push(PerCategory {
            passive: PerSource {
                us: q.us + r.domestic_long,
                canada: q.canada + r.canadian_long,
                resourced: q.resourced + r.treaty_long,
            },
            general: crate::nothing(),
        });
        p += 1;
    }
    out
}
