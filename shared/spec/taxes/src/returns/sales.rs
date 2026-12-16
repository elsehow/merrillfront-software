//! Sale evidence for the shared annual assembler. See Law/US/StockSales.lean.
//! This adapter supplies the passive credit weights only. The regular and
//! minimum tax, separate limitations, carryovers and both returns continue
//! through the original assembler.
use super::*;

/// A recognized portfolio stock disposition in the units of the two books.
/// A payment is USD cents translated at the credit quote. None means forecast.
#[derive(Clone, Copy, Debug)]
pub struct Sale {
    pub us: i128,
    pub canada: i128,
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
    pub fn projection(us: i128, canada: i128) -> Self {
        Self {
            us,
            canada,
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
    quote: Option<crate::currency::Quote>,
) -> Source {
    // Article XXIV does not re-source the domestic stock of a US resident.
    if !abroad {
        return Source::Us;
    }
    let payment = match paid {
        Some(amount) => amount,
        None => credit_amount(share(pool, weight, positive), quote),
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

/// The Canadian inclusion and tax pool are already net of Canadian losses.
/// For forecasts apportion that tax by positive Canadian gain. A supplied
/// payment controls the source test alone, never the size of the credit.
fn classify(
    sales: &[Sale],
    abroad: bool,
    pool: u128,
    quote: Option<crate::currency::Quote>,
) -> (Sources, u128, u128) {
    let mut result = Sources::default();
    let positive: u128 = sales.iter().map(|s| to_nat(s.canada)).sum();
    let mut canadian_weight = 0;
    for sale in sales {
        let weight = to_nat(sale.canada);
        if sale.us <= 0 {
            let rule = sale.loss_rule;
            if foreign_stock_loss(abroad, rule.taxable_abroad, rule.highest_rate_ppm) {
                result.foreign_loss += sale.us.unsigned_abs();
            } else {
                result.domestic_loss += sale.us.unsigned_abs();
            }
            // No corresponding US gain. Treat Canadian-only ordinary stock
            // income as passive in the residence country for projection.
            canadian_weight += weight;
            continue;
        }
        let gain = sale.us as u128;
        result.estimated += usize::from(abroad && sale.paid_us.is_none());
        match gain_source(abroad, gain, sale.paid_us, pool, weight, positive, quote) {
            Source::Canada => {
                result.canadian_gain += gain;
                canadian_weight += weight;
            }
            Source::Resourced => result.treaty_gain += gain,
            Source::Us => result.domestic_gain += gain,
        }
    }
    (result, canadian_weight, positive)
}

/// Apply a reduction in proportion to the positive balances. Assign the
/// rounding remainder against the remaining balances, never below zero.
fn reduce(amount: u128, cells: &mut [&mut u128]) -> u128 {
    let mut total: u128 = cells.iter().map(|v| **v).sum();
    let mut left = amount;
    for cell in cells {
        let take = share(left.min(total), **cell, total);
        total -= **cell;
        left -= take;
        **cell -= take;
    }
    left
}

fn allocate(members: &[usize], filing: Filing, rows: &[Sources], basis: &mut [Baskets]) {
    let mut foreign_loss = 0;
    let mut domestic_loss = 0;
    let mut gains = 0;
    let mut domestic_gain = 0;
    for &p in members {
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
    for &p in members {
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
    for &p in members {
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
    let mut local = Vec::new();
    let mut other = Vec::new();
    let mut domestic = Vec::new();
    for (p, b) in basis.iter_mut().enumerate() {
        if members.contains(&p) {
            local.push(&mut b.passive.canada);
            other.extend([
                &mut b.passive.resourced,
                &mut b.general.canada,
                &mut b.general.resourced,
            ]);
            domestic.extend([&mut b.passive.us, &mut b.general.us]);
        }
    }
    let rest = reduce(foreign_rest, &mut local);
    let excess = reduce(rest, &mut other);
    reduce(excess + domestic_rest, &mut domestic);
}

fn prepare(
    input: &Input,
    paid: &Vec<Payment>,
    quotes: Option<&Vec<CreditQuotes>>,
    sales: &[Vec<Sale>],
    y: &mut Year1,
) -> (Vec<Baskets>, Vec<Sources>) {
    let mut basis = Vec::with_capacity(input.people.len());
    let mut rows = Vec::with_capacity(input.people.len());
    for (p, member) in input.people.iter().enumerate() {
        let abroad = member.facts.status.resident_in_canada;
        let quote = quotes.map(|v| v[p].cad_to_usd);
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
        let mut base = if net == 0 || !member.canada_view.taxes {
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
        let pool = base
            .as_ref()
            .map_or(0, |(b, tax)| share(*tax, net, income_total(b)));
        let given = sales.get(p).map_or(&[][..], Vec::as_slice);
        let mut complete = std::borrow::Cow::Borrowed(given);
        let short = member.us_short_gain as i128 - member.us_short_loss as i128;
        let us = short + y.us_gain[p] - given.iter().map(|s| s.us).sum::<i128>();
        let ca = y.ca_gain[p] - given.iter().map(|s| s.canada).sum::<i128>();
        // An annual opening balance, unmatched deemed disposition or cent
        // difference is a proxy. Never attach a known tax payment to it.
        if us != 0 || ca != 0 {
            complete.to_mut().push(Sale::projection(us, ca));
        }
        let (mut row, weight, positive) = classify(&complete, abroad, pool, quote);
        let carry = &member.carried.us_losses;
        if abroad {
            row.foreign_loss += carry.short + carry.long;
        } else {
            row.domestic_loss += carry.short + carry.long;
        }
        if let Some((b, tax)) = &mut base {
            b.gains.canada = canadian_part(net, weight, positive);
            b.gains.resourced = net - b.gains.canada;
            let passive = &mut y.canada_paid[p].passive;
            passive.canada = credit_amount(
                us::tax_on(*tax, b, Category::Passive, Source::Canada),
                quote,
            );
            passive.resourced = credit_amount(
                us::tax_on(*tax, b, Category::Passive, Source::Resourced),
                quote,
            );
        }
        if !abroad {
            y.gain_at[p] = Source::Us;
        }
        let received = received_of(input, y, p);
        let mut amounts = us::member_totals(&input.us_figures.limits, &received).foreign;
        let old = to_nat(y.us_gain[p]) + member.us_short_gain as u128;
        match y.gain_at[p] {
            Source::Canada => amounts.passive.canada -= old,
            Source::Resourced => amounts.passive.resourced -= old,
            Source::Us => amounts.passive.us -= old,
        }
        amounts.passive.us += row.domestic_gain;
        amounts.passive.canada += row.canadian_gain;
        amounts.passive.resourced += row.treaty_gain;
        basis.push(amounts);
        rows.push(row);
    }
    let legal = views(&input.people, true);
    let groups = us_groups(
        &legal,
        &filers(&input.people, &legal, &y.paid, &y.us_gain, true),
        input.joint,
    );
    for (members, filing) in groups {
        allocate(&members, filing, &rows, &mut basis);
    }
    (basis, rows)
}

/// The common-unit projection. Opening aggregates with no linked trades
/// are explicitly treated as one estimated residual per owner.
pub fn project(input: &Input, sales: &[Vec<Sale>]) -> (Returns, Vec<Sources>) {
    let mut y = year1(input);
    let (basis, rows) = prepare(input, &input.paid, None, sales, &mut y);
    (assemble_from(input, &input.paid, &y, Some(&basis)), rows)
}

/// Paired books, with Canadian amounts and tax in CAD cents until conversion.
pub fn native(
    input: &Input,
    amounts: &Vec<CanadaAmounts>,
    quotes: &Vec<CreditQuotes>,
    sales: &[Vec<Sale>],
) -> Option<(Returns, Vec<Sources>)> {
    if input.paid.len() != amounts.len()
        || input.people.len() != quotes.len()
        || quotes.iter().any(|q| {
            q.usd_to_cad.numerator == 0
                || q.usd_to_cad.denominator == 0
                || q.cad_to_usd.numerator == 0
                || q.cad_to_usd.denominator == 0
        })
    {
        return None;
    }
    let paid = input
        .paid
        .iter()
        .zip(amounts)
        .map(|(p, a)| canadian_payment(p, a))
        .collect();
    let mut y = year1_at(input, &paid, Some(quotes));
    let (basis, rows) = prepare(input, &paid, Some(quotes), sales, &mut y);
    Some((assemble_from(input, &paid, &y, Some(&basis)), rows))
}
