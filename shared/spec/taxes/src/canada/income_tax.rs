//! A Canadian return's tax (`Law/Canada/IncomeTax.lean`): one person's federal
//! and BC tax for a year, the OAS recovery tax, the minimum tax and what is
//! deducted of what was carried.

use crate::canada::foreign_tax_credit::{taxable_capital_gain, FIFTEEN};
use crate::canada::payroll::{credited, enhanced, Payroll};
use crate::schedule::{check, credit, owed_all, rate_of, Schedule};
use crate::{div, max, min, sub};

/// A fraction (`Canada.Fraction`): `num` over `den`, more than none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fraction {
    pub num: u128,
    pub den: u128,
}

/// A fraction of `amount`, in millionths of a cent (`Fraction.millionths`).
fn millionths(f: &Fraction, amount: u128) -> u128 {
    amount * 1000000 * f.num / f.den
}

/// An amount that falls by `rate` of income above `start`
/// (`Canada.Tapered`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tapered {
    pub amount: u128,
    pub start: u128,
    pub rate: u128,
}

/// `Tapered.amountAt`.
pub fn amount_at(t: &Tapered, income: u128) -> u128 {
    sub(t.amount, rate_of(t.rate, sub(income, t.start)))
}

/// The federal or BC part of a return (`Canada.Part`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub schedule: Schedule,
    pub basic: u128,
    pub basic_cut: u128,
    pub basic_from: u128,
    pub basic_width: u128,
    pub age: Tapered,
    pub pension: u128,
    pub employment: u128,
    pub reduction: Tapered,
    pub other_credit: Fraction,
    pub eligible_credit: Fraction,
    pub gift_rate: u128,
    pub gift_first: u128,
}

/// The lowest rate (`Part.lowest`): the first band's, or the top's.
pub fn lowest(p: &Part) -> u128 {
    if 0 < p.schedule.bands.len() {
        p.schedule.bands[0].rate
    } else {
        p.schedule.top
    }
}

/// `Part.basicAmount`.
pub fn basic_amount(p: &Part, income: u128) -> u128 {
    sub(
        p.basic,
        div(
            p.basic_cut * min(sub(income, p.basic_from), p.basic_width),
            p.basic_width,
        ),
    )
}

/// Where a part's highest rate starts (`Part.topFrom`).
fn top_from(p: &Part) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < p.schedule.bands.len() {
        sum += p.schedule.bands[i].width;
        i += 1;
    }
    sum
}

/// `Part.dividendCredit`.
fn dividend_credit(p: &Part, other_up: u128, eligible_up: u128) -> u128 {
    millionths(&p.other_credit, other_up) + millionths(&p.eligible_credit, eligible_up)
}

/// Canada's and BC's figures for a year (`Canada.Rates`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rates {
    pub rrsp_limit: u128,
    pub federal: Part,
    pub province: Part,
    pub payroll: Payroll,
    pub oas_threshold: u128,
    pub minimum_exemption: u128,
    pub instalment_threshold: u128,
}

fn check_part(p: &Part) {
    check(&p.schedule);
    assert!(p.age.rate <= 1000000);
    assert!(p.reduction.rate <= 1000000);
    assert!(0 < p.other_credit.den);
    assert!(0 < p.eligible_credit.den);
    assert!(p.gift_rate <= 1000000);
}

/// Refuses figures with a rate over 100% or a fraction over nothing.
pub fn check_rates(r: &Rates) {
    check_part(&r.federal);
    check_part(&r.province);
    assert!(r.payroll.base <= 1000000);
    assert!(r.payroll.first <= 1000000);
    assert!(r.payroll.second <= 1000000);
    assert!(r.payroll.ei <= 1000000);
}

/// A person's income as Canada reads it (`Canada.Income`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Income {
    pub employment: u128,
    pub pension: u128,
    pub arrangement: u128,
    pub cpp: u128,
    pub oas: u128,
    /// What a tax convention exempts of what is here.
    pub exempt: u128,
    pub rrsp: u128,
    pub rrif: u128,
    pub interest: u128,
    pub eligible: u128,
    pub other: u128,
    pub gains: u128,
    pub losses: u128,
    /// EI maternity and parental benefits (ITA 56(1)(a)(iv)).
    pub parental_ei: u128,
    /// Part of employment exempt from EI premiums, still pensionable.
    pub top_up: u128,
}

/// `Income.received`.
pub fn received(i: &Income) -> u128 {
    i.employment
        + i.pension
        + i.arrangement
        + i.cpp
        + i.oas
        + i.rrsp
        + i.rrif
        + i.interest
        + i.eligible
        + i.other
        + i.parental_ei
}

/// `Income.otherUp`: s. 82(1)(b)(i)'s gross-up.
fn other_up(i: &Income) -> u128 {
    rate_of(150000, i.other)
}

/// `Income.eligibleUp`: s. 82(1)(b)(ii)'s gross-up.
fn eligible_up(i: &Income) -> u128 {
    rate_of(380000, i.eligible)
}

/// `Income.capital`.
pub fn capital(i: &Income) -> u128 {
    sub(
        taxable_capital_gain(i.gains),
        taxable_capital_gain(i.losses),
    )
}

/// One person's Canadian return (`Canada.Return`), never of a year of
/// departure: `Returns.of` files none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Return {
    pub income: Income,
    pub aged: bool,
    pub rrsp_deduction: u128,
    pub foreign: u128,
    pub foreign_tax: u128,
    pub carried: u128,
    pub net_capital_losses: u128,
    pub gifts: u128,
    pub death_year: bool,
}

/// The minimum tax's rate (`Canada.minimumRate`).
const MINIMUM_RATE: u128 = 205000;

/// `Return.adjusted`.
fn adjusted(r: &Rates, x: &Return) -> u128 {
    sub(
        sub(
            received(&x.income) + other_up(&x.income) + eligible_up(&x.income) + capital(&x.income),
            x.rrsp_deduction,
        ),
        enhanced(&r.payroll, x.income.employment),
    )
}

/// The OAS recovery tax at an adjusted income.
fn recovery_from(r: &Rates, x: &Return, adjusted: u128) -> u128 {
    if x.income.oas == 0 {
        return 0;
    }
    let over = sub(adjusted, r.oas_threshold);
    min(x.income.oas, rate_of(FIFTEEN, over))
}

/// The OAS recovery tax (`Return.recovery`).
pub fn recovery(r: &Rates, x: &Return) -> u128 {
    recovery_from(r, x, adjusted(r, x))
}

/// Net income (`Return.net`).
pub fn net(r: &Rates, x: &Return) -> u128 {
    let a = adjusted(r, x);
    sub(a, recovery_from(r, x, a))
}

/// s. 111(1)(b): the net capital losses deducted (`Return.lossDeduction`).
pub fn loss_deduction(x: &Return) -> u128 {
    min(x.net_capital_losses, capital(&x.income))
}

/// s. 111(8): the year's net capital loss (`Return.netCapitalLoss`).
pub fn net_capital_loss(x: &Return) -> u128 {
    sub(
        taxable_capital_gain(x.income.losses),
        taxable_capital_gain(x.income.gains),
    )
}

/// Taxable income (`Return.taxable`).
pub fn taxable(r: &Rates, x: &Return) -> u128 {
    sub(sub(net(r, x), x.income.exempt), loss_deduction(x))
}

/// `Return.pensionIncome`.
fn pension_income(x: &Return) -> u128 {
    if x.aged {
        x.income.pension + x.income.rrif
    } else {
        x.income.pension
    }
}

/// The amounts a part credits at its lowest rate (`Return.amounts`).
fn amounts(r: &Rates, x: &Return, p: &Part) -> u128 {
    let n = net(r, x);
    basic_amount(p, n)
        + (if x.aged { amount_at(&p.age, n) } else { 0 })
        + min(p.pension, pension_income(x))
        + min(p.employment, x.income.employment)
        + credited(&r.payroll, x.income.employment, x.income.top_up)
}

/// `Return.reduction`.
fn reduction(r: &Rates, x: &Return, p: &Part) -> u128 {
    amount_at(&p.reduction, net(r, x))
}

/// s. 118.1(1), "total gifts" (`Return.totalGifts`): 75% of income at most.
pub fn total_gifts(r: &Rates, x: &Return) -> u128 {
    min(x.gifts, rate_of(750000, net(r, x)))
}

/// s. 118.1(3); BC ITA s. 4.4(2): a part's gift credit, in millionths of a
/// cent (`Return.giftCredit`).
pub fn gift_credit(r: &Rates, x: &Return, p: &Part) -> u128 {
    if x.gifts == 0 {
        return 0;
    }
    let g = total_gifts(r, x);
    let top = min(sub(g, p.gift_first), sub(taxable(r, x), top_from(p)));
    lowest(p) * min(p.gift_first, g)
        + p.schedule.top * top
        + p.gift_rate * sub(sub(g, p.gift_first), top)
}

/// A part's tax on taxable income less its credits, that for dividends given in
/// millionths of a cent.
fn after_credits(r: &Rates, x: &Return, p: &Part, dividends: u128) -> u128 {
    let personal = lowest(p) * amounts(r, x, p);
    let gross = owed_all(&p.schedule, taxable(r, x));
    sub(sub(sub(gross, personal), gift_credit(r, x, p)), dividends) / 1000000
}

/// `Return.otherwise`: the tax s. 126(1)(b)(ii) limits by, with no credit for
/// dividends.
fn otherwise(r: &Rates, x: &Return, p: &Part) -> u128 {
    after_credits(r, x, p, 0)
}

/// `Return.foreignCredit`.
fn foreign_credit(r: &Rates, x: &Return, p: &Part, paid: u128) -> u128 {
    if paid == 0 || x.foreign == 0 {
        return 0;
    }
    credit(otherwise(r, x, p), taxable(r, x), x.foreign, paid)
}

/// `Return.beforeForeign`.
fn before_foreign(r: &Rates, x: &Return, p: &Part) -> u128 {
    let dividends = dividend_credit(p, other_up(&x.income), eligible_up(&x.income));
    after_credits(r, x, p, dividends)
}

/// `Return.regular`.
fn regular(r: &Rates, x: &Return, p: &Part, paid: u128) -> u128 {
    sub(before_foreign(r, x, p), foreign_credit(r, x, p, paid))
}

/// `Return.federalCredit`.
fn federal_credit(r: &Rates, x: &Return) -> u128 {
    foreign_credit(r, x, &r.federal, x.foreign_tax)
}

/// `Return.adjustedTaxable`: s. 127.52's adjusted taxable income.
pub fn adjusted_taxable(r: &Rates, x: &Return) -> u128 {
    sub(
        sub(
            sub(
                sub(
                    sub(
                        received(&x.income) + sub(x.income.gains, x.income.losses),
                        x.rrsp_deduction,
                    ),
                    enhanced(&r.payroll, x.income.employment) / 2,
                ),
                recovery(r, x),
            ),
            x.income.exempt,
        ),
        loss_deduction(x),
    )
}

/// `Return.minimumAmount`.
fn minimum_amount(r: &Rates, x: &Return) -> u128 {
    sub(
        sub(
            MINIMUM_RATE * sub(adjusted_taxable(r, x), r.minimum_exemption),
            lowest(&r.federal) * amounts(r, x, &r.federal) / 2,
        ),
        4 * gift_credit(r, x, &r.federal) / 5,
    ) / 1000000
}

/// `Return.specialCredit`.
fn special_credit(r: &Rates, x: &Return) -> u128 {
    max(
        federal_credit(r, x),
        min(2 * x.foreign_tax / 3, rate_of(MINIMUM_RATE, x.foreign)),
    )
}

/// `Return.minimumTax`: none in the year of death (s. 127.55(c)).
pub fn minimum_tax(r: &Rates, x: &Return) -> u128 {
    if x.death_year {
        return 0;
    }
    sub(minimum_amount(r, x), special_credit(r, x))
}

/// `Return.federalRegular`.
pub fn federal_regular(r: &Rates, x: &Return) -> u128 {
    regular(r, x, &r.federal, x.foreign_tax)
}

/// `Return.carryRoom`.
pub fn carry_room(r: &Rates, x: &Return) -> u128 {
    sub(before_foreign(r, x, &r.federal), minimum_amount(r, x))
}

/// `Return.carryover`.
fn carryover(r: &Rates, x: &Return) -> u128 {
    min(x.carried, carry_room(r, x))
}

/// `Return.additionalTax`: none in the year of death (s. 127.55(c)).
pub fn additional_tax(r: &Rates, x: &Return) -> u128 {
    if x.death_year {
        return 0;
    }
    sub(
        sub(minimum_amount(r, x), before_foreign(r, x, &r.federal)),
        2 * sub(special_credit(r, x), federal_credit(r, x)) / 3,
    )
}

/// Federal tax (`Return.federal`).
pub fn federal(r: &Rates, x: &Return) -> u128 {
    sub(
        sub(
            max(federal_regular(r, x), minimum_tax(r, x)),
            reduction(r, x, &r.federal),
        ),
        carryover(r, x),
    )
}

/// `Return.provincialShare`, in thousandths.
pub fn provincial_share(r: &Rates) -> u128 {
    div(
        2000 * lowest(&r.province) + lowest(&r.federal),
        2 * lowest(&r.federal),
    )
}

/// `Return.provincialMinimum`.
pub fn provincial_minimum(r: &Rates, x: &Return) -> u128 {
    if federal_regular(r, x) < minimum_tax(r, x) {
        additional_tax(r, x) * provincial_share(r) / 1000
    } else {
        0
    }
}

/// `Return.provincialCarryover`.
fn provincial_carryover(r: &Rates, x: &Return) -> u128 {
    carryover(r, x) * provincial_share(r) / 1000
}

/// BC tax (`Return.provincial`).
pub fn provincial(r: &Rates, x: &Return) -> u128 {
    sub(
        sub(
            regular(r, x, &r.province, sub(x.foreign_tax, federal_credit(r, x)))
                + provincial_minimum(r, x),
            provincial_carryover(r, x),
        ),
        reduction(r, x, &r.province),
    )
}

/// The return's tax (`Return.tax`).
pub fn return_tax(r: &Rates, x: &Return) -> u128 {
    federal(r, x) + provincial(r, x) + recovery(r, x)
}
