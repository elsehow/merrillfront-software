//! A Canadian return (`Law/Canada/*`): one person's federal and BC tax for a
//! year, the OAS recovery tax, the minimum tax and what it deducts of what is
//! carried forward,
//! CPP, CPP2 and EI on wages, the RRSP deduction, and the foreign tax credit's
//! pieces.

use crate::schedule::{check, credit, owed_all, rate_of, tax, Band, Schedule};
use crate::{copy_list, div, max, min, sub, zeros, Kind};

/// A fraction (`Canada.Fraction`): `num` over `den`, more than none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fraction {
    pub num: u128,
    pub den: u128,
}

/// A fraction of `amount`, in millionths of a cent (`Fraction.millionths`).
pub fn millionths(f: &Fraction, amount: u128) -> u128 {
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

/// Where a part's highest rate starts (`Part.topFrom`).
pub fn top_from(p: &Part) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < p.schedule.bands.len() {
        sum += p.schedule.bands[i].width;
        i += 1;
    }
    sum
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

/// `Part.dividendCredit`.
pub fn dividend_credit(p: &Part, other_up: u128, eligible_up: u128) -> u128 {
    millionths(&p.other_credit, other_up) + millionths(&p.eligible_credit, eligible_up)
}

/// CPP, CPP2 and EI (`Canada.Payroll`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payroll {
    pub exemption: u128,
    pub contributory: u128,
    pub additional: u128,
    pub insurable: u128,
    pub base: u128,
    pub first: u128,
    pub second: u128,
    pub ei: u128,
}

/// A contribution on wages above `floor`, up to `width` more
/// (`Canada.contribution`).
pub fn contribution(floor: u128, width: u128, rate: u128) -> Schedule {
    let mut bands = Vec::new();
    bands.push(Band {
        width: floor,
        rate: 0,
    });
    bands.push(Band { width, rate });
    Schedule { bands, top: 0 }
}

/// `Payroll.baseCpp`.
pub fn base_cpp(p: &Payroll) -> Schedule {
    contribution(p.exemption, p.contributory, p.base)
}

/// `Payroll.premium`.
pub fn premium(p: &Payroll) -> Schedule {
    contribution(0, p.insurable, p.ei)
}

/// `Payroll.enhanced`.
pub fn enhanced_schedule(p: &Payroll) -> Schedule {
    let mut bands = Vec::new();
    bands.push(Band {
        width: p.exemption,
        rate: 0,
    });
    bands.push(Band {
        width: p.contributory,
        rate: p.first,
    });
    bands.push(Band {
        width: p.additional,
        rate: p.second,
    });
    Schedule { bands, top: 0 }
}

/// `Payroll.credited`.
pub fn credited(p: &Payroll, wages: u128, top_up: u128) -> u128 {
    if wages == 0 {
        return 0;
    }
    let cpp = min(sub(wages, p.exemption), p.contributory);
    rate_of(p.base, cpp) + rate_of(p.ei, min(sub(wages, top_up), p.insurable))
}

/// What the person pays on wages: CPP, CPP2 and EI.
pub fn contributions(p: &Payroll, wages: u128, top_up: u128) -> u128 {
    if wages == 0 {
        return 0;
    }
    tax(&base_cpp(p), wages)
        + tax(&enhanced_schedule(p), wages)
        + tax(&premium(p), sub(wages, top_up))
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
    pub social_security: u128,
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
        + i.social_security
        + i.rrsp
        + i.rrif
        + i.interest
        + i.eligible
        + i.other
        + i.parental_ei
}

/// `Income.otherUp`: s. 82(1)(b)(i)'s gross-up.
pub fn other_up(i: &Income) -> u128 {
    rate_of(150000, i.other)
}

/// `Income.eligibleUp`: s. 82(1)(b)(ii)'s gross-up.
pub fn eligible_up(i: &Income) -> u128 {
    rate_of(380000, i.eligible)
}

/// s. 38(a): half a gain (`Canada.taxableCapitalGain`).
pub fn taxable_capital_gain(gain: u128) -> u128 {
    gain / 2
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

/// 15% (`Canada.fifteen`).
pub const FIFTEEN: u128 = 150000;

/// The minimum tax's rate (`Canada.minimumRate`).
pub const MINIMUM_RATE: u128 = 205000;

/// `Return.enhanced`.
pub fn enhanced(r: &Rates, x: &Return) -> u128 {
    if x.income.employment == 0 {
        return 0;
    }
    // Evaluate the three fixed bands without allocating a schedule.
    // The two products share a single rounding at the end.
    let p = &r.payroll;
    let above = sub(x.income.employment, p.exemption);
    let first = min(above, p.contributory);
    let second = min(sub(above, p.contributory), p.additional);
    (p.first * first + p.second * second) / 1000000
}

/// `Return.adjusted`.
pub fn adjusted(r: &Rates, x: &Return) -> u128 {
    sub(
        sub(
            received(&x.income) + other_up(&x.income) + eligible_up(&x.income) + capital(&x.income),
            x.rrsp_deduction,
        ),
        enhanced(r, x),
    )
}

fn recovery_from_adjusted(r: &Rates, x: &Return, adjusted: u128) -> u128 {
    min(
        x.income.oas,
        rate_of(FIFTEEN, sub(adjusted, r.oas_threshold)),
    )
}

/// The OAS recovery tax (`Return.recovery`).
pub fn recovery(r: &Rates, x: &Return) -> u128 {
    if x.income.oas == 0 {
        return 0;
    }
    recovery_from_adjusted(r, x, adjusted(r, x))
}

/// Net income (`Return.net`).
pub fn net(r: &Rates, x: &Return) -> u128 {
    let a = adjusted(r, x);
    if x.income.oas == 0 {
        return a;
    }
    sub(a, recovery_from_adjusted(r, x, a))
}

/// `Return.exempt`: the treaty's 15% of US social security.
pub fn exempt(x: &Return) -> u128 {
    rate_of(FIFTEEN, x.income.social_security)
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

/// The net capital losses carried out (`Return.lossesOut`).
pub fn losses_out(x: &Return) -> u128 {
    sub(x.net_capital_losses, loss_deduction(x)) + net_capital_loss(x)
}

/// Taxable income (`Return.taxable`).
pub fn taxable(r: &Rates, x: &Return) -> u128 {
    sub(sub(net(r, x), exempt(x)), loss_deduction(x))
}

/// `Return.pensionIncome`.
pub fn pension_income(x: &Return) -> u128 {
    if x.aged {
        x.income.pension + x.income.rrif
    } else {
        x.income.pension
    }
}

/// The amounts a part credits at its lowest rate (`Return.amounts`).
pub fn amounts(r: &Rates, x: &Return, p: &Part) -> u128 {
    let n = net(r, x);
    basic_amount(p, n)
        + (if x.aged { amount_at(&p.age, n) } else { 0 })
        + min(p.pension, pension_income(x))
        + min(p.employment, x.income.employment)
        + credited(&r.payroll, x.income.employment, x.income.top_up)
}

/// `Return.reduction`.
pub fn reduction(r: &Rates, x: &Return, p: &Part) -> u128 {
    amount_at(&p.reduction, net(r, x))
}

/// `Return.otherwise`: the tax s. 126(1)(b)(ii) limits by.
pub fn otherwise(r: &Rates, x: &Return, p: &Part) -> u128 {
    sub(
        sub(
            owed_all(&p.schedule, taxable(r, x)),
            lowest(p) * amounts(r, x, p),
        ),
        gift_credit(r, x, p),
    ) / 1000000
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

/// `Return.foreignCredit`.
pub fn foreign_credit(r: &Rates, x: &Return, p: &Part, paid: u128) -> u128 {
    if paid == 0 {
        return 0;
    }
    if x.foreign == 0 {
        return 0;
    }
    credit(otherwise(r, x, p), taxable(r, x), x.foreign, paid)
}

/// `Return.beforeForeign`.
pub fn before_foreign(r: &Rates, x: &Return, p: &Part) -> u128 {
    regular_tax(
        p,
        taxable(r, x),
        amounts(r, x, p),
        gift_credit(r, x, p),
        dividend_credit(p, other_up(&x.income), eligible_up(&x.income)),
    )
}

/// Tax on the given taxable income after the named non-refundable credits.
pub fn regular_tax(p: &Part, taxable: u128, amounts: u128, gifts: u128, dividends: u128) -> u128 {
    let gross = owed_all(&p.schedule, taxable);
    sub(sub(sub(gross, lowest(p) * amounts), gifts), dividends) / 1000000
}

/// `Return.regular`.
pub fn regular(r: &Rates, x: &Return, p: &Part, paid: u128) -> u128 {
    sub(before_foreign(r, x, p), foreign_credit(r, x, p, paid))
}

/// `Return.federalCredit`.
pub fn federal_credit(r: &Rates, x: &Return) -> u128 {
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
                    enhanced(r, x) / 2,
                ),
                recovery(r, x),
            ),
            exempt(x),
        ),
        loss_deduction(x),
    )
}

/// `Return.minimumAmount`.
pub fn minimum_amount(r: &Rates, x: &Return) -> u128 {
    sub(
        sub(
            MINIMUM_RATE * sub(adjusted_taxable(r, x), r.minimum_exemption),
            lowest(&r.federal) * amounts(r, x, &r.federal) / 2,
        ),
        4 * gift_credit(r, x, &r.federal) / 5,
    ) / 1000000
}

/// `Return.specialCredit`.
pub fn special_credit(r: &Rates, x: &Return) -> u128 {
    max(
        federal_credit(r, x),
        min(2 * x.foreign_tax / 3, rate_of(MINIMUM_RATE, x.foreign)),
    )
}

/// `Return.minimumTax`.
pub fn minimum_tax(r: &Rates, x: &Return) -> u128 {
    // ITA 127.55(c). No new minimum tax in the year of death.
    // Leave the 127.51 amount intact for the 120.2 carry-in limit.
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
pub fn carryover(r: &Rates, x: &Return) -> u128 {
    min(x.carried, carry_room(r, x))
}

/// `Return.additionalTax`.
pub fn additional_tax(r: &Rates, x: &Return) -> u128 {
    // ITA 127.55(c). No new minimum tax in the year of death.
    // Leave the 127.51 amount intact for the 120.2 carry-in limit.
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
pub fn provincial_carryover(r: &Rates, x: &Return) -> u128 {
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

// The foreign tax credit's pieces

/// Whether a kind is income from property (`Canada.fromProperty`).
pub fn from_property(k: Kind) -> bool {
    match k {
        Kind::Interest => true,
        Kind::Dividends => true,
        _ => false,
    }
}

/// s. 20(11)'s deduction (`Canada.overFifteen`).
pub fn over_fifteen(k: Kind, income: u128, paid: u128) -> u128 {
    if from_property(k) {
        sub(paid, rate_of(FIFTEEN, income))
    } else {
        0
    }
}

/// `Canada.nonBusinessIncomeTax`.
pub fn non_business_income_tax(k: Kind, income: u128, paid: u128) -> u128 {
    sub(paid, over_fifteen(k, income, paid))
}

// Registered plans

/// The room a year's earned income adds (`Canada.newRoom`).
pub fn new_room(dollar_limit: u128, earned: u128, adjustment: u128) -> u128 {
    sub(min(rate_of(180000, earned), dollar_limit), adjustment)
}

/// The RRSP deduction (`Canada.deduction`).
pub fn deduction(claim: u128, premiums: u128, limit: u128) -> u128 {
    min(claim, min(premiums, limit))
}

// From year to year (`Law/Canada/Year.lean`)

/// What one person carries from year to year in Canada, each list from the
/// earliest year (`Canada.Carry`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carry {
    pub minimum: Vec<u128>,
    pub rrsp_room: u128,
    pub losses: u128,
    pub gifts: Vec<u128>,
    pub owing: u128,
}

/// Nothing carried (`Canada.Carry.none`).
pub fn carry_none() -> Carry {
    Carry {
        minimum: zeros(7),
        rrsp_room: 0,
        losses: 0,
        gifts: zeros(5),
        owing: 0,
    }
}

/// A copy of what is carried.
pub fn copy_carry(c: &Carry) -> Carry {
    Carry {
        minimum: copy_list(&c.minimum),
        gifts: copy_list(&c.gifts),
        ..*c
    }
}
