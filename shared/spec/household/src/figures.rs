//! **Each year's figures** (`indexed`, in `Program/Figures.lean`): what is enacted
//! (`taxes::enacted`), and what its amounts have grown to since.
use crate::law::price;
use crate::*;
use taxes::canada::at_rate::{at_rate, canada_at, part_at, payroll_at, schedule_at};
use taxes::canada::income_tax::{Part, Rates};
use taxes::canada::payroll::Payroll;
use taxes::currency::nearest;
use taxes::enacted;
use taxes::schedule::Schedule;
use taxes::us::rates::{Exemption, Figures, PerFiling};

/// What living costs in each country, as an asset nobody owns.
pub const US_PRICES: Asset = 2;
pub const CANADIAN_PRICES: Asset = 3;

/// The last year for which BC's amounts are frozen (BC ITA s. 4.52(4.25)).
const FROZEN: u32 = 2030;

/// Growth is in millionths.
const ONE: u128 = 1_000_000;

pub fn figures(h: &Household, f: &Facts, year: u32) -> (Figures, Rates) {
    let us = growth(h, f, Country::Us, enacted::LAST, year);
    let canada = growth(h, f, Country::Canada, enacted::LAST, year);
    let bc = growth(h, f, Country::Canada, FROZEN, year);
    let rates = canadian(&enacted::canada(year), canada, bc);
    (
        american(&enacted::us(year), us, year),
        canada_at(&rates, price(h, f, year, LOONIE), SCALE),
    )
}

/// How many times as much something costs in a year as in the one its amounts
/// were last set for. Until then, as much.
fn growth(h: &Household, f: &Facts, c: Country, set: u32, year: u32) -> u128 {
    if year <= set {
        return ONE;
    }
    let (now, then) = match c {
        Country::Us => (price(h, f, year, US_PRICES), price(h, f, set, US_PRICES)),
        Country::Canada => (
            price(h, f, year, CANADIAN_PRICES) * price(h, f, set, LOONIE),
            price(h, f, set, CANADIAN_PRICES) * price(h, f, year, LOONIE),
        ),
    };
    nearest(now * ONE, then)
}

fn schedules(x: &PerFiling<Schedule>, grown: u128) -> PerFiling<Schedule> {
    PerFiling {
        joint: schedule_at(&x.joint, grown, ONE),
        separate: schedule_at(&x.separate, grown, ONE),
        other: schedule_at(&x.other, grown, ONE),
    }
}

fn amounts(x: &PerFiling<u128>, grown: u128) -> PerFiling<u128> {
    PerFiling {
        joint: at_rate(x.joint, grown, ONE),
        separate: at_rate(x.separate, grown, ONE),
        other: at_rate(x.other, grown, ONE),
    }
}

fn exemption(x: &Exemption, grown: u128) -> Exemption {
    Exemption {
        amount: at_rate(x.amount, grown, ONE),
        phase_out_from: at_rate(x.phase_out_from, grown, ONE),
    }
}

/// All of the US's amounts grow but the deduction for seniors, which is for
/// years beginning before 2029 (§ 151(d)(5)(C)(i)).
fn american(y: &Figures, grown: u128, year: u32) -> Figures {
    Figures {
        ordinary: schedules(&y.ordinary, grown),
        capital_gains: schedules(&y.capital_gains, grown),
        basic_deduction: amounts(&y.basic_deduction, grown),
        aged_deduction: amounts(&y.aged_deduction, grown),
        senior: if year < 2029 { y.senior } else { 0 },
        exemption: PerFiling {
            joint: exemption(&y.exemption.joint, grown),
            separate: exemption(&y.exemption.separate, grown),
            other: exemption(&y.exemption.other, grown),
        },
        phase_out: y.phase_out,
        minimum: schedules(&y.minimum, grown),
    }
}

/// All of Canada's grow but the pension amounts (s. 118(3); BC ITA s. 4.32), the
/// first gifts (s. 118.1(3); BC ITA s. 4.4(2)), the CPP's basic exemption (CPP
/// s. 20) and the instalment threshold (s. 156.1(1)).
fn canadian(r: &Rates, grown: u128, bc: u128) -> Rates {
    let exemption = r.payroll.exemption;
    let ceiling = at_rate(exemption + r.payroll.contributory, grown, ONE);
    Rates {
        rrsp_limit: at_rate(r.rrsp_limit, grown, ONE),
        federal: part(&r.federal, grown),
        province: part(&r.province, bc),
        payroll: Payroll {
            exemption,
            contributory: taxes::sub(ceiling, exemption),
            ..payroll_at(&r.payroll, grown, ONE)
        },
        oas_threshold: at_rate(r.oas_threshold, grown, ONE),
        minimum_exemption: at_rate(r.minimum_exemption, grown, ONE),
        instalment_threshold: r.instalment_threshold,
    }
}

fn part(p: &Part, grown: u128) -> Part {
    Part {
        pension: p.pension,
        gift_first: p.gift_first,
        ..part_at(p, grown, ONE)
    }
}
