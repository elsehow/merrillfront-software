//! The two countries' figures for 2026, as the specification has them, for
//! the tests of this directory.
#![allow(dead_code)]

use taxes::canada::{self, Fraction, Part, Payroll, Tapered};
use taxes::schedule::{Band, Schedule};
use taxes::us::{Exemption, Figures, Limits, PerFiling};

pub fn pct(percent: u128) -> u128 {
    percent * 10000
}

pub fn bands(widths: &[(u128, u128)]) -> Vec<Band> {
    widths
        .iter()
        .map(|&(width, rate)| Band { width, rate })
        .collect()
}

/// §1(h)'s schedule: 0% up to `zero_top`, 15% for the next `fifteen_width`,
/// 20% above (`US.capitalGainRates`).
pub fn capital_gain_rates(zero_top: u128, fifteen_width: u128) -> Schedule {
    Schedule {
        bands: bands(&[(zero_top, 0), (fifteen_width, 150000)]),
        top: 200000,
    }
}

pub fn lower2026() -> Vec<(u128, u128)> {
    vec![
        (1240000, pct(10)),
        (5040000 - 1240000, pct(12)),
        (10570000 - 5040000, pct(22)),
        (20177500 - 10570000, pct(24)),
        (25622500 - 20177500, pct(32)),
    ]
}

/// `US.rates2026`'s figures.
pub fn us2026() -> Figures {
    let joint = Schedule {
        bands: bands(&[
            (2480000, pct(10)),
            (10080000 - 2480000, pct(12)),
            (21140000 - 10080000, pct(22)),
            (40355000 - 21140000, pct(24)),
            (51245000 - 40355000, pct(32)),
            (76870000 - 51245000, pct(35)),
        ]),
        top: pct(37),
    };
    let mut single = lower2026();
    single.push((64060000 - 25622500, pct(35)));
    let mut separate = lower2026();
    separate.push((38435000 - 25622500, pct(35)));
    let minimum = |breakpoint| Schedule {
        bands: bands(&[(breakpoint, pct(26))]),
        top: pct(28),
    };
    Figures {
        ordinary: PerFiling {
            joint,
            separate: Schedule {
                bands: bands(&separate),
                top: pct(37),
            },
            other: Schedule {
                bands: bands(&single),
                top: pct(37),
            },
        },
        capital_gains: PerFiling {
            joint: capital_gain_rates(9890000, 61370000 - 9890000),
            separate: capital_gain_rates(4945000, 30685000 - 4945000),
            other: capital_gain_rates(4945000, 54550000 - 4945000),
        },
        basic_deduction: PerFiling {
            joint: 3220000,
            separate: 1610000,
            other: 1610000,
        },
        aged_deduction: PerFiling {
            joint: 165000,
            separate: 165000,
            other: 205000,
        },
        senior: 600000,
        exemption: PerFiling {
            joint: Exemption {
                amount: 14020000,
                phase_out_from: 100000000,
            },
            separate: Exemption {
                amount: 7010000,
                phase_out_from: 50000000,
            },
            other: Exemption {
                amount: 9010000,
                phase_out_from: 50000000,
            },
        },
        phase_out: pct(50),
        minimum: PerFiling {
            joint: minimum(24450000),
            separate: minimum(12225000),
            other: minimum(24450000),
        },
        limits: Limits {
            deferral: 2450000,
            catch_up: 800000,
            catch_up_at60: 1125000,
            roth_catch_up: 15000000,
            ira: 750000,
            ira_catch_up: 110000,
        },
    }
}

/// A Canadian rate in basis points (`Canada.pct`).
pub fn bp(n: u128) -> u128 {
    n * 100
}

/// `Canada.rates2026`.
pub fn canada2026() -> canada::Rates {
    let federal = Part {
        schedule: Schedule {
            bands: bands(&[
                (5852300, bp(1400)),
                (11704500 - 5852300, bp(2050)),
                (18144000 - 11704500, bp(2600)),
                (25848200 - 18144000, bp(2900)),
            ]),
            top: bp(3300),
        },
        basic: 1645200,
        basic_cut: 162300,
        basic_from: 18144000,
        basic_width: 25848200 - 18144000,
        age: Tapered {
            amount: 920800,
            start: 4643200,
            rate: 150000,
        },
        pension: 200000,
        employment: 150100,
        reduction: Tapered {
            amount: 0,
            start: 0,
            rate: 0,
        },
        other_credit: Fraction { num: 9, den: 13 },
        eligible_credit: Fraction { num: 6, den: 11 },
        gift_rate: bp(2900),
        gift_first: 20000,
    };
    let province = Part {
        schedule: Schedule {
            bands: bands(&[
                (5036300, bp(560)),
                (10072800 - 5036300, bp(770)),
                (11564800 - 10072800, bp(1050)),
                (14043000 - 11564800, bp(1229)),
                (19040500 - 14043000, bp(1470)),
                (26554500 - 19040500, bp(1680)),
            ]),
            top: bp(2050),
        },
        basic: 1321600,
        basic_cut: 0,
        basic_from: 0,
        basic_width: 0,
        age: Tapered {
            amount: 592700,
            start: 4411900,
            rate: 150000,
        },
        pension: 100000,
        employment: 0,
        reduction: Tapered {
            amount: 69000,
            start: 2557000,
            rate: bp(356),
        },
        gift_rate: bp(1680),
        gift_first: 20000,
        other_credit: Fraction { num: 15, den: 100 },
        eligible_credit: Fraction {
            num: 828,
            den: 1900,
        },
    };
    canada::Rates {
        rrsp_limit: 3381000,
        federal,
        province,
        payroll: Payroll {
            exemption: 350000,
            contributory: 7460000 - 350000,
            additional: 8500000 - 7460000,
            insurable: 6890000,
            base: 49500,
            first: 10000,
            second: 40000,
            ei: 16300,
        },
        oas_threshold: 9532300,
        minimum_exemption: 18144000,
        instalment_threshold: 300000,
    }
}

// `Law/Schedule.lean`
