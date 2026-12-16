//! The specification's worked year and official examples, on the Rust: each
//! test is an `example` of `../Merrillfront/Law` or
//! `../Merrillfront/Simulator/Tax/Examples.lean`, with the same figures.

use taxes::canada::{self, Fraction, Part, Payroll, Return, Tapered};
use taxes::returns::{self, carry_none, Input, Person};
use taxes::schedule::{owed_all, share, tax, Band, Schedule};
use taxes::treaty;
use taxes::us::{self, Exemption, Figures, Filing, Limits, PerFiling, Plan, Received, Recovery};
use taxes::{
    Date, Facts, Flow, Income, Item, Legal, Payment, PerSource, Realized, Shelters, Source, Status,
    Wrapper,
};

fn pct(percent: u128) -> u128 {
    percent * 10000
}

fn bands(widths: &[(u128, u128)]) -> Vec<Band> {
    widths
        .iter()
        .map(|&(width, rate)| Band { width, rate })
        .collect()
}

/// §1(h)'s schedule: 0% up to `zero_top`, 15% for the next `fifteen_width`,
/// 20% above (`US.capitalGainRates`).
fn capital_gain_rates(zero_top: u128, fifteen_width: u128) -> Schedule {
    Schedule {
        bands: bands(&[(zero_top, 0), (fifteen_width, 150000)]),
        top: 200000,
    }
}

fn lower2026() -> Vec<(u128, u128)> {
    vec![
        (1240000, pct(10)),
        (5040000 - 1240000, pct(12)),
        (10570000 - 5040000, pct(22)),
        (20177500 - 10570000, pct(24)),
        (25622500 - 20177500, pct(32)),
    ]
}

/// `US.rates2026`'s figures.
fn us2026() -> Figures {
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
fn bp(n: u128) -> u128 {
    n * 100
}

/// `Canada.rates2026`.
fn canada2026() -> canada::Rates {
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

#[test]
fn invented_schedule() {
    let invented = Schedule {
        bands: bands(&[(2000000, 100000), (6000000, 250000)]),
        top: 400000,
    };
    assert_eq!(tax(&invented, 5000000), 950000);
    assert_eq!(tax(&invented, 10000000), 2500000);
    assert_eq!(tax(&invented, 10000100), 2500000 + 40);
    assert_eq!(tax(&invented, 15), 1);
    assert_eq!(
        tax(
            &Schedule {
                bands: vec![],
                top: 122900
            },
            1001
        ),
        123
    );
}

// `Law/US/Rates.lean`, from Rev. Proc. 2025-32

#[test]
fn rev_proc_2025_32_tables() {
    let y = us2026();
    let s = &y.ordinary.joint;
    assert_eq!(
        [2480000, 10080000, 21140000, 40355000, 51245000, 76870000, 76970000].map(|i| tax(s, i)),
        [
            248000,
            1160000,
            3593200,
            8204800,
            11689600,
            20658350,
            20658350 + 37000
        ]
    );
    let s = &y.ordinary.other;
    assert_eq!(
        [1240000, 5040000, 10570000, 20177500, 25622500, 64060000].map(|i| tax(s, i)),
        [124000, 580000, 1796600, 4102400, 5844800, 19297925]
    );
    let s = &y.ordinary.separate;
    assert_eq!(
        [25622500, 38435000, 38535000].map(|i| tax(s, i)),
        [5844800, 10329175, 10329175 + 37000]
    );
    let joint = &y.capital_gains.joint;
    assert_eq!(
        owed_all(joint, 9000000 + 2000000) - owed_all(joint, 9000000),
        150000 * 1110000
    );
}

// `Law/US/Return.lean`

fn earning(income: Income) -> Received {
    Received {
        income,
        qualified: taxes::nothing(),
        deferred_elective: taxes::nothing(),
        deferred_governmental: taxes::nothing(),
        sponsor_wages: 0,
        distributions: vec![],
        benefits: 0,
        exempt_interest: 0,
        contribution: 0,
        age: 0,
        loss: 0,
        carried: us::Losses { short: 0, long: 0 },
        cash: 0,
        currency_loss: 0,
        currency_gain: 0,
        currency_abroad: false,
        short_gain: 0,
        short_loss: 0,
        gain_at: taxes::Source::Us,
    }
}

fn no_income() -> Income {
    Income {
        wages: taxes::nothing(),
        interest: taxes::nothing(),
        dividends: taxes::nothing(),
        gains: taxes::nothing(),
        pensions: taxes::nothing(),
        benefits: taxes::nothing(),
    }
}

fn us_only(amount: u128) -> PerSource<u128> {
    PerSource {
        us: amount,
        canada: 0,
        resourced: 0,
    }
}

fn canada_only(amount: u128) -> PerSource<u128> {
    PerSource {
        us: 0,
        canada: amount,
        resourced: 0,
    }
}

/// `US.paid`: a distribution of general category income arising in the US.
fn paid(plan: Plan, amount: u128, investment: u128, aged: bool) -> us::Distribution {
    us::Distribution {
        plan,
        amount,
        investment,
        exception: if aged {
            Some(us::Exception::Aged)
        } else {
            None
        },
        category: us::Category::General,
        source: Source::Us,
    }
}

fn totals(y: &Figures, members: &[Received]) -> us::Totals {
    let each: Vec<us::Totals> = members
        .iter()
        .map(|m| us::member_totals(&y.limits, m))
        .collect();
    let all: Vec<usize> = (0..members.len()).collect();
    returns::totals_of(&each, &all, 0)
}

fn nothing_paid() -> us::Baskets {
    us::PerCategory {
        passive: taxes::nothing(),
        general: taxes::nothing(),
    }
}

fn owed(y: &Figures, f: Filing, members: &[Received], paid: &us::Baskets) -> us::Owed {
    us::owed(y, f, &totals(y, members), paid, 0)
}

#[test]
fn standard_deduction_2026() {
    let y = us2026();
    let aged = |age| Received {
        age,
        ..earning(no_income())
    };
    assert_eq!(us::standard(&y, Filing::Joint, &totals(&y, &[])), 3220000);
    assert_eq!(
        us::standard(&y, Filing::Other, &totals(&y, &[aged(65)])),
        1610000 + 205000
    );
    assert_eq!(
        us::standard(&y, Filing::Joint, &totals(&y, &[aged(65), aged(70)])),
        3220000 + 2 * 165000
    );
}

#[test]
fn pub_915_examples() {
    let y = us2026();
    // Example 2: no benefits taxable, no tax.
    let casey = Received {
        income: Income {
            interest: us_only(25000),
            ..no_income()
        },
        distributions: vec![paid(Plan::Employer(Recovery::Ratably(0)), 1550000, 0, true)],
        benefits: 560000,
        ..earning(no_income())
    };
    let pat = Received {
        income: Income {
            wages: us_only(1400000),
            ..no_income()
        },
        contribution: 100000,
        ..earning(no_income())
    };
    let t = totals(&y, &[casey.clone(), pat.clone()]);
    assert_eq!(us::benefits_included(Filing::Joint, &t), 0);
    assert_eq!(us::agi(Filing::Joint, &t), 2875000);
    assert_eq!(
        us::owed_total(&owed(&y, Filing::Joint, &[casey, pat], &nothing_paid())),
        0
    );
    // Example 1, as a single return.
    let you = Received {
        income: Income {
            wages: us_only(940000),
            interest: us_only(99000),
            ..no_income()
        },
        distributions: vec![paid(Plan::Employer(Recovery::Ratably(0)), 1860000, 0, true)],
        benefits: 598000,
        ..earning(no_income())
    };
    let t = totals(&y, std::slice::from_ref(&you));
    assert_eq!(us::benefits_included(Filing::Other, &t), 299000);
    assert_eq!(us::agi(Filing::Other, &t), 3198000);
    assert_eq!(us::taxable_income(&y, Filing::Other, &t), 1588000);
    assert_eq!(
        us::owed_total(&owed(&y, Filing::Other, &[you], &nothing_paid())),
        165760
    );
}

#[test]
fn niit_reg_1411_1_e() {
    let y = us2026();
    let both = earning(Income {
        wages: canada_only(22000000),
        interest: canada_only(8000000),
        ..no_income()
    });
    let paid = us::PerCategory {
        passive: canada_only(10000000),
        general: canada_only(10000000),
    };
    let o = owed(&y, Filing::Joint, &[both], &paid);
    assert_eq!(
        (
            o.regular,
            o.regular - o.credit,
            o.minimum,
            o.niit,
            us::owed_total(&o)
        ),
        (4946800, 1, 0, 190000, 190001)
    );
}

#[test]
fn minimum_tax_binds() {
    let y = us2026();
    let big = earning(Income {
        wages: us_only(15000000),
        gains: us_only(200000000),
        ..no_income()
    });
    let small = earning(Income {
        wages: us_only(15000000),
        gains: us_only(20000000),
        ..no_income()
    });
    let o = owed(&y, Filing::Joint, &[big], &nothing_paid());
    assert_eq!((o.regular, o.minimum), (1534000 + 37520500, 2366000));
    assert_eq!(
        owed(&y, Filing::Joint, &[small], &nothing_paid()).minimum,
        0
    );
}

#[test]
fn early_distribution() {
    let y = us2026();
    let you = Received {
        income: Income {
            wages: us_only(6000000),
            ..no_income()
        },
        distributions: vec![paid(Plan::Ira(0), 2000000, 0, false)],
        ..earning(no_income())
    };
    assert_eq!(
        owed(&y, Filing::Other, &[you], &nothing_paid()).additional,
        200000
    );
}

#[test]
fn senior_deduction() {
    let y = us2026();
    let old = |age, wages| Received {
        age,
        ..earning(Income {
            wages: us_only(wages),
            ..no_income()
        })
    };
    let couple = totals(&y, &[old(65, 10000000), old(70, 7000000)]);
    assert_eq!(us::senior(&y, Filing::Joint, &couple), 960000);
    assert_eq!(us::taxable_income(&y, Filing::Joint, &couple), 12490000);
    assert_eq!(
        us::senior(
            &y,
            Filing::Joint,
            &totals(&y, &[old(65, 15000000), old(70, 10000000)])
        ),
        0
    );
    assert_eq!(
        us::senior(&y, Filing::Other, &totals(&y, &[old(66, 5000000)])),
        600000
    );
    assert_eq!(
        us::senior(&y, Filing::Separate, &totals(&y, &[old(66, 5000000)])),
        0
    );
}

#[test]
fn deferrals_past_the_limit() {
    let y = us2026();
    let m = Received {
        income: Income {
            wages: PerSource {
                us: 15000000,
                canada: 5000000,
                resourced: 0,
            },
            ..no_income()
        },
        age: 61,
        contribution: 900000,
        deferred_elective: PerSource {
            us: 3000000,
            canada: 1000000,
            resourced: 0,
        },
        ..earning(no_income())
    };
    let l = &y.limits;
    assert_eq!(
        us::excluded_at(l, &m, us::Deferring::Elective, Source::Us),
        2681250
    );
    assert_eq!(
        us::excluded_at(l, &m, us::Deferring::Elective, Source::Canada),
        893750
    );
    let t = totals(&y, &[m]);
    assert_eq!(t.wages, 16425000);
    assert_eq!(us::deducted(&t), 860000);
}

// `Law/US/CapitalLoss.lean` and `Law/US/Return.lean`: capital losses

#[test]
fn capital_losses() {
    let c = us::Capital {
        short_gain: 0,
        long_gain: 0,
        short: 0,
        long: 1000000,
    };
    assert_eq!(us::capital_allowed(Filing::Joint, &c), 300000);
    assert_eq!(us::capital_allowed(Filing::Separate, &c), 150000);
    assert_eq!(
        us::carried_out(&c, 300000),
        us::Losses {
            short: 0,
            long: 700000
        }
    );
    assert_eq!(
        us::carried_out(&c, 0),
        us::Losses {
            short: 0,
            long: 1000000
        }
    );
    let c = us::Capital {
        short_gain: 0,
        long_gain: 100000,
        short: 200000,
        long: 500000,
    };
    assert_eq!(us::capital_excess(&c), 600000);
    assert_eq!(us::capital_allowed(Filing::Other, &c), 300000);
    assert_eq!(
        us::carried_out(&c, 300000),
        us::Losses {
            short: 0,
            long: 300000
        }
    );
    assert_eq!(us::long_taxable(&c), 0);
    let c = us::Capital {
        short_gain: 0,
        long_gain: 1000000,
        short: 400000,
        long: 0,
    };
    assert_eq!(us::long_taxable(&c), 600000);
    assert_eq!(us::capital_allowed(Filing::Joint, &c), 0);
    assert_eq!(us::carried_out(&c, 0), us::Losses { short: 0, long: 0 });
}

#[test]
fn capital_losses_on_a_joint_return() {
    let y = us2026();
    let a = earning(Income {
        wages: us_only(10000000),
        gains: us_only(2000000),
        ..no_income()
    });
    let b = Received {
        loss: 3000000,
        carried: us::Losses {
            short: 0,
            long: 500000,
        },
        ..earning(no_income())
    };
    let t = totals(&y, &[a.clone(), b.clone()]);
    assert_eq!(us::agi(Filing::Joint, &t), 9700000);
    assert_eq!(us::deemed(&y, Filing::Joint, &t), 300000);
    let out = us::losses_out(&y, Filing::Joint, &t);
    assert_eq!(
        out,
        us::Losses {
            short: 0,
            long: 1200000
        }
    );
    let ta = us::member_totals(&y.limits, &a);
    let tb = us::member_totals(&y.limits, &b);
    assert_eq!(
        us::split(&out, &ta.capital, &tb.capital),
        (
            us::Losses { short: 0, long: 0 },
            us::Losses {
                short: 0,
                long: 1200000
            }
        )
    );
    assert_eq!(
        owed(&y, Filing::Joint, &[a, b], &nothing_paid()).regular,
        728000
    );
}

// `Law/Canada/Carryover.lean`: net capital losses

#[test]
fn net_capital_losses() {
    let r = canada2026();
    let loss = canada_return(
        canada::Income {
            gains: 1000000,
            losses: 3000000,
            ..no_canadian_income()
        },
        false,
    );
    assert_eq!(canada::net_capital_loss(&loss), 1000000);
    assert_eq!(canada::losses_out(&loss), 1000000);
    let later = Return {
        net_capital_losses: 1000000,
        ..canada_return(
            canada::Income {
                interest: 5000000,
                gains: 800000,
                ..no_canadian_income()
            },
            false,
        )
    };
    assert_eq!(canada::loss_deduction(&later), 400000);
    assert_eq!(canada::losses_out(&later), 600000);
    assert_eq!(canada::taxable(&r, &later), 5000000);
}

// `Law/US/Return.lean` and `Law/Canada/Carryover.lean`: gifts

#[test]
fn gifts_section_170p() {
    let y = us2026();
    let w = |cash| Received {
        cash,
        ..earning(Income {
            wages: us_only(10000000),
            ..no_income()
        })
    };
    assert_eq!(
        us::charitable(Filing::Joint, &totals(&y, &[w(300000)])),
        200000
    );
    assert_eq!(
        us::taxable_income(&y, Filing::Joint, &totals(&y, &[w(300000)])),
        6580000
    );
    assert_eq!(
        us::charitable(Filing::Other, &totals(&y, &[w(80000)])),
        80000
    );
    let small = Received {
        cash: 90000,
        ..earning(Income {
            interest: us_only(100000),
            ..no_income()
        })
    };
    assert_eq!(us::charitable(Filing::Other, &totals(&y, &[small])), 60000);
}

#[test]
fn gifts_section_118_1() {
    let r = canada2026();
    let x = Return {
        gifts: 100000,
        ..canada_return(
            canada::Income {
                pension: 10000000,
                ..no_canadian_income()
            },
            false,
        )
    };
    assert_eq!(canada::total_gifts(&r, &x), 100000);
    assert_eq!(canada::gift_credit(&r, &x, &r.federal), 26000000000);
    assert_eq!(canada::gift_credit(&r, &x, &r.province), 14560000000);
    let big = Return {
        gifts: 9000000,
        ..x
    };
    assert_eq!(canada::total_gifts(&r, &big), 7500000);
    let (left, moved) = taxes::schedule::forward_year(&vec![0; 5], 7500000, 9000000);
    assert_eq!(left.iter().sum::<u128>(), 1500000);
    assert_eq!(moved.used, 7500000);
}

// `Law/Canada/Rates.lean`

fn canada_return(income: canada::Income, aged: bool) -> Return {
    Return {
        income,
        aged,
        rrsp_deduction: 0,
        foreign: 0,
        foreign_tax: 0,
        carried: 0,
        net_capital_losses: 0,
        gifts: 0,
        donated: 0,
        death_year: false,
    }
}

fn no_canadian_income() -> canada::Income {
    canada::Income {
        parental_ei: 0,
        top_up: 0,
        employment: 0,
        pension: 0,
        arrangement: 0,
        cpp: 0,
        oas: 0,
        social_security: 0,
        rrsp: 0,
        rrif: 0,
        interest: 0,
        eligible: 0,
        other: 0,
        gains: 0,
        losses: 0,
    }
}

#[test]
fn canada_2026_amounts() {
    let r = canada2026();
    let f = &r.federal;
    assert_eq!(
        [18144000, 25848200, 30000000, 21996100].map(|i| canada::basic_amount(f, i)),
        [1645200, 1482900, 1482900, 1564050]
    );
    assert_eq!(
        (
            canada::lowest(f),
            canada::lowest(&r.province),
            canada::provincial_share(&r)
        ),
        (140000, 56000, 400)
    );
    assert_eq!(
        owed_all(&r.province.schedule, 10072800),
        282032800000 + 387810500000
    );
    let reduction = &r.province.reduction;
    assert_eq!(
        [2557000, 4495200, 4495300].map(|i| canada::amount_at(reduction, i)),
        [69000, 1, 0]
    );
}

#[test]
fn canada_minimum_tax_binds() {
    let r = canada2026();
    let gain = canada_return(
        canada::Income {
            gains: 60000000,
            ..no_canadian_income()
        },
        false,
    );
    assert_eq!(canada::federal_regular(&r, &gain), 7089999);
    assert_eq!(canada::minimum_tax(&r, &gain), 8476677);
    assert_eq!(canada::federal(&r, &gain), 8476677);
    assert_eq!(canada::provincial_minimum(&r, &gain), 554671);
    // A prior loss can absorb the full regular inclusion and still leave
    // minimum tax. The annual regular-income allocation cannot identify
    // the tax paid on this sale.
    let sheltered = Return {
        net_capital_losses: 30_000_000,
        ..gain
    };
    assert_eq!(canada::taxable(&r, &sheltered), 0);
    assert_eq!(canada::adjusted_taxable(&r, &sheltered), 30_000_000);
    assert!(canada::minimum_tax(&r, &sheltered) > 0);
    let smaller = canada_return(
        canada::Income {
            gains: 30000000,
            ..no_canadian_income()
        },
        false,
    );
    assert!(canada::minimum_tax(&r, &smaller) <= canada::federal_regular(&r, &smaller));
}

#[test]
fn canada_returns_2026() {
    let r = canada2026();
    let pension = |employment| {
        canada_return(
            canada::Income {
                pension: 2400000,
                employment,
                ..no_canadian_income()
            },
            false,
        )
    };
    assert_eq!(canada::return_tax(&r, &pension(0)), 77672);
    assert_eq!(canada::return_tax(&r, &pension(100000)), 77443);
    let salary = |eligible| {
        canada_return(
            canada::Income {
                employment: 2000000,
                eligible,
                ..no_canadian_income()
            },
            false,
        )
    };
    assert_eq!(canada::return_tax(&r, &salary(0)), 10349);
    assert_eq!(canada::return_tax(&r, &salary(100000)), 8942);
    let base = canada_return(
        canada::Income {
            pension: 9000000,
            oas: 900000,
            ..no_canadian_income()
        },
        true,
    );
    let more = canada_return(
        canada::Income {
            pension: 9000000,
            oas: 900000,
            interest: 100000,
            ..no_canadian_income()
        },
        true,
    );
    assert_eq!(canada::recovery(&r, &base), 55155);
    assert_eq!(canada::recovery(&r, &more), 70155);
    assert_eq!(canada::net(&r, &more), canada::net(&r, &base) + 85000);
}

// `Law/Treaty/CanadaUS.lean`, on the worked year's figures

#[test]
fn treaty_credits() {
    let y = us2026();
    assert_eq!(
        treaty::non_citizen_tax(&y, true, &vec![(50000, treaty::Item::Dividends(true))]),
        7500
    );
    assert_eq!(share(764000, 50000, 10400000), 3673);
    assert_eq!(treaty::us_credit(3673, 7500, 9463, 3673), 0);
    assert_eq!(treaty::leftover(3673, 7500, 9463, 3673), 5790);
    assert_eq!(
        treaty::source(true, 50000, treaty::Item::Gains(4731)),
        Source::Resourced
    );
    assert_eq!(us::limit_shares(14692, 50000, 150000), (3673, 11019));
}

// `Simulator/Tax/Examples.lean`: the worked year

fn date(year: u128, month: u128, day: u128) -> Date {
    Date { year, month, day }
}

fn shelters(sheltered: &[Wrapper]) -> Shelters {
    let has = |w| sheltered.contains(&w);
    Shelters {
        ordinary: has(Wrapper::Ordinary),
        rrsp: has(Wrapper::Rrsp),
        tfsa: has(Wrapper::Tfsa),
        ira: has(Wrapper::Ira),
        plan529: has(Wrapper::Plan529),
        hsa: has(Wrapper::Hsa),
        elective: has(Wrapper::Elective),
        governmental: has(Wrapper::Governmental),
    }
}

const ADA: usize = 0;
const BEN: usize = 1;
const CHECKING: usize = 0;
const BROKERAGE: usize = 1;
const RRSP: usize = 2;

/// Ada and Ben, US citizens resident in Canada and married, their children
/// Cy and Di, and Eve, not yet born; 2026's payments and gains, and what was
/// withheld from Ada toward Canada.
fn worked_year() -> Input {
    let in_canada = Status {
        us_citizen: true,
        resident_in_canada: true,
        elects_out_of_rollover: false,
        elects_us_residence: false,
        common_law: false,
    };
    let person = |member, spouse: Option<usize>, born, gain: i128, owing, withheld| {
        let gains = if gain == 0 {
            vec![]
        } else {
            vec![Realized {
                date: date(2026, 12, 14),
                account: BROKERAGE,
                gain,
            }]
        };
        Person {
            facts: Facts {
                member,
                spouse,
                status: in_canada,
            },
            born,
            us_view: Legal {
                taxes: true,
                spouse,
            },
            canada_view: Legal {
                taxes: true,
                spouse,
            },
            us_gains: gains.clone(),
            us_currency_loss: 0,
            us_currency_gain: 0,
            us_short_gain: 0,
            us_short_loss: 0,
            canada_gains: gains,
            carried: returns::Carry {
                owing,
                ..carry_none(4)
            },
            withheld,
            claim: returns::GiftClaim {
                claimed_by: None,
                up_to: None,
            },
        }
    };
    let dividend = Flow::Earned(Item::Dividends(true, false, true));
    Input {
        year: 2026,
        people: vec![
            person(true, Some(BEN), date(1970, 1, 15), 50000, 800000, 1900000),
            person(true, Some(ADA), date(1968, 7, 1), 150000, 0, 0),
            person(true, None, date(2010, 3, 1), 0, 0, 0),
            person(true, None, date(2012, 9, 1), 0, 0, 0),
            person(false, None, date(2030, 1, 1), 0, 0, 0),
        ],
        wrappers: vec![
            Wrapper::Ordinary,
            Wrapper::Ordinary,
            Wrapper::Rrsp,
            Wrapper::Tfsa,
        ],
        joint: true,
        joint_before: true,
        us_shelters: shelters(&[
            Wrapper::Rrsp,
            Wrapper::Ira,
            Wrapper::Plan529,
            Wrapper::Hsa,
            Wrapper::Elective,
            Wrapper::Governmental,
        ]),
        canada_shelters: shelters(&[
            Wrapper::Rrsp,
            Wrapper::Tfsa,
            Wrapper::Ira,
            Wrapper::Elective,
            Wrapper::Governmental,
        ]),
        us_figures: us2026(),
        canada_rates: canada2026(),
        paid: vec![
            Payment {
                person: ADA,
                date: date(2026, 11, 2),
                account: RRSP,
                amount: 1000000,
                flow: Flow::Withdrawn(3000000),
            },
            Payment {
                person: ADA,
                date: date(2026, 11, 1),
                account: CHECKING,
                amount: 500000,
                flow: Flow::Withdrawn(1300000),
            },
            Payment {
                person: BEN,
                date: date(2026, 11, 1),
                account: CHECKING,
                amount: 500000,
                flow: Flow::Withdrawn(1300000),
            },
            Payment {
                person: ADA,
                date: date(2026, 11, 15),
                account: CHECKING,
                amount: 9000000,
                flow: Flow::Income(Item::Wages(false, false), None),
            },
            Payment {
                person: ADA,
                date: date(2026, 11, 20),
                account: BROKERAGE,
                amount: 50000,
                flow: dividend,
            },
            Payment {
                person: BEN,
                date: date(2026, 11, 20),
                account: BROKERAGE,
                amount: 150000,
                flow: dividend,
            },
        ],
    }
}

#[test]
fn the_worked_year() {
    let input = worked_year();
    let a = returns::assess(&input);
    let r = &a.year;
    // The joint return owes $7,640.00 less a credit of $7,393.45: $246.55.
    assert_eq!(r.us.len(), 1);
    assert_eq!(r.us[0].members, vec![ADA, BEN]);
    assert_eq!(r.us[0].filing, Filing::Joint);
    assert_eq!(
        r.us[0].owed,
        us::Owed {
            regular: 764000,
            credit: 739345,
            minimum: 0,
            niit: 0,
            additional: 0
        }
    );
    assert_eq!(us::owed_total(&r.us[0].owed), 24655);
    // Ada owes $24,801.40 to Canada, Ben nothing.
    let canada: Vec<_> = r
        .canada
        .iter()
        .map(|c| {
            (
                c.person,
                c.federal,
                c.provincial,
                c.recovery,
                c.contributions,
            )
        })
        .collect();
    assert_eq!(
        canada,
        vec![(ADA, 1341861, 561327, 0, 576952), (BEN, 0, 0, 0, 0)]
    );
    let credits: Vec<_> = r
        .canada
        .iter()
        .map(|c| (c.person, c.filed.foreign, c.filed.foreign_tax))
        .collect();
    assert_eq!(credits, vec![(ADA, 50000, 3673), (BEN, 150000, 11019)]);
    // What each carries into 2027.
    let ada = &r.carried[ADA].foreign;
    let ben = &r.carried[BEN].foreign;
    assert_eq!(ada.general.canada.left.last(), Some(&1042246));
    assert_eq!(ada.passive.canada.left.last(), Some(&121595));
    assert_eq!(ada.passive.resourced.left.iter().sum::<u128>(), 0);
    assert_eq!(ben.passive.resourced.room, 9961);
    // Nothing refunded; the bases of 2027's instalments: Ada's net tax owing
    // to Canada is her tax less the $19,000 withheld from her RRSP
    // withdrawal and her wages.
    assert_eq!((a.refund, a.us_base, a.canada_base), (0, 24655, 3188));
    assert_eq!(a.carried[ADA].owing, 3188);
    assert_eq!(
        a.carried[ADA].foreign.general.canada.left,
        r.carried[ADA].foreign.general.canada.left
    );
}

// `Law/Returns.lean`: whose return claims each person's gifts in Canada

/// The worked year, with Ben giving $1,000 in cash in December and Ada $300,
/// and what the household chooses of each one's gifts.
fn giving_year(ben: returns::GiftClaim, ada: returns::GiftClaim) -> Input {
    let mut input = worked_year();
    for (who, amount) in [(BEN, 100000), (ADA, 30000)] {
        input.paid.push(Payment {
            person: who,
            date: date(2026, 12, 1),
            account: CHECKING,
            amount,
            flow: Flow::Given(taxes::Gift::Cash),
        });
    }
    input.people[BEN].claim = ben;
    input.people[ADA].claim = ada;
    input
}

#[test]
fn gifts_claimed_by_a_spouse() {
    let own = returns::GiftClaim {
        claimed_by: None,
        up_to: None,
    };
    let to_ada = returns::GiftClaim {
        claimed_by: Some(ADA),
        up_to: None,
    };
    let canada = |input: &Input| {
        let r = returns::assess(input).year;
        let of = |p| r.canada.iter().find(|c| c.person == p).unwrap().clone();
        (of(ADA), of(BEN))
    };
    let moved = |used, added| taxes::schedule::Moved {
        used,
        expired: 0,
        added,
    };
    // Each claims their own, all of it: Ada $300, Ben $1,000.
    let (a, b) = canada(&giving_year(own, own));
    assert_eq!((a.filed.gifts, b.filed.gifts), (30000, 100000));
    assert_eq!(
        (a.gifts_moved, b.gifts_moved),
        (moved(30000, 30000), moved(100000, 100000))
    );
    // Ben owes Canada nothing, so his credit is lost.
    assert_eq!(b.federal, 0);
    let federal_own = a.federal;
    // Ben's gifts on Ada's return: she claims $1,300 and he none; both are
    // used, and her federal tax falls by the credit on Ben's $1,000, at 29%,
    // $290: her first $200 is her own.
    let (a, b) = canada(&giving_year(to_ada, own));
    assert_eq!((a.filed.gifts, b.filed.gifts), (130000, 0));
    assert_eq!(
        (a.gifts_moved, b.gifts_moved),
        (moved(30000, 30000), moved(100000, 100000))
    );
    assert_eq!((federal_own - a.federal, b.federal), (29000, 0));
    // Ada claims $500 of the $1,300: her $300 first, then $200 of Ben's, and
    // $800 of his is carried.
    let (a, b) = canada(&giving_year(
        to_ada,
        returns::GiftClaim {
            claimed_by: None,
            up_to: Some(50000),
        },
    ));
    assert_eq!((a.filed.gifts, b.filed.gifts), (50000, 0));
    assert_eq!(
        (a.gifts_moved, b.gifts_moved),
        (moved(30000, 30000), moved(20000, 100000))
    );
    assert_eq!(b.gifts, vec![0, 0, 0, 0, 80000]);
    // Ben names Cy, who is not his spouse: each claims their own.
    let (a, b) = canada(&giving_year(
        returns::GiftClaim {
            claimed_by: Some(2),
            up_to: None,
        },
        own,
    ));
    assert_eq!((a.filed.gifts, b.filed.gifts), (30000, 100000));
}

#[test]
fn currency_alone_files_and_stays_ordinary() {
    let mut x = worked_year();
    x.paid.clear();
    x.people.truncate(1);
    let p = &mut x.people[0];
    p.us_gains.clear();
    p.canada_gains.clear();
    p.us_view.spouse = None;
    p.canada_view.spouse = None;
    p.facts.spouse = None;
    p.us_currency_loss = 50000;
    let r = returns::assess(&x).year;
    assert_eq!(r.us.len(), 1);
    assert!(r.canada.is_empty());
    assert_eq!(r.us[0].years[0].1.currency_loss, 50000);
    assert_eq!(r.us[0].agi, 0);
    assert_eq!(r.us[0].losses[0].1.long, 0);

    x.people[0].us_currency_loss = 0;
    x.people[0].us_currency_gain = 5000000;
    for abroad in [true, false] {
        x.people[0].facts.status.resident_in_canada = abroad;
        let r = returns::assess(&x).year;
        let u = &r.us[0];
        let t = us::member_totals(&x.us_figures.limits, &u.years[0].1);
        assert_eq!(u.agi, 5000000);
        assert_eq!(t.ordinary, 5000000);
        assert_eq!(t.investment, 5000000);
        assert_eq!(t.foreign.passive.canada, if abroad { 5000000 } else { 0 });
        assert_eq!(t.foreign.passive.us, if abroad { 0 } else { 5000000 });
        assert_eq!(t.capital.long_gain, 0);
        assert_eq!(t.capital.short_gain, 0);
    }
}

#[test]
fn currency_losses_offset_joint_income_without_a_capital_loss_limit() {
    let mut x = worked_year();
    let before = returns::assess(&x).year;
    x.people[ADA].us_currency_loss = 400000;
    x.people[BEN].us_currency_loss = 300000;
    let after = returns::assess(&x).year;
    assert_eq!(before.us[0].agi - after.us[0].agi, 700000);
    assert_eq!(after.us[0].losses, before.us[0].losses);
}

#[test]
fn currency_net_changes_investment_income_and_capital_loss_absorption() {
    let y = us2026();
    // Wages alone exceed the threshold, so only net investment income limits NIIT.
    let mut m = earning(Income {
        wages: us_only(30000000),
        interest: us_only(100000),
        ..no_income()
    });
    m.currency_gain = 50000;
    let t = us::member_totals(&y.limits, &m);
    assert_eq!(us::niit_on(Filing::Other, &t), 5700);
    m.currency_gain = 0;
    m.currency_loss = 50000;
    let t = us::member_totals(&y.limits, &m);
    assert_eq!(us::niit_on(Filing::Other, &t), 1900);
    m.currency_loss = 150000;
    let t = us::member_totals(&y.limits, &m);
    assert_eq!(us::niit_on(Filing::Other, &t), 0);

    // The ordinary loss leaves only $1,000 above the standard deduction.
    let mut m = earning(Income {
        wages: us_only(y.basic_deduction.other + 300000),
        ..no_income()
    });
    m.loss = 300000;
    m.currency_loss = 200000;
    let t = us::member_totals(&y.limits, &m);
    assert_eq!(us::losses_out(&y, Filing::Other, &t).long, 200000);
}

#[test]
fn short_term_only_files_at_ordinary_rates() {
    let mut x = worked_year();
    x.paid.clear();
    x.people.truncate(1);
    let p = &mut x.people[0];
    p.us_gains.clear();
    p.canada_gains.clear();
    p.us_view.spouse = None;
    p.canada_view.spouse = None;
    p.facts.spouse = None;
    p.born = date(1980, 1, 1);
    p.us_short_gain = 5_000_000;
    let year = returns::assess(&x).year;
    assert_eq!(year.us.len(), 1);
    assert!(year.canada.is_empty());
    let u = &year.us[0];
    assert_eq!(u.agi, 5_000_000);
    // $50,000 less $16,100. First $12,400 at 10%, next $21,500 at 12%.
    assert_eq!(u.owed.regular, 382_000);
    let t = us::member_totals(&x.us_figures.limits, &u.years[0].1);
    assert_eq!(t.investment, 5_000_000);
    assert_eq!(us::preferred(&t), 0);
    x.people[0].us_short_gain = 0;
    x.people[0].us_short_loss = 500_000;
    let year = returns::assess(&x).year;
    assert_eq!(year.us[0].losses[0].1.short, 500_000);
}

#[test]
fn joint_netting_preserves_the_surviving_character() {
    let y = us2026();
    let a = Received {
        short_gain: 800_000,
        ..earning(Income {
            gains: us_only(400_000),
            ..no_income()
        })
    };
    let mut b = Received {
        short_loss: 300_000,
        carried: us::Losses {
            short: 0,
            long: 600_000,
        },
        ..earning(no_income())
    };
    // A $5,000 net short gain absorbs the $2,000 net long loss.
    let t = totals(&y, &[a.clone(), b.clone()]);
    assert_eq!(us::short_taxable(&t.capital), 300_000);
    assert_eq!(us::preferred(&t), 0);
    // A $1,000 net short loss offsets the $4,000 long gain.
    b.short_loss = 900_000;
    b.carried.long = 0;
    let t = totals(&y, &[a, b]);
    assert_eq!(us::short_taxable(&t.capital), 0);
    assert_eq!(us::preferred(&t), 300_000);
    assert_eq!(us::agi(Filing::Joint, &t), 300_000);
}

#[test]
fn native_treaty_credits_use_the_payment_and_average_quotes() {
    use taxes::currency::Quote;
    use taxes::treaty::TaxShare;
    use taxes::Kind;

    let income = TaxShare {
        part: 4_000,
        whole: 10_000,
    };
    let usd_to_cad = Quote {
        numerator: 100,
        denominator: 75,
    };
    let cad_to_usd = Quote {
        numerator: 70,
        denominator: 100,
    };
    let (deducted, creditable) =
        treaty::canada_credit_at(Kind::Dividends, 10_000, 2_400, 900, usd_to_cad).unwrap();
    assert_eq!((deducted, creditable), (1_700, 1_200));
    let canadian_credit = TaxShare {
        part: u64::try_from(creditable).unwrap(),
        whole: 2_000,
    };
    assert_eq!(
        treaty::us_credit_at(
            2_400,
            900,
            10_000,
            8_000,
            income,
            canadian_credit,
            cad_to_usd
        ),
        Some((1_500, 460))
    );

    let parity = Quote {
        numerator: 1,
        denominator: 1,
    };
    let (deducted, creditable) =
        treaty::canada_credit_at(Kind::Dividends, 10_000, 2_400, 900, parity).unwrap();
    assert_eq!((deducted, creditable), (900, 900));
    let canadian_credit = TaxShare {
        part: u64::try_from(creditable).unwrap(),
        whole: 2_000,
    };
    assert_eq!(
        treaty::us_credit_at(2_400, 900, 10_000, 8_000, income, canadian_credit, parity),
        Some((1_500, 1_600))
    );
}

#[test]
fn native_credit_rounds_the_allocation_before_translation_and_refuses_a_zero_quote() {
    use taxes::currency::Quote;
    use taxes::treaty::TaxShare;
    use taxes::Kind;

    let half = TaxShare { part: 1, whole: 2 };
    let quote = Quote {
        numerator: 3,
        denominator: 2,
    };
    // Five cents at this quote translates to eight, but only two native
    // cents are allocated, which then translate to three.
    assert_eq!(treaty::tax_share_at(5, half, quote), Some(3));
    assert_eq!(
        treaty::tax_share_at(5, TaxShare { part: 0, whole: 0 }, quote),
        Some(0)
    );
    for invalid in [
        Quote {
            numerator: 0,
            denominator: 1,
        },
        Quote {
            numerator: 1,
            denominator: 0,
        },
    ] {
        assert_eq!(
            treaty::canada_credit_at(Kind::Dividends, 10_000, 2_400, 900, invalid),
            None
        );
        assert_eq!(
            treaty::us_credit_at(2_400, 900, 10_000, 8_000, half, half, invalid),
            None
        );
    }
}

#[test]
fn canadian_income_reads_cad_wages_and_applies_the_usd_treaty_threshold() {
    let in_usd = vec![Payment {
        person: 0,
        date: Date {
            year: 2026,
            month: 4,
            day: 1,
        },
        account: 0,
        amount: 900_000,
        flow: Flow::Income(Item::Wages(true, false), None),
    }];
    let in_cad = vec![Payment {
        amount: 1_200_000,
        ..in_usd[0]
    }];
    let items = vec![(0, treaty::Item::Wages(true, false))];

    let native = returns::ca_base_at(true, &in_cad, &in_usd, &items, 0, Source::Canada, 0);
    assert_eq!(native.wages.resourced, 1_200_000);
    assert_eq!(native.wages.us, 0);

    let parity = returns::ca_base_at(true, &in_usd, &in_usd, &items, 0, Source::Canada, 0);
    assert_eq!(
        parity,
        returns::ca_base(true, &in_usd, &items, 0, Source::Canada, 0)
    );
}

#[test]
fn native_assembly_uses_each_payments_currency_and_the_members_credit_quotes() {
    use taxes::currency::Quote;
    use taxes::returns::{CanadaAmounts, CreditQuotes};

    let input = worked_year();
    let one = Quote {
        numerator: 1,
        denominator: 1,
    };
    let mut quotes = vec![
        CreditQuotes {
            usd_to_cad: one,
            cad_to_usd: one
        };
        input.people.len()
    ];
    let mut cad: Vec<_> = input
        .paid
        .iter()
        .map(|p| CanadaAmounts {
            amount: p.amount,
            deferral_or_account_value: match p.flow {
                Flow::Income(_, Some(d)) => d.amount,
                Flow::Withdrawn(value) => value,
                _ => 0,
            },
        })
        .collect();

    let parity = returns::assemble_native(&input, &cad, &quotes).unwrap();
    assert_eq!(parity, returns::assemble(&input));

    // Ada's Canadian wages and the CAD values of the transfers arrive as
    // independently translated amounts. Canada's employment and the US AGI
    // consequently read different monetary views of the same wage row.
    cad[3].amount = 12_000_000;
    quotes[ADA] = CreditQuotes {
        usd_to_cad: Quote {
            numerator: 4,
            denominator: 3,
        },
        cad_to_usd: Quote {
            numerator: 7,
            denominator: 10,
        },
    };
    let native = returns::assemble_native(&input, &cad, &quotes).unwrap();
    assert_eq!(
        native
            .canada
            .iter()
            .find(|r| r.person == ADA)
            .unwrap()
            .filed
            .income
            .employment,
        12_000_000
    );
    assert_eq!(native.us[0].agi, parity.us[0].agi);

    // When just the US credit quote changes, Canada's return is identical.
    quotes[ADA].cad_to_usd = one;
    let changed_usd_quote = returns::assemble_native(&input, &cad, &quotes).unwrap();
    assert_eq!(changed_usd_quote.canada, native.canada);
    assert_ne!(
        changed_usd_quote.us[0].owed.credit,
        native.us[0].owed.credit
    );

    quotes[ADA].usd_to_cad.numerator = 0;
    assert_eq!(returns::assemble_native(&input, &cad, &quotes), None);
    cad.pop();
    assert_eq!(returns::assemble_native(&input, &cad, &quotes), None);
}

/// Half the $20,000 Canadian gain is included, then $6,000 of carried
/// losses leave $4,000. Allocate tax over $94,000 including the wage.
/// The test sets the US basis independently, at and one cent above the
/// largest US gain qualifying at the converted tax payment.
#[test]
fn sale_source_uses_the_remaining_inclusion_and_the_payment_quote() {
    use taxes::currency::Quote;
    use taxes::returns::{CanadaAmounts, CreditQuotes};

    let mut x = worked_year();
    x.paid = vec![x.paid[3].clone()];
    x.people[ADA].canada_gains[0].gain = 2_000_000;
    x.people[ADA].carried.canada_losses = 600_000;
    let cad = vec![CanadaAmounts {
        amount: 9_000_000,
        deferral_or_account_value: 0,
    }];
    let quotes = vec![
        CreditQuotes {
            usd_to_cad: Quote {
                numerator: 4,
                denominator: 3
            },
            cad_to_usd: Quote {
                numerator: 3,
                denominator: 4
            },
        };
        x.people.len()
    ];
    let assess = |x: &Input| returns::assemble_native(x, &cad, &quotes).unwrap();
    let y = assess(&x);
    let filed = &y.canada.iter().find(|r| r.person == ADA).unwrap().filed;
    assert_eq!(canada::capital(&filed.income), 1_000_000);
    assert_eq!(canada::loss_deduction(filed), 600_000);
    let allocated = canada::return_tax(&x.canada_rates, filed) * 400_000 / 9_400_000;
    let paid = (3 * allocated + 2) / 4;
    assert!(paid > 0);
    let source = |x: &Input| {
        let y = assess(x);
        y.us.iter()
            .flat_map(|u| &u.years)
            .find(|(p, _)| *p == ADA)
            .unwrap()
            .1
            .gain_at
    };
    x.people[ADA].us_gains[0].gain = (paid * 10) as i128;
    assert_eq!(source(&x), Source::Canada);
    x.people[ADA].us_gains[0].gain += 1;
    assert_eq!(source(&x), Source::Resourced);
    x.people[ADA].us_gains[0].gain = 1;
    x.people[ADA].carried.canada_losses = 1_000_000;
    assert_eq!(source(&x), Source::Resourced);
}

#[test]
fn parental_benefit_and_qualifying_employer_supplement() {
    let r = canada2026();
    let x = canada_return(
        canada::Income {
            employment: 2_000_000,
            top_up: 1_000_000,
            parental_ei: 3_000_000,
            ..no_canadian_income()
        },
        false,
    );
    assert_eq!(canada::received(&x.income), 5_000_000);
    assert_eq!(
        canada::credited(&r.payroll, 2_000_000, 1_000_000),
        81_675 + 16_300
    );
    assert_eq!(
        canada::contributions(&r.payroll, 2_000_000, 1_000_000),
        81_675 + 16_500 + 16_300
    );
    assert_eq!(canada::taxable(&r, &x), 5_000_000 - 16_500);
}
