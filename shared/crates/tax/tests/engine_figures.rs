//! The engine's figures built from production's vendored 2026 data are the
//! specification's 2026 figures (`US.rates2026`, `Canada.rates2026`, as
//! `spec/taxes/tests/examples.rs` transcribes them), field for field, at
//! base indices and one US dollar to the Canadian dollar.

use rust_decimal::Decimal;
use tax::engine::figures;
use tax::numeraire::{PriceLevel, TableIndices};
use taxes::canada::{self, Fraction, Part, Payroll, Tapered};
use taxes::schedule::{Band, Schedule};
use taxes::us::{Exemption, Figures, Limits, PerFiling};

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

#[test]
fn us_figures_are_the_specifications() {
    assert_eq!(figures::us_figures(2026, Decimal::ONE).unwrap(), us2026());
}

#[test]
fn canada_figures_are_the_specifications() {
    let (_, got) = figures::figures(2026, TableIndices::BASE, Decimal::ONE).unwrap();
    let want = canada2026();
    assert_eq!(got.federal, want.federal);
    assert_eq!(got.payroll, want.payroll);
    assert_eq!(got, want);
}

/// Converted at a rate and indexed, a schedule's thresholds move together.
#[test]
fn figures_scale_with_the_rate_and_the_index() {
    let at = |rate: Decimal, index: Decimal| {
        let level = PriceLevel::new(index).unwrap();
        figures::canada_rates(
            TableIndices {
                us: level,
                ca: level,
                bc: None,
            },
            rate,
        )
        .unwrap()
    };
    let base = at(Decimal::ONE, Decimal::ONE);
    let half = at(Decimal::new(5, 1), Decimal::ONE);
    let doubled = at(Decimal::new(5, 1), Decimal::TWO);
    assert_eq!(half.federal.basic * 2, base.federal.basic);
    assert_eq!(doubled.federal.basic, base.federal.basic);
    assert_eq!(doubled.federal.schedule, base.federal.schedule);
    // s. 118(3)'s $2,000 is not indexed, nor s. 118.1(3)'s $200 or
    // s. 156.1(1)'s $3,000; each is converted.
    assert_eq!(doubled.federal.pension, half.federal.pension);
    assert_eq!(half.federal.gift_first * 2, base.federal.gift_first);
    assert_eq!(doubled.province.gift_first, half.province.gift_first);
    assert_eq!(half.instalment_threshold * 2, base.instalment_threshold);
    assert_eq!(doubled.instalment_threshold, half.instalment_threshold);
    let us = figures::us_figures(2026, Decimal::TWO).unwrap();
    assert_eq!(us.basic_deduction.joint, 2 * 3220000);
    assert_eq!(us.senior, 600000);
}

/// A run opening in 2026 assesses every later year on 2026's tables, never
/// on a later vendored year's; the deduction for seniors ends after 2028.
#[test]
fn senior_deduction_expires_after_2028_without_changing_other_figures() {
    let on_2026 = |year| {
        figures::figures_on(2026, year, TableIndices::BASE, Decimal::ONE)
            .unwrap()
            .0
    };
    for year in [2026, 2027, 2028] {
        assert_eq!(on_2026(year), us2026());
    }
    let mut later = us2026();
    later.senior = 0;
    for year in [2029, 2055] {
        assert_eq!(on_2026(year), later);
    }
}

/// A run's tables are a vendored year's, no later than the year assessed.
#[test]
fn a_run_reads_only_its_opening_years_tables() {
    let on = |table, year| figures::figures_on(table, year, TableIndices::BASE, Decimal::ONE);
    assert!(on(2027, 2026).is_err());
    assert!(on(2028, 2030).is_err());
    assert!(on(2024, 2026).is_err());
    assert_eq!(
        on(2027, 2028).unwrap().0,
        figures::us_figures(2027, Decimal::ONE).unwrap()
    );
    assert_eq!(on(2027, 2030).unwrap().0.senior, 0);
    assert_ne!(on(2026, 2027).unwrap().0, on(2027, 2027).unwrap().0);
}

/// Canada Pension Plan, Schedule 1 as amended by 2026 c. 22, ss. 42–43.
/// At a fixed index, later projections retain the 2027 CPP and EI ceilings and rates.
#[test]
fn cpp_and_ei_follow_the_enacted_year() {
    let mut expected = canada2026().payroll;
    for year in [2026, 2027, 2030] {
        let (_, rates) = figures::figures(year, TableIndices::BASE, Decimal::ONE).unwrap();
        if year >= 2027 {
            expected.contributory = 7_670_000 - 350_000;
            expected.additional = 8_740_000 - 7_670_000;
            expected.base = 47_500;
            expected.insurable = 7_080_000;
            expected.ei = 16_400;
        }
        assert_eq!(rates.payroll, expected);
    }
}

#[test]
fn published_tables_preserve_calendar_and_index_changes() {
    let base = figures::us_figures(2028, Decimal::ONE).unwrap();
    let expired = figures::us_figures(2029, Decimal::ONE).unwrap();
    let doubled = figures::us_figures(2028, Decimal::TWO).unwrap();
    let prior = figures::us_figures(2027, Decimal::ONE).unwrap();
    assert_eq!(base.senior, 600_000);
    assert_eq!(expired.senior, 0);
    assert_eq!(doubled.senior, base.senior);
    assert_eq!(
        doubled.basic_deduction.joint,
        2 * base.basic_deduction.joint
    );
    assert_eq!(prior.senior, base.senior);
    assert_eq!(prior.basic_deduction.joint, base.basic_deduction.joint);
}
