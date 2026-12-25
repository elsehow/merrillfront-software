//! **Each year's figures** (`Facts.figures`), in dollars and in ten-thousandths.
//!
//! An `indexed` amount is 2026's, then 2027's, as enacted (`Law/US/Rates.lean`,
//! `Law/Canada/Rates.lean`), and after that grows with what living costs in its
//! country. A `fixed` one is a number of dollars in its statute, and stays.
//! Amounts the engine holds itself are of that kind.
//!
//! Where this is simpler than the statutes:
//! - Limits that follow wages follow prices: the RRSP limit (ITA s. 146(1)), and
//!   the maximums of the CPP (CPP s. 18) and EI (EIA s. 4).
//! - Amounts grow by the year's own prices, not by an index of earlier months.
//! - They are not rounded to the multiples the statutes name.
use crate::law::price;
use crate::*;
use taxes::canada::{Fraction, Part, Payroll, Rates, Tapered};
use taxes::currency::{canada_at, nearest};
use taxes::schedule::{Band, Schedule};
use taxes::us::{Exemption, Figures, Limits, PerFiling};

/// What living costs in each country, as an asset nobody owns.
pub const US_PRICES: Asset = 2;
pub const CANADIAN_PRICES: Asset = 3;

/// The last year enacted, and the last for which BC's amounts are frozen
/// (BC ITA s. 4.52(4.25)).
pub const ENACTED: u32 = 2027;
const FROZEN: u32 = 2030;

/// A year, and its prices in millionths of those its amounts were last set at.
struct Level {
    year: u32,
    prices: u128,
}

pub fn figures(h: &Household, f: &Facts, year: u32) -> (Figures, Rates) {
    assert!(ENACTED - 1 <= year);
    let federal = level(h, f, Country::Canada, ENACTED, year);
    let province = level(h, f, Country::Canada, FROZEN, year);
    let rates = canadian(&federal, &province);
    (
        american(&level(h, f, Country::Us, ENACTED, year)),
        canada_at(&rates, price(h, f, year, LOONIE), SCALE),
    )
}

fn level(h: &Household, f: &Facts, c: Country, set: u32, year: u32) -> Level {
    let prices = if year <= set {
        1_000_000
    } else {
        let (now, then) = match c {
            Country::Us => (price(h, f, year, US_PRICES), price(h, f, set, US_PRICES)),
            Country::Canada => (
                price(h, f, year, CANADIAN_PRICES) * price(h, f, set, LOONIE),
                price(h, f, set, CANADIAN_PRICES) * price(h, f, year, LOONIE),
            ),
        };
        nearest(now * 1_000_000, then)
    };
    Level { year, prices }
}

fn indexed(l: &Level, in_2026: u128, in_2027: u128) -> u128 {
    let dollars = if l.year < ENACTED { in_2026 } else { in_2027 };
    nearest(dollars * l.prices, 10_000)
}

fn fixed(dollars: u128) -> u128 {
    dollars * 100
}

fn rate(ten_thousandths: u128) -> u128 {
    ten_thousandths * 100
}

/// Bands: where each ends, in 2026 and in 2027, and its rate; and the rate above
/// them.
fn schedule(l: &Level, bands: &[(u128, u128, u128)], top: u128) -> Schedule {
    let mut out = Vec::new();
    let mut from = 0;
    let mut i = 0;
    while i < bands.len() {
        let to = indexed(l, bands[i].0, bands[i].1);
        let (width, rate) = (to - from, rate(bands[i].2));
        out.push(Band { width, rate });
        from = to;
        i += 1;
    }
    let top = rate(top);
    Schedule { bands: out, top }
}

fn american(l: &Level) -> Figures {
    Figures {
        // § 1(j)(2), (3)(B).
        ordinary: PerFiling {
            joint: schedule(
                l,
                &[
                    (24_800, 25_600, 1000),
                    (100_800, 104_050, 1200),
                    (211_400, 218_250, 2200),
                    (403_550, 416_650, 2400),
                    (512_450, 529_100, 3200),
                    (768_700, 793_650, 3500),
                ],
                3700,
            ),
            separate: schedule(
                l,
                &[
                    (12_400, 12_800, 1000),
                    (50_400, 52_025, 1200),
                    (105_700, 109_125, 2200),
                    (201_775, 208_325, 2400),
                    (256_225, 264_550, 3200),
                    (384_350, 396_825, 3500),
                ],
                3700,
            ),
            other: schedule(
                l,
                &[
                    (12_400, 12_800, 1000),
                    (50_400, 52_025, 1200),
                    (105_700, 109_125, 2200),
                    (201_775, 208_325, 2400),
                    (256_225, 264_550, 3200),
                    (640_600, 661_375, 3500),
                ],
                3700,
            ),
        },
        // § 1(h)(1), (j)(5).
        capital_gains: PerFiling {
            joint: schedule(l, &[(98_900, 102_100, 0), (613_700, 633_600, 1500)], 2000),
            separate: schedule(l, &[(49_450, 51_050, 0), (306_850, 316_800, 1500)], 2000),
            other: schedule(l, &[(49_450, 51_050, 0), (545_500, 563_200, 1500)], 2000),
        },
        // § 63(c)(4), (7), (f).
        basic_deduction: PerFiling {
            joint: indexed(l, 32_200, 33_200),
            separate: indexed(l, 16_100, 16_600),
            other: indexed(l, 16_100, 16_600),
        },
        aged_deduction: PerFiling {
            joint: indexed(l, 1_650, 1_700),
            separate: indexed(l, 1_650, 1_700),
            other: indexed(l, 2_050, 2_100),
        },
        // § 151(d)(5)(C)(i): in years beginning before 2029.
        senior: if l.year < 2029 { fixed(6_000) } else { 0 },
        // § 55(b)(1)(A), (d)(1), (2), (4).
        exemption: PerFiling {
            joint: exemption(
                indexed(l, 140_200, 144_700),
                indexed(l, 1_000_000, 1_031_900),
            ),
            separate: exemption(indexed(l, 70_100, 72_350), indexed(l, 500_000, 515_950)),
            other: exemption(indexed(l, 90_100, 93_000), indexed(l, 500_000, 515_950)),
        },
        phase_out: rate(5000),
        minimum: PerFiling {
            joint: schedule(l, &[(244_500, 252_500, 2600)], 2800),
            separate: schedule(l, &[(122_250, 126_250, 2600)], 2800),
            other: schedule(l, &[(244_500, 252_500, 2600)], 2800),
        },
        // §§ 402(g)(4), 414(v)(2)(C), (7), 219(b)(5)(C).
        limits: Limits {
            deferral: indexed(l, 24_500, 25_500),
            catch_up: indexed(l, 8_000, 8_500),
            catch_up_at60: indexed(l, 11_250, 11_750),
            roth_catch_up: indexed(l, 150_000, 155_000),
            ira: indexed(l, 7_500, 7_500),
            ira_catch_up: indexed(l, 1_100, 1_100),
        },
    }
}

fn exemption(amount: u128, phase_out_from: u128) -> Exemption {
    Exemption {
        amount,
        phase_out_from,
    }
}

fn canadian(l: &Level, bc: &Level) -> Rates {
    // s. 117(2)(d), (e), which ss. 118(1.1) and 127.53(1)(a) name.
    let fourth = indexed(l, 181_440, 186_157);
    let fifth = indexed(l, 258_482, 265_203);
    let basic = indexed(l, 16_452, 16_879);
    let maximum = indexed(l, 74_600, 76_700);
    Rates {
        // s. 146(1).
        rrsp_limit: indexed(l, 33_810, 35_390),
        federal: Part {
            schedule: schedule(
                l,
                &[
                    (58_523, 60_044, 1400),
                    (117_045, 120_088, 2050),
                    (181_440, 186_157, 2600),
                    (258_482, 265_203, 2900),
                ],
                3300,
            ),
            // s. 118(1.1).
            basic,
            basic_cut: basic - indexed(l, 14_829, 15_214),
            basic_from: fourth,
            basic_width: fifth - fourth,
            // s. 118(2), (3), (10).
            age: tapered(indexed(l, 9_208, 9_448), indexed(l, 46_432, 47_639), 1500),
            pension: fixed(2_000),
            employment: indexed(l, 1_501, 1_540),
            reduction: tapered(0, 0, 0),
            // s. 121.
            other_credit: Fraction { num: 9, den: 13 },
            eligible_credit: Fraction { num: 6, den: 11 },
            // s. 118.1(3).
            gift_rate: rate(2900),
            gift_first: fixed(200),
        },
        province: Part {
            // BC ITA s. 4.1(1).
            schedule: schedule(
                bc,
                &[
                    (50_363, 50_363, 560),
                    (100_728, 100_728, 770),
                    (115_648, 115_648, 1050),
                    (140_430, 140_430, 1229),
                    (190_405, 190_405, 1470),
                    (265_545, 265_545, 1680),
                ],
                2050,
            ),
            // ss. 4.3(1), 4.31, 4.32, 4.301.
            basic: indexed(bc, 13_216, 13_216),
            basic_cut: 0,
            basic_from: 0,
            basic_width: 0,
            age: tapered(indexed(bc, 5_927, 5_927), indexed(bc, 44_119, 44_119), 1500),
            pension: fixed(1_000),
            employment: 0,
            reduction: tapered(indexed(bc, 690, 690), indexed(bc, 25_570, 25_570), 356),
            // ss. 4.69, 4.4.
            other_credit: Fraction { num: 15, den: 100 },
            eligible_credit: Fraction {
                num: 828,
                den: 1900,
            },
            gift_rate: rate(1680),
            gift_first: fixed(200),
        },
        // CPP ss. 17, 17.1, 20 and Schedules 1 and 2; EIA s. 4.
        payroll: Payroll {
            exemption: fixed(3_500),
            contributory: maximum - fixed(3_500),
            additional: indexed(l, 85_000, 87_400) - maximum,
            insurable: indexed(l, 68_900, 70_800),
            base: if l.year < 2027 { rate(495) } else { rate(475) },
            first: rate(100),
            second: rate(400),
            ei: if l.year < 2027 { rate(163) } else { rate(164) },
        },
        // s. 180.2, by s. 117.1.
        oas_threshold: indexed(l, 95_323, 97_801),
        minimum_exemption: fourth,
        // s. 156.1(1).
        instalment_threshold: fixed(3_000),
    }
}

fn tapered(amount: u128, start: u128, ten_thousandths: u128) -> Tapered {
    let rate = rate(ten_thousandths);
    Tapered {
        amount,
        start,
        rate,
    }
}
