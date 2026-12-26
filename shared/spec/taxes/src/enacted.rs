//! What each country has enacted for a tax year, as its documents print it:
//! whole dollars, and hundredths of a percent. The law's pages name the
//! documents (`US.enacted` in `Law/US/Rates.lean`, `Canada.enacted` in
//! `Law/Canada/Rates.lean`), and the figures are proved to be theirs
//! (`Law/Engine/Returned/Enacted.lean`).
//!
//! **For another year**, state its figures on those pages and here. The proof
//! fails if the two differ.

use crate::canada::income_tax::{Fraction, Part, Rates, Tapered};
use crate::canada::payroll::Payroll;
use crate::schedule::{Band, Schedule};
use crate::us::rates::{Exemption, Figures, PerFiling};

/// The first and the last year enacted.
pub const FIRST: u32 = 2025;
pub const LAST: u32 = 2027;

/// A year of the US's: a joint return's, a separate one's, any other's.
struct Us {
    /// Where the bands end.
    ordinary: [[u128; 6]; 3],
    gains: [[u128; 2]; 3],
    basic: [u128; 3],
    aged: [u128; 3],
    exemption: [u128; 3],
    phase_out_from: [u128; 3],
    phase_out: u128,
    minimum: [u128; 3],
}

/// A year of Canada's and British Columbia's.
struct Canada {
    rrsp_limit: u128,
    /// Where the bands end, and the first one's rate.
    federal: [u128; 4],
    federal_lowest: u128,
    /// The basic personal amount, at its most and at its least.
    basic: [u128; 2],
    /// An amount, and the income it falls from.
    age: [u128; 2],
    employment: u128,
    oas_threshold: u128,
    bc: [u128; 6],
    bc_lowest: u128,
    bc_basic: u128,
    bc_age: [u128; 2],
    bc_reduction: [u128; 2],
    /// The CPP's two ceilings and its base rate; EI's maximum and its rate.
    pensionable: [u128; 2],
    base: u128,
    insurable: u128,
    ei: u128,
}

/// The US's figures for a year; after the last enacted, that one's.
pub fn us(year: u32) -> Figures {
    assert!(FIRST <= year);
    if year <= 2025 {
        us_figures(&Us {
            ordinary: [
                [23_850, 96_950, 206_700, 394_600, 501_050, 751_600],
                [11_925, 48_475, 103_350, 197_300, 250_525, 375_800],
                [11_925, 48_475, 103_350, 197_300, 250_525, 626_350],
            ],
            gains: [[96_700, 600_050], [48_350, 300_000], [48_350, 533_400]],
            basic: [31_500, 15_750, 15_750],
            aged: [1_600, 1_600, 2_000],
            exemption: [137_000, 68_500, 88_100],
            phase_out_from: [1_252_700, 626_350, 626_350],
            phase_out: 2500,
            minimum: [239_100, 119_550, 239_100],
        })
    } else if year <= 2026 {
        us_figures(&Us {
            ordinary: [
                [24_800, 100_800, 211_400, 403_550, 512_450, 768_700],
                [12_400, 50_400, 105_700, 201_775, 256_225, 384_350],
                [12_400, 50_400, 105_700, 201_775, 256_225, 640_600],
            ],
            gains: [[98_900, 613_700], [49_450, 306_850], [49_450, 545_500]],
            basic: [32_200, 16_100, 16_100],
            aged: [1_650, 1_650, 2_050],
            exemption: [140_200, 70_100, 90_100],
            phase_out_from: [1_000_000, 500_000, 500_000],
            phase_out: 5000,
            minimum: [244_500, 122_250, 244_500],
        })
    } else {
        us_figures(&Us {
            ordinary: [
                [25_600, 104_050, 218_250, 416_650, 529_100, 793_650],
                [12_800, 52_025, 109_125, 208_325, 264_550, 396_825],
                [12_800, 52_025, 109_125, 208_325, 264_550, 661_375],
            ],
            gains: [[102_100, 633_600], [51_050, 316_800], [51_050, 563_200]],
            basic: [33_200, 16_600, 16_600],
            aged: [1_700, 1_700, 2_100],
            exemption: [144_700, 72_350, 93_000],
            phase_out_from: [1_031_900, 515_950, 515_950],
            phase_out: 5000,
            minimum: [252_500, 126_250, 252_500],
        })
    }
}

/// Canada's figures for a year, in Canadian cents; after the last enacted, that
/// one's.
pub fn canada(year: u32) -> Rates {
    assert!(FIRST <= year);
    if year <= 2025 {
        canada_rates(&Canada {
            rrsp_limit: 32_490,
            federal: [57_375, 114_750, 177_882, 253_414],
            federal_lowest: 1450,
            basic: [16_129, 14_538],
            age: [9_028, 45_522],
            employment: 1_471,
            oas_threshold: 93_454,
            bc: [49_279, 98_560, 113_158, 137_407, 186_306, 259_829],
            bc_lowest: 506,
            bc_basic: 12_932,
            bc_age: [5_799, 43_169],
            bc_reduction: [562, 25_020],
            pensionable: [71_300, 81_200],
            base: 495,
            insurable: 65_700,
            ei: 164,
        })
    } else if year <= 2026 {
        canada_rates(&Canada {
            rrsp_limit: 33_810,
            federal: [58_523, 117_045, 181_440, 258_482],
            federal_lowest: 1400,
            basic: [16_452, 14_829],
            age: [9_208, 46_432],
            employment: 1_501,
            oas_threshold: 95_323,
            bc: [50_363, 100_728, 115_648, 140_430, 190_405, 265_545],
            bc_lowest: 560,
            bc_basic: 13_216,
            bc_age: [5_927, 44_119],
            bc_reduction: [690, 25_570],
            pensionable: [74_600, 85_000],
            base: 495,
            insurable: 68_900,
            ei: 163,
        })
    } else {
        canada_rates(&Canada {
            rrsp_limit: 35_390,
            federal: [60_044, 120_088, 186_157, 265_203],
            federal_lowest: 1400,
            basic: [16_879, 15_214],
            age: [9_448, 47_639],
            employment: 1_540,
            oas_threshold: 97_801,
            bc: [50_363, 100_728, 115_648, 140_430, 190_405, 265_545],
            bc_lowest: 560,
            bc_basic: 13_216,
            bc_age: [5_927, 44_119],
            bc_reduction: [690, 25_570],
            pensionable: [76_700, 87_400],
            base: 475,
            insurable: 70_800,
            ei: 164,
        })
    }
}

/// Cents.
fn dollars(n: u128) -> u128 {
    n * 100
}

/// Hundredths of a percent, in millionths.
fn rate(n: u128) -> u128 {
    n * 100
}

fn band(from: u128, to: u128, percent: u128) -> Band {
    Band {
        width: dollars(to - from),
        rate: rate(percent),
    }
}

/// Seven rates, by where the bands of the first six end.
fn seven(ends: &[u128; 6], rates: [u128; 7]) -> Schedule {
    let mut bands = Vec::new();
    bands.push(band(0, ends[0], rates[0]));
    bands.push(band(ends[0], ends[1], rates[1]));
    bands.push(band(ends[1], ends[2], rates[2]));
    bands.push(band(ends[2], ends[3], rates[3]));
    bands.push(band(ends[3], ends[4], rates[4]));
    bands.push(band(ends[4], ends[5], rates[5]));
    Schedule {
        bands,
        top: rate(rates[6]),
    }
}

/// § 1(j)(2).
fn ordinary(ends: &[u128; 6]) -> Schedule {
    seven(ends, [1000, 1200, 2200, 2400, 3200, 3500, 3700])
}

/// § 1(h)(1).
fn capital_gains(ends: &[u128; 2]) -> Schedule {
    let mut bands = Vec::new();
    bands.push(band(0, ends[0], 0));
    bands.push(band(ends[0], ends[1], 1500));
    Schedule {
        bands,
        top: rate(2000),
    }
}

/// § 55(b)(1)(A).
fn minimum(end: u128) -> Schedule {
    let mut bands = Vec::new();
    bands.push(band(0, end, 2600));
    Schedule {
        bands,
        top: rate(2800),
    }
}

fn amounts(x: &[u128; 3]) -> PerFiling<u128> {
    PerFiling {
        joint: dollars(x[0]),
        separate: dollars(x[1]),
        other: dollars(x[2]),
    }
}

fn exemption(y: &Us, i: usize) -> Exemption {
    Exemption {
        amount: dollars(y.exemption[i]),
        phase_out_from: dollars(y.phase_out_from[i]),
    }
}

fn us_figures(y: &Us) -> Figures {
    Figures {
        ordinary: PerFiling {
            joint: ordinary(&y.ordinary[0]),
            separate: ordinary(&y.ordinary[1]),
            other: ordinary(&y.ordinary[2]),
        },
        capital_gains: PerFiling {
            joint: capital_gains(&y.gains[0]),
            separate: capital_gains(&y.gains[1]),
            other: capital_gains(&y.gains[2]),
        },
        basic_deduction: amounts(&y.basic),
        aged_deduction: amounts(&y.aged),
        // § 151(d)(5)(C)(i).
        senior: dollars(6_000),
        exemption: PerFiling {
            joint: exemption(y, 0),
            separate: exemption(y, 1),
            other: exemption(y, 2),
        },
        phase_out: rate(y.phase_out),
        minimum: PerFiling {
            joint: minimum(y.minimum[0]),
            separate: minimum(y.minimum[1]),
            other: minimum(y.minimum[2]),
        },
    }
}

fn tapered(from: &[u128; 2], percent: u128) -> Tapered {
    Tapered {
        amount: dollars(from[0]),
        start: dollars(from[1]),
        rate: rate(percent),
    }
}

fn five(ends: &[u128; 4], lowest: u128) -> Schedule {
    let mut bands = Vec::new();
    bands.push(band(0, ends[0], lowest));
    bands.push(band(ends[0], ends[1], 2050));
    bands.push(band(ends[1], ends[2], 2600));
    bands.push(band(ends[2], ends[3], 2900));
    Schedule {
        bands,
        top: rate(3300),
    }
}

fn canada_rates(y: &Canada) -> Rates {
    Rates {
        rrsp_limit: dollars(y.rrsp_limit),
        federal: Part {
            // s. 117(2).
            schedule: five(&y.federal, y.federal_lowest),
            // s. 118(1.1): it falls across the fourth band.
            basic: dollars(y.basic[0]),
            basic_cut: dollars(y.basic[0] - y.basic[1]),
            basic_from: dollars(y.federal[2]),
            basic_width: dollars(y.federal[3] - y.federal[2]),
            // s. 118(2), (3), (10).
            age: tapered(&y.age, 1500),
            pension: dollars(2_000),
            employment: dollars(y.employment),
            reduction: tapered(&[0, 0], 0),
            // s. 121.
            other_credit: Fraction { num: 9, den: 13 },
            eligible_credit: Fraction { num: 6, den: 11 },
            // s. 118.1(3).
            gift_rate: rate(2900),
            gift_first: dollars(200),
        },
        province: Part {
            // BC ITA s. 4.1(1).
            schedule: seven(&y.bc, [y.bc_lowest, 770, 1050, 1229, 1470, 1680, 2050]),
            basic: dollars(y.bc_basic),
            basic_cut: 0,
            basic_from: 0,
            basic_width: 0,
            // ss. 4.31, 4.32, 4.301.
            age: tapered(&y.bc_age, 1500),
            pension: dollars(1_000),
            employment: 0,
            reduction: tapered(&y.bc_reduction, 356),
            // ss. 4.69, 4.4.
            other_credit: Fraction { num: 15, den: 100 },
            eligible_credit: Fraction {
                num: 828,
                den: 1900,
            },
            gift_rate: rate(1680),
            gift_first: dollars(200),
        },
        // CPP ss. 18, 18.1, 20 and Schedules 1 and 2; EIA s. 4.
        payroll: Payroll {
            exemption: dollars(3_500),
            contributory: dollars(y.pensionable[0] - 3_500),
            additional: dollars(y.pensionable[1] - y.pensionable[0]),
            insurable: dollars(y.insurable),
            base: rate(y.base),
            first: rate(100),
            second: rate(400),
            ei: rate(y.ei),
        },
        oas_threshold: dollars(y.oas_threshold),
        // s. 127.53(1)(a).
        minimum_exemption: dollars(y.federal[2]),
        // s. 156.1(1).
        instalment_threshold: dollars(3_000),
    }
}
