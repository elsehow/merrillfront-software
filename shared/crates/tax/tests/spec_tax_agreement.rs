//! Do the schedules production ships meet the claims proved in `shared/spec`?
//!
//! `shared/spec/Merrillfront/Law/Schedule.lean` proves three things about every
//! schedule it can write down: tax on no income is zero, more income never
//! means less tax, and a raise never adds more tax than the raise. It can
//! write down only schedules whose thresholds rise and whose rates are from 0
//! to 100%. Its tax is exact, rounded down to a cent once, at the end.
//!
//! This test checks that the 2026 US schedules the engine is built from
//! (`tax::engine::figures`) are the specification's `US.rates2026`
//! (`Law/US/Rates.lean`, from Rev. Proc. 2025-32), threshold by threshold.
//! The specification's tax is not extracted to Rust: `Schedule` below is a
//! transcription of `Schedule.tax`, checked only by this comparison.
//!
//! Production's schedule type refuses a schedule the specification cannot
//! write down, whether it is built or read. Each such schedule has its own
//! test at the end.

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;
use tax::brackets::parse_bracket_sequence;
use tax::engine::figures;

const YEAR: i32 = 2026;

// --- The specification ------------------------------------------------------

/// The specification's `Schedule`: bands from the bottom up, each its width in
/// cents and its rate in millionths, then the rate on everything above.
#[derive(Debug, Clone)]
struct Schedule {
    bands: Vec<(u64, u64)>,
    top: u64,
}

impl Schedule {
    /// `Schedule.owed`: tax in millionths of a cent, exactly.
    fn owed(bands: &[(u64, u64)], top: u64, income: u64) -> u128 {
        match bands.split_first() {
            None => u128::from(top) * u128::from(income),
            Some((&(width, rate), above)) => {
                u128::from(rate) * u128::from(income.min(width))
                    + Self::owed(above, top, income.saturating_sub(width))
            }
        }
    }

    /// `Schedule.tax`: rounded down to a whole cent.
    fn tax(&self, income: u64) -> u64 {
        u64::try_from(Self::owed(&self.bands, self.top, income) / 1_000_000).expect("fits")
    }
}

// --- The US's 2026 rates ----------------------------------------------------

/// A rate of `percent` percent, in millionths, as the specification's `pct`.
fn pct(percent: u64) -> u64 {
    percent * 10_000
}

/// `US.rates2026` (`shared/spec/Merrillfront/Law/US/Rates.lean`), from Rev.
/// Proc. 2025-32, §4.01 and §4.03, transcribed band by band: §1(j)(2)'s
/// schedule for a joint return, a separate one and an unmarried individual,
/// and §1(h)'s on adjusted net capital gain.
fn spec_rates_2026() -> [(&'static str, Schedule, Schedule); 3] {
    let lower = [
        (1_240_000, pct(10)),
        (5_040_000 - 1_240_000, pct(12)),
        (10_570_000 - 5_040_000, pct(22)),
        (20_177_500 - 10_570_000, pct(24)),
        (25_622_500 - 20_177_500, pct(32)),
    ];
    let with = |top_band: (u64, u64)| Schedule {
        bands: lower.iter().copied().chain([top_band]).collect(),
        top: pct(37),
    };
    let gains = |zero_top: u64, fifteen_width: u64| Schedule {
        bands: vec![(zero_top, 0), (fifteen_width, pct(15))],
        top: pct(20),
    };
    [
        (
            "joint",
            Schedule {
                bands: vec![
                    (2_480_000, pct(10)),
                    (10_080_000 - 2_480_000, pct(12)),
                    (21_140_000 - 10_080_000, pct(22)),
                    (40_355_000 - 21_140_000, pct(24)),
                    (51_245_000 - 40_355_000, pct(32)),
                    (76_870_000 - 51_245_000, pct(35)),
                ],
                top: pct(37),
            },
            gains(9_890_000, 61_370_000 - 9_890_000),
        ),
        (
            "separate",
            with((38_435_000 - 25_622_500, pct(35))),
            gains(4_945_000, 30_685_000 - 4_945_000),
        ),
        (
            "other",
            with((64_060_000 - 25_622_500, pct(35))),
            gains(4_945_000, 54_550_000 - 4_945_000),
        ),
    ]
}

/// A schedule's thresholds from the bottom up: the income in cents where each
/// rate starts, and the rate in millionths.
fn thresholds(schedule: &Schedule) -> Vec<(u64, u64)> {
    let mut start = 0;
    let mut out = Vec::new();
    for &(width, rate) in &schedule.bands {
        out.push((start, rate));
        start += width;
    }
    out.push((start, schedule.top));
    out
}

/// The engine's 2026 US schedules are the specification's `US.rates2026`,
/// threshold by threshold: ordinary income and long-term gains for a joint
/// return, a return filed separately and an unmarried individual.
#[test]
fn production_2026_us_schedules_are_the_specifications() {
    let spec = spec_rates_2026();
    let of = |name: &str| {
        spec.iter()
            .find(|(filing, _, _)| *filing == name)
            .expect("a specification filing")
    };
    let figures = figures::us_figures(figures::YEAR, Decimal::ONE).unwrap();
    let shipped = |s: &taxes::schedule::Schedule| Schedule {
        bands: s
            .bands
            .iter()
            .map(|b| {
                (
                    u64::try_from(b.width).unwrap(),
                    u64::try_from(b.rate).unwrap(),
                )
            })
            .collect(),
        top: u64::try_from(s.top).unwrap(),
    };
    for (spec_filing, ordinary, gains) in [
        (
            "joint",
            &figures.ordinary.joint,
            &figures.capital_gains.joint,
        ),
        (
            "separate",
            &figures.ordinary.separate,
            &figures.capital_gains.separate,
        ),
        (
            "other",
            &figures.ordinary.other,
            &figures.capital_gains.other,
        ),
    ] {
        let (_, spec_ordinary, spec_gains) = of(spec_filing);
        assert_eq!(
            thresholds(&shipped(ordinary)),
            thresholds(spec_ordinary),
            "{spec_filing} ordinary"
        );
        assert_eq!(
            thresholds(&shipped(gains)),
            thresholds(spec_gains),
            "{spec_filing} long-term gains"
        );
    }
    // The specification's own checks on its tables, Rev. Proc. 2025-32's tax at
    // each threshold, hold in the transcription.
    let (_, joint, _) = of("joint");
    assert_eq!(joint.tax(76_870_000), 20_658_350);
    let (_, single, _) = of("other");
    assert_eq!(single.tax(64_060_000), 19_297_925);
    let (_, separate, _) = of("separate");
    assert_eq!(separate.tax(38_435_000), 10_329_175);
}

// --- Schedules the specification cannot write down --------------------------

/// Brackets as `(threshold, rate)`, from YAML text.
fn pairs_of(yaml: &str) -> Vec<(Decimal, Decimal)> {
    let doc: serde_yaml::Value = serde_yaml::from_str(yaml).unwrap();
    doc["brackets"]
        .as_sequence()
        .unwrap()
        .iter()
        .map(|b| {
            (
                Decimal::from(b["threshold"].as_i64().unwrap()),
                // As production reads a rate.
                <Decimal as rust_decimal::prelude::FromPrimitive>::from_f64(
                    b["marginal_rate"].as_f64().unwrap(),
                )
                .unwrap(),
            )
        })
        .collect()
}

/// Production refuses brackets the specification's schedule cannot hold:
/// read from YAML, built directly or read from JSON.
fn assert_refused(yaml: &str) {
    let doc: serde_yaml::Value = serde_yaml::from_str(yaml).unwrap();
    assert!(
        parse_bracket_sequence::<USD>(&doc, YEAR).is_err(),
        "read from YAML"
    );
    let pairs = pairs_of(yaml);
    let brackets: Vec<tax::Bracket<USD>> = pairs
        .iter()
        .map(|&(threshold, rate)| tax::Bracket {
            threshold: Currency::new(threshold),
            marginal_rate: domain::rate::TaxRate::new(rate),
        })
        .collect();
    assert!(
        tax::BracketTable::new(YEAR, brackets.clone()).is_err(),
        "built"
    );
    let json = serde_json::json!({ "base_year": YEAR, "brackets": brackets });
    assert!(
        serde_json::from_value::<tax::BracketTable<USD>>(json).is_err(),
        "read from JSON"
    );
}

/// Thresholds out of order: $0, $30,000, $20,000 at 10%, 50% and 20%. Taxed
/// as written, tax would fall from $2,000 at $20,000 to nothing at $30,000.
#[test]
fn production_refuses_thresholds_out_of_order() {
    assert_refused(
        "brackets:\n\
         - {threshold: 0, marginal_rate: 0.10}\n\
         - {threshold: 30000, marginal_rate: 0.50}\n\
         - {threshold: 20000, marginal_rate: 0.20}\n",
    );
}

/// A negative rate: tax would fall as income rose, and be negative.
#[test]
fn production_refuses_a_negative_rate() {
    assert_refused("brackets:\n- {threshold: 0, marginal_rate: -0.10}\n");
}

/// A rate of 150%: an extra dollar above $10,000 would cost $1.50.
#[test]
fn production_refuses_a_rate_over_one_hundred_percent() {
    assert_refused(
        "brackets:\n\
         - {threshold: 0, marginal_rate: 0.10}\n\
         - {threshold: 10000, marginal_rate: 1.5}\n",
    );
}

/// A threshold below zero: $100 would be owed on no income at all.
#[test]
fn production_refuses_a_negative_threshold() {
    assert_refused("brackets:\n- {threshold: -1000, marginal_rate: 0.10}\n");
}

/// Two brackets at one threshold. The specification can write this down, as
/// a band of no width, and it taxes nothing differently. Production asks for
/// each threshold to be above the one before.
#[test]
fn production_refuses_two_brackets_at_one_threshold() {
    assert_refused(
        "brackets:\n\
         - {threshold: 0, marginal_rate: 0.10}\n\
         - {threshold: 10000, marginal_rate: 0.20}\n\
         - {threshold: 10000, marginal_rate: 0.30}\n",
    );
}

/// The edges the specification allows are accepted: rates of 0 and 100%,
/// income untaxed below a first threshold above zero, and no brackets.
#[test]
fn production_accepts_rates_of_nothing_and_everything() {
    let table = |yaml: &str| {
        let doc: serde_yaml::Value = serde_yaml::from_str(yaml).unwrap();
        parse_bracket_sequence::<USD>(&doc, YEAR).expect("well formed")
    };
    let edges = table(
        "brackets:\n\
         - {threshold: 1000, marginal_rate: 0.0}\n\
         - {threshold: 2000, marginal_rate: 1.0}\n",
    );
    let brackets: Vec<_> = edges
        .brackets()
        .iter()
        .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
        .collect();
    assert_eq!(
        brackets,
        [
            (Decimal::from(1_000), Decimal::ZERO),
            (Decimal::from(2_000), Decimal::ONE)
        ]
    );
    assert!(table("brackets: []\n").brackets().is_empty());
}
