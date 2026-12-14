//! `tax::bridge`'s graph of a year, which the broker's optimizer searches
//! over, checked against the proved engine (`tax::engine::trial`) on
//! invented households: where they agree, and by how much and which way they
//! depart where the graph leaves out what the engine reads.
//!
//! The graph is an approximation used only for search. Every figure the
//! planner reports comes from the engine; these checks say how far the
//! search's picture of a year can be from it.
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use std::str::FromStr;
use tax::bridge::{Request, compile};
use tax::engine::trial::{Trial, TrialPerson, TrialYear, trial};
use tax::income::{CaPolicy, UsPolicy};
use tax::us::federal::FilingStatus;

use cashflow::TaxFacet::{self, *};
use domain::time::Date;

fn d(s: &str) -> Decimal {
    Decimal::from_str(s).unwrap()
}

/// The graph's year for a joint return in the US and one person's return in
/// Canada, both in one currency.
fn graph(inputs: &[(&str, Decimal)]) -> BTreeMap<String, Decimal> {
    let program = compile(Request::Annual {
        us: UsPolicy::load(FilingStatus::MarriedJoint, 2026).unwrap(),
        ca: CaPolicy::load(2026).unwrap(),
    })
    .unwrap()
    .program;
    let mut all: BTreeMap<String, Decimal> = [
        "salary",
        "distributions",
        "qualified",
        "st",
        "lt",
        "ca_ordinary",
        "ca_gain",
        "ca_bank",
    ]
    .into_iter()
    .map(|k| (k.to_string(), Decimal::ZERO))
    .collect();
    for (k, v) in inputs {
        all.insert(k.to_string(), *v);
    }
    program.evaluate(&all).unwrap()
}

/// An invented couple, both 46 at the end of 2026, the first holding
/// everything, at one US dollar to the Canadian dollar.
fn engine(us: &[(TaxFacet, Decimal)], canada: &[(TaxFacet, Decimal)], bank: Decimal) -> TrialYear {
    let born = Date::from_ymd(1980, 1, 1).unwrap();
    trial(&Trial {
        year: 2026,
        usd_per_cad: Decimal::ONE,
        joint: true,
        people: vec![
            TrialPerson {
                born,
                us: us.to_vec(),
                canada: canada.to_vec(),
                canada_losses: bank,
            },
            TrialPerson {
                born,
                us: vec![],
                canada: vec![],
                canada_losses: Decimal::ZERO,
            },
        ],
        us_losses: (Decimal::ZERO, Decimal::ZERO),
    })
    .unwrap()
}

/// The US before credits: wages, a US fund's dividends and long-term gains
/// and losses, on a joint return under 65 with no minimum tax. The graph and
/// the engine agree to the cent's rounding of each bracket.
#[test]
fn us_long_term_gains_agree_to_rounding() {
    for lt in ["-50000", "-2000", "0", "10000", "100000", "400000"] {
        let lt = d(lt);
        let g = graph(&[
            ("salary", d("120000")),
            ("distributions", d("7000")),
            ("qualified", d("5000")),
            ("lt", lt),
        ]);
        let e = engine(
            &[
                (EmploymentSalary, d("120000")),
                (OrdinaryDividendUS, d("2000")),
                (QualifiedDividendUS, d("5000")),
                (RealizedLTCGUS, lt),
            ],
            &[],
            Decimal::ZERO,
        );
        assert!(
            (g["us_tax"] - e.us_before_credits).abs() <= d("1.00"),
            "{lt}: graph {} engine {}",
            g["us_tax"],
            e.us_before_credits
        );
        assert!((g["niit"] - e.us_niit).abs() <= d("0.50"), "{lt}");
        let carried = g["carryforward_st"] + g["carryforward_lt"];
        assert!(
            (carried - e.us_losses.0 - e.us_losses.1).abs() <= d("0.01"),
            "{lt}"
        );
    }
}

/// §1222 short-term gains are taxed at ordinary rates in both paths.
#[test]
fn us_short_term_gains_agree_to_rounding() {
    for st in ["10000", "100000"] {
        let st = d(st);
        let g = graph(&[("salary", d("120000")), ("st", st)]);
        let e = engine(
            &[(EmploymentSalary, d("120000")), (RealizedSTCGUS, st)],
            &[],
            Decimal::ZERO,
        );
        let gap = g["us_tax"] - e.us_before_credits;
        assert!(gap.abs() <= d("0.01"), "{st}: {gap}");
    }
}

/// Canada before credits: interest and capital gains, with and without a
/// net capital loss carried in, for a person under 65 whose income is above
/// BC's tax reduction. The graph and the engine agree to rounding.
#[test]
fn canada_gains_agree_to_rounding_above_the_bc_reduction() {
    for (gain, bank) in [
        ("-20000", "0"),
        ("0", "0"),
        ("40000", "0"),
        ("40000", "30000"),
        ("200000", "0"),
    ] {
        let (gain, bank) = (d(gain), d(bank));
        let g = graph(&[
            ("ca_ordinary", d("100000")),
            ("ca_gain", gain),
            ("ca_bank", bank),
        ]);
        let e = engine(
            &[],
            &[(OrdinaryInterest, d("100000")), (RealizedGainCA, gain)],
            bank,
        );
        assert!(
            (g["ca_tax_cad"] - e.canada[0].before_credits).abs() <= d("1.00"),
            "{gain} {bank}: graph {} engine {}",
            g["ca_tax_cad"],
            e.canada[0].before_credits
        );
        assert!((g["ca_bank"] - e.canada[0].losses).abs() <= d("0.01"));
    }
}

/// Wages in Canada: the engine credits CPP and EI (s. 118.7) and the
/// employment amount (s. 118(10)) and deducts the enhanced CPP (s. 60(e)),
/// which the graph leaves out. So the graph's Canadian tax on C$100,000 of
/// wages is about C$1,400 higher, and a C$40,000 gain's increment, which the
/// deduction moves down the schedule, about C$114 (0.3% of the gain) higher.
#[test]
fn canadian_wages_raise_the_graphs_level_and_a_sales_increment_a_little() {
    let tax = |gain: Decimal| {
        let g = graph(&[("ca_ordinary", d("100000")), ("ca_gain", gain)]);
        let e = engine(
            &[],
            &[(EmploymentSalary, d("100000")), (RealizedGainCA, gain)],
            Decimal::ZERO,
        );
        (g["ca_tax_cad"], e.canada[0].before_credits)
    };
    let (g0, e0) = tax(Decimal::ZERO);
    let (g1, e1) = tax(d("40000"));
    assert!(g0 - e0 > d("1000") && g0 - e0 < d("2000"), "{g0} {e0}");
    let gap = (g1 - g0) - (e1 - e0);
    assert!(
        gap > Decimal::ZERO && gap <= d("40000") * d("0.005"),
        "{gap}"
    );
}
