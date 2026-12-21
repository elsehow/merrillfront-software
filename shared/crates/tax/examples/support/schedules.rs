//! Export the assessment's nominal figures in cents and marginal rates.
//! The law definitions, proofs and worked examples live in Lean.

use rust_decimal::Decimal;
use std::fmt::Write;
use tax::engine::figures;
use tax::numeraire::TableIndices;
use taxes::canada::{Fraction, Part, Tapered};
use taxes::schedule::Schedule;
use taxes::us::PerFiling;

fn pct(rate: u128, unit: u128) -> String {
    assert_eq!(rate % unit, 0, "rate needs a finer unit than Lean's pct");
    format!("pct {}", rate / unit)
}

fn schedule(s: &Schedule, unit: u128, threshold: impl Fn(u128) -> String) -> String {
    let mut at = 0;
    let mut out = String::from("  ⟨[");
    for (i, band) in s.bands.iter().enumerate() {
        let next = at + band.width;
        if i > 0 {
            out.push_str(",\n    ");
        }
        let width = if at == 0 {
            threshold(next)
        } else {
            format!("{} - {}", threshold(next), threshold(at))
        };
        write!(out, "⟨{width}, {}⟩", pct(band.rate, unit)).unwrap();
        at = next;
    }
    writeln!(out, "], {}⟩", pct(s.top, unit)).unwrap();
    out
}

fn tapered(t: Tapered) -> String {
    format!("⟨{}, {}, {}⟩", t.amount, t.start, pct(t.rate, 100))
}

fn fraction(f: Fraction) -> String {
    format!("⟨{}, {}, by decide⟩", f.num, f.den)
}

/// A part's gift fields: its figures, or the given parameters where the
/// year leaves them unstated.
fn canadian_part(
    out: &mut String,
    name: &str,
    p: &Part,
    basic_from: &str,
    basic_width: &str,
    gifts_unstated: bool,
) {
    if gifts_unstated {
        writeln!(
            out,
            "def {name} (giftRate : Rate) (giftFirst : ℕ) : Part where\n  schedule := {name}Schedule"
        )
        .unwrap();
    } else {
        writeln!(out, "def {name} : Part where\n  schedule := {name}Schedule").unwrap();
    }
    writeln!(out, "  basic := {}\n  basicCut := {}", p.basic, p.basic_cut).unwrap();
    writeln!(
        out,
        "  basicFrom := {basic_from}\n  basicWidth := {basic_width}"
    )
    .unwrap();
    writeln!(
        out,
        "  age := {}\n  pension := {}",
        tapered(p.age),
        p.pension
    )
    .unwrap();
    writeln!(
        out,
        "  employment := {}\n  reduction := {}",
        p.employment,
        tapered(p.reduction)
    )
    .unwrap();
    writeln!(out, "  otherCredit := {}", fraction(p.other_credit)).unwrap();
    writeln!(out, "  eligibleCredit := {}", fraction(p.eligible_credit)).unwrap();
    if gifts_unstated {
        out.push_str("  giftRate := giftRate\n  giftFirst := giftFirst\n\n");
    } else {
        writeln!(
            out,
            "  giftRate := {}\n  giftFirst := {}\n",
            pct(p.gift_rate, 100),
            p.gift_first
        )
        .unwrap();
    }
}

pub fn canada() -> String {
    let y = figures::canada_rates(TableIndices::BASE, Decimal::ONE).unwrap();
    let mut out = String::from("-- Begin figures from data/tax/{ca,bc}/brackets_2026.yaml\n");
    let from = y.federal.basic_from;
    let to = from + y.federal.basic_width;
    assert_eq!(from, y.minimum_exemption);
    writeln!(
        out,
        "def federal29From : ℕ := {from}\ndef federal33From : ℕ := {to}\n"
    )
    .unwrap();
    out.push_str("def federal2026Schedule : Schedule :=\n");
    out.push_str(&schedule(&y.federal.schedule, 100, |n| match n {
        n if n == from => "federal29From".into(),
        n if n == to => "federal33From".into(),
        n => n.to_string(),
    }));
    out.push('\n');
    canadian_part(
        &mut out,
        "federal2026",
        &y.federal,
        "federal29From",
        "federal33From - federal29From",
        false,
    );
    out.push_str("def bc2026Schedule : Schedule :=\n");
    out.push_str(&schedule(&y.province.schedule, 100, |n| n.to_string()));
    out.push('\n');
    canadian_part(
        &mut out,
        "bc2026",
        &y.province,
        &y.province.basic_from.to_string(),
        &y.province.basic_width.to_string(),
        false,
    );
    writeln!(
        out,
        "def rates2026 : Rates where\n  rrspLimit := {}\n  federal := federal2026\n  province := bc2026\n  payroll := payroll2026\n  oasThreshold := {}\n  minimumExemption := federal29From\n  instalmentThreshold := {}",
        y.rrsp_limit, y.oas_threshold, y.instalment_threshold,
    ).unwrap();
    out.push_str("-- End Canadian figures\n");
    out
}

/// The block for an earlier vendored year, whose figures stand alone: what
/// its tables leave unstated is a parameter of the definitions that hold it.
pub fn canada_of(year: i32) -> String {
    assert!(year < figures::YEAR, "the newest year's block is `canada`");
    let (y, unstated) = figures::canada_stated(year, TableIndices::BASE, Decimal::ONE).unwrap();
    let mut out = format!("-- Begin figures from data/tax/{{ca,bc}}/brackets_{year}.yaml\n");
    let from = y.federal.basic_from;
    let to = from + y.federal.basic_width;
    assert_eq!(from, y.minimum_exemption);
    writeln!(out, "def federal{year}Schedule : Schedule :=").unwrap();
    out.push_str(&schedule(&y.federal.schedule, 100, |n| n.to_string()));
    out.push('\n');
    // An earlier year so far leaves only the federal gift credit unstated.
    assert_ne!(y.province.gift_rate, 0, "BC's gift credit is stated");
    let federal_gifts = unstated.gifts;
    canadian_part(
        &mut out,
        &format!("federal{year}"),
        &y.federal,
        &from.to_string(),
        &format!("{to} - {from}"),
        federal_gifts,
    );
    writeln!(out, "def bc{year}Schedule : Schedule :=").unwrap();
    out.push_str(&schedule(&y.province.schedule, 100, |n| n.to_string()));
    out.push('\n');
    canadian_part(
        &mut out,
        &format!("bc{year}"),
        &y.province,
        &y.province.basic_from.to_string(),
        &y.province.basic_width.to_string(),
        false,
    );
    let mut params = Vec::new();
    let mut nat = |unstated: bool, name: &str, value: u128| {
        if unstated {
            params.push(name.to_string());
            name.to_string()
        } else {
            value.to_string()
        }
    };
    let rrsp = nat(unstated.rrsp_limit, "rrspLimit", y.rrsp_limit);
    let instalment = nat(
        unstated.instalment_threshold,
        "instalmentThreshold",
        y.instalment_threshold,
    );
    let federal = if federal_gifts {
        params.push("giftFirst".into());
        format!("federal{year} giftRate giftFirst")
    } else {
        format!("federal{year}")
    };
    let mut signature = String::new();
    if !params.is_empty() {
        write!(signature, " ({} : ℕ)", params.join(" ")).unwrap();
    }
    if federal_gifts {
        signature.push_str(" (giftRate : Rate)");
    }
    let payroll = if unstated.cpp_enhancement {
        signature.push_str(" (payroll : Payroll)");
        "payroll".to_string()
    } else {
        format!("payroll{year}")
    };
    writeln!(
        out,
        "def rates{year}{signature} : Rates where\n  rrspLimit := {rrsp}\n  federal := {federal}\n  province := bc{year}\n  payroll := {payroll}\n  oasThreshold := {}\n  minimumExemption := {from}\n  instalmentThreshold := {instalment}",
        y.oas_threshold,
    )
    .unwrap();
    out.push_str("-- End Canadian figures\n");
    out
}

fn per_filing<T>(
    out: &mut String,
    field: &str,
    values: &PerFiling<T>,
    render: impl Fn(&T) -> String,
) {
    writeln!(out, "  {field}").unwrap();
    for (filing, value) in [
        ("joint", &values.joint),
        ("separate", &values.separate),
        ("other", &values.other),
    ] {
        writeln!(out, "    | .{filing} => {}", render(value)).unwrap();
    }
}

pub fn us() -> String {
    us_block(figures::YEAR)
}

/// The block for an earlier vendored year (`us`), its unstated retirement
/// limits a parameter of its rates.
pub fn us_of(year: i32) -> String {
    assert!(year < figures::YEAR, "the newest year's block is `us`");
    us_block(year)
}

fn us_block(year: i32) -> String {
    let newest = year == figures::YEAR;
    let (y, limits_unstated) = figures::us_stated(year, Decimal::ONE).unwrap();
    assert!(
        !(newest && limits_unstated),
        "the newest year states its limits"
    );
    let mut out = format!("-- Begin figures from data/tax/us/brackets*_{year}.yaml\n");
    for (name, s) in [
        ("joint", &y.ordinary.joint),
        ("separate", &y.ordinary.separate),
        ("single", &y.ordinary.other),
    ] {
        writeln!(out, "def {name}{year} : Schedule :=").unwrap();
        out.push_str(&schedule(s, 10_000, |n| n.to_string()));
        out.push('\n');
    }
    if newest {
        writeln!(
            out,
            "def lower{year} : List Band := single{year}.bands.take 5\n"
        )
        .unwrap();
    }
    if limits_unstated {
        writeln!(out, "def rates{year} (limits : Limits) : Rates where").unwrap();
    } else {
        writeln!(out, "def rates{year} : Rates where").unwrap();
    }
    writeln!(
        out,
        "  ordinary | .joint => joint{year} | .separate => separate{year} | .other => single{year}"
    )
    .unwrap();
    per_filing(&mut out, "capitalGains", &y.capital_gains, |s| {
        let [zero, fifteen] = &s.bands[..] else {
            panic!("expected the two finite IRC §1(h) bands");
        };
        assert_eq!((zero.rate, fifteen.rate, s.top), (0, 150_000, 200_000));
        format!(
            "capitalGainRates {} ({} - {})",
            zero.width,
            zero.width + fifteen.width,
            zero.width
        )
    });
    out.push_str("  rising f := by cases f <;> exact capitalGainRates_rising _ _\n");
    per_filing(
        &mut out,
        "basicDeduction",
        &y.basic_deduction,
        u128::to_string,
    );
    per_filing(
        &mut out,
        "agedDeduction",
        &y.aged_deduction,
        u128::to_string,
    );
    writeln!(out, "  senior := {}", y.senior).unwrap();
    per_filing(&mut out, "exemption", &y.exemption, |e| {
        format!("⟨{}, {}⟩", e.amount, e.phase_out_from)
    });
    writeln!(out, "  phaseOut := {}", pct(y.phase_out, 10_000)).unwrap();
    per_filing(&mut out, "minimum", &y.minimum, |s| {
        let [band] = &s.bands[..] else {
            panic!("expected one finite IRC §55(b)(1)(A) band");
        };
        assert_eq!((band.rate, s.top), (260_000, 280_000));
        format!("minimumRates {}", band.width)
    });
    if limits_unstated {
        out.push_str("  limits := limits\n");
    } else {
        let l = y.limits;
        writeln!(
            out,
            "  limits := ⟨{}, {}, {}, {}, {}, {}⟩",
            l.deferral, l.catch_up, l.catch_up_at60, l.roth_catch_up, l.ira, l.ira_catch_up,
        )
        .unwrap();
    }
    if newest {
        writeln!(
            out,
            "\ndef seniorThrough : ℕ := {}",
            figures::senior_deduction_through().unwrap(),
        )
        .unwrap();
    }
    out.push_str("-- End US figures\n");
    out
}
