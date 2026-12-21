//! Returns for tax year 2025, assessed on that year's own tables and worked
//! by hand from the 2025 forms: the Form 1040 instructions' Tax Computation
//! Worksheet and Qualified Dividends and Capital Gain Tax Worksheet, the Form
//! 6251 instructions, and the CRA's 2025 return for British Columbia (5010-R)
//! with its Federal Worksheet (5000-D1), Form BC428 and its worksheet. Every
//! income is invented.
//!
//! The Tax Table applies below $100,000 of taxable income; each US return
//! here stays at or above it, where the Tax Computation Worksheet is the
//! exact schedule the engine applies.

use rust_decimal::Decimal;
use serde_json::{Value, json};
use std::str::FromStr;
use tax::engine::EngineError;
use tax::engine::trial::{Trial, TrialError, TrialYear, trial_with_sales};

fn dec(s: &str) -> Decimal {
    Decimal::from_str(s).unwrap()
}

fn assess(request: Value) -> Result<TrialYear, TrialError> {
    let trial: Trial = serde_json::from_value(request).unwrap();
    trial_with_sales(&trial, &[]).map(|(year, _)| year)
}

fn person(born: &str, us: Value, canada: Value) -> Value {
    json!({"born": born, "us": us, "canada": canada})
}

fn household(joint: bool, people: Vec<Value>) -> Value {
    json!({"year": 2025, "usd_per_cad": "1", "joint": joint, "people": people})
}

/// A joint return under 65: wages of $150,000 and $60,000 and $2,500 of
/// interest. Form 1040 line 11, AGI, $212,500; line 12, the 2025 standard
/// deduction, $31,500 (What's New: "$31,500–Married filing jointly"); line
/// 15, $181,000. Tax Computation Worksheet, Section B, "At least $100,000 but
/// not over $206,700": $181,000 × 22% = $39,820 less $10,172.00 is $29,648.
/// Form 6251: line 4, $212,500 (line 1 plus line 2a's $31,500); line 5,
/// $137,000; line 6, $75,500 × 26% = $19,630, under the regular tax: no AMT.
#[test]
fn joint_wages_by_the_tax_computation_worksheet() {
    let got = assess(household(
        true,
        vec![
            person(
                "1975-03-01",
                json!([["EmploymentSalary", "150000"], ["OrdinaryInterest", "2500"]]),
                json!([]),
            ),
            person(
                "1977-09-30",
                json!([["EmploymentSalary", "60000"]]),
                json!([]),
            ),
        ],
    ))
    .unwrap();
    assert_eq!(got.us_regular, dec("29648"));
    assert_eq!(got.us_minimum, Decimal::ZERO);
    assert_eq!(got.us_niit, Decimal::ZERO);
}

/// A single return with $120,000 of wages and a $50,000 long-term gain:
/// line 15, $170,000 − $15,750 (What's New: "$15,750–Single") = $154,250.
/// Qualified Dividends and Capital Gain Tax Worksheet: line 4, $50,000; line
/// 5, $104,250; line 6, $48,350; lines 7 and 8, $48,350; line 9, nil (the 0%
/// band is filled by line 5); line 10, $50,000; line 12, $50,000; line 13,
/// $533,400; line 14, $154,250; line 15, $104,250; line 16, $50,000; line 17,
/// $50,000; line 18, 15%, $7,500; line 20, nil; line 22, the tax on
/// $104,250 (Section A, over $103,350: × 24% less $7,153.00), $17,867; line
/// 23, $25,367; line 24, the tax on $154,250, $29,867; line 25, $25,367. MAGI
/// is under $200,000: no NIIT. Form 6251 line 4 is $170,000, less $88,100:
/// line 6, $81,900, whose tentative tax is under $25,367.
#[test]
fn single_long_term_gain_by_the_capital_gain_worksheet() {
    let got = assess(household(
        false,
        vec![person(
            "1980-06-15",
            json!([["EmploymentSalary", "120000"], ["LTCG", "50000"]]),
            json!([]),
        )],
    ))
    .unwrap();
    assert_eq!(got.us_regular, dec("25367"));
    assert_eq!(got.us_minimum, Decimal::ZERO);
    assert_eq!(got.us_niit, Decimal::ZERO);
}

/// A joint return whose minimum tax binds: $300,000 of wages and a
/// $2,000,000 long-term gain. Line 11, $2,300,000; line 15, $2,268,500.
/// Qualified Dividends and Capital Gain Tax Worksheet: line 4, $2,000,000;
/// line 5, $268,500; line 6, $96,700; line 9, nil; line 10, $2,000,000; line
/// 13, $600,050; line 14, $600,050; line 16, $331,550; line 18, $49,732.50;
/// line 20, $1,668,450; line 21, $333,690; line 22, the tax on $268,500
/// (Section B: × 24% less $14,306.00), $50,134; line 23, $433,556.50; line
/// 24, the tax on $2,268,500 (× 37% less $75,937.50), $763,407.50; line 25,
/// $433,556.50.
///
/// Form 6251: line 4, $2,300,000. Exemption Worksheet: line 3, $1,252,700;
/// line 4, $1,047,300; line 5, "Multiply line 4 by 25% (0.25)", $261,825;
/// line 6, nil, the exemption being zero from $1,800,700. Part III: line 12,
/// $2,300,000; line 13, $2,000,000; line 17, $300,000; line 18, over
/// $239,100: × 28% less $4,782, $79,218; line 19, $96,700; line 20, the
/// worksheet's line 5, $268,500; line 21, nil; line 22, $2,000,000; line 25,
/// $600,050; line 27, $268,500; line 29, $331,550; line 30, $331,550; line
/// 31, $49,732.50; line 33, $1,668,450; line 34, $333,690; line 38,
/// $462,640.50; line 39, × 28% less $4,782, $639,218; line 40, $462,640.50.
/// Line 9, $462,640.50; line 10, the regular tax, $433,556.50; line 11, the
/// AMT, $29,084. The NIIT is 3.8% of the $2,000,000 gain, the lesser of it
/// and MAGI over $250,000: $76,000.
#[test]
fn joint_minimum_tax_by_form_6251() {
    let got = assess(household(
        true,
        vec![
            person(
                "1970-01-20",
                json!([["EmploymentSalary", "300000"], ["LTCG", "2000000"]]),
                json!([]),
            ),
            person("1972-05-05", json!([]), json!([])),
        ],
    ))
    .unwrap();
    assert_eq!(got.us_regular, dec("433556.50"));
    assert_eq!(got.us_minimum, dec("29084"));
    assert_eq!(got.us_niit, dec("76000"));
    assert_eq!(got.us_before_credits, dec("538640.50"));
}

/// A joint return of two people born before January 2, 1961, in 2025, the
/// first year of the enhanced deduction for seniors: $150,000 of interest,
/// not over the $150,000 of MAGI above which the $6,000 per person is
/// reduced. Standard deduction, $31,500 plus $1,600 for each spouse 65 or
/// older (the chart's $34,700 for both); the seniors' deduction, $12,000;
/// line 15, $103,300. Section B: × 22% less $10,172.00, $12,554. Form 6251
/// adds back both deductions (line 2a and the seniors' deduction): line 4,
/// $150,000; less $137,000, $13,000 × 26% = $3,380, under the regular tax.
#[test]
fn joint_seniors_take_the_2025_deduction() {
    let got = assess(household(
        true,
        vec![
            person(
                "1955-04-10",
                json!([["OrdinaryInterest", "100000"]]),
                json!([]),
            ),
            person(
                "1958-11-02",
                json!([["OrdinaryInterest", "50000"]]),
                json!([]),
            ),
        ],
    ))
    .unwrap();
    assert_eq!(got.us_regular, dec("12554"));
    assert_eq!(got.us_minimum, Decimal::ZERO);
}

/// A Canadian return for a British Columbian born in 1955: $3,000 of
/// wages, $20,000 of interest, $2,000 of eligible dividends and a $10,240
/// RRSP withdrawal.
///
/// T1 (5010-R): line 10100, $3,000; line 12000, 138% of $2,000, $2,760
/// (Federal Worksheet, line 12000); line 12100, $20,000; line 12900,
/// $10,240; line 15000, $36,000; no deduction (CPP is nil on wages under the
/// $3,500 basic exemption, so line 22215 is too); lines 23600 and 26000,
/// $36,000.
///
/// Federal tax, Part A: $36,000 × 14.5% = $5,220.00. Part B: line 30000,
/// $16,129; line 30100, $9,028 (net income under $45,522); line 31200, 1.64%
/// of $3,000, $49.20; line 31260, "whichever is less: $1,471 or line 1 plus
/// line 2", $1,471; line 33500, $26,677.20; line 114, × 14.5%; line 33800,
/// $3,868.194, $3,868.19 to the cent. Line 34990, the top-up tax credit,
/// (line 33800 − $8,319.38) × 3.45%, nil. Line 40425, 15.0198% of $2,760,
/// $414.55 to the cent. Line 42900, $937.26.
///
/// BC428: Part A, $36,000 × 5.06% = $1,821.60 (line 8). Part B: line 58040,
/// $12,932; line 58080, $5,799 (net income under $43,169); line 58300,
/// $49.20; line 58800, $18,780.20; × 5.06% (line 55), line 58840, $950.28 to
/// the cent. Part C: line 61520, 12% of $2,760 (Worksheet BC428), $331.20;
/// line 68, $540.12. The BC tax reduction (lines 73 to 79; net income under
/// $40,807): $562 less 3.56% of the $10,980 over $25,020, $390.89 to the
/// cent: $171.11. Line 80, $369.01. Neither minimum tax applies (T691 line
/// 94's $177,882 exemption).
///
/// Before credits, by the forms: $937.26 + $369.01 = $1,306.27. The forms
/// round each line to the cent; the engine takes the Acts' amounts exactly
/// and rounds once per part. Federally that gives the same $937.26
/// ($5,220 − $3,868.194 − 6/11 of the $760 gross-up, $414.5454..., is
/// $937.2605...), but in BC $1,821.60 − $950.27812 − $331.20 − $171.112 is
/// $369.00988, $369.00: a cent under the form, $1,306.26 in all.
///
/// The household's dollar is taken at par so that the return is assessed in
/// Canadian cents: at another rate the engine assesses Canada in US cents and
/// converts the result back.
#[test]
fn british_columbian_retiree_by_t1_and_bc428() {
    let got = assess(household(
        false,
        vec![person(
            "1955-04-10",
            json!([]),
            json!([
                ["EmploymentSalary", "3000"],
                ["OrdinaryInterest", "20000"],
                ["EligibleDividendCanadian", "2000"],
                ["RrspDistribution", "10240"],
            ]),
        )],
    ))
    .unwrap();
    assert_eq!(got.canada.len(), 1);
    let by_the_forms = dec("937.26") + dec("369.01");
    assert_eq!(got.canada[0].before_credits, by_the_forms - dec("0.01"));
}

/// The top-up tax credit of the Federal Worksheet, line 34990, is (line
/// 33800 + Schedule 9 line 22 − $8,319.38) × 3.45%. Without gifts it is nil
/// for every 2025 return the engine can assess: line 33500 is at most the
/// basic personal amount, the age amount, the pension amount, the Canada
/// employment amount and the year's maximum CPP and EI ($16,129 + $9,028 +
/// $2,000 + $1,471 + $4,034.10 + $1,077.48 = $33,739.58), and 14.5% of that,
/// $4,892.24, is less than $8,319.38. A return with a gift is refused.
#[test]
fn the_top_up_tax_credit_is_nil_without_gifts() {
    let line_33500_most = dec("16129") + dec("9028") + dec("2000") + dec("1471");
    let line_33500_most = line_33500_most + dec("4034.10") + dec("1077.48");
    assert_eq!(line_33500_most, dec("33739.58"));
    assert!(line_33500_most * dec("0.145") < dec("8319.38"));
}

fn refused(request: Value) -> String {
    match assess(request) {
        Err(TrialError::Engine(e @ EngineError::Unstated(2025, _))) => e.to_string(),
        other => panic!("expected a refusal for an unstated 2025 figure, got {other:?}"),
    }
}

/// The supplied 2025 documents do not state the federal gift credit's rate
/// and first tier (Schedule 9), on which the top-up tax credit also depends:
/// a gift is refused, whichever country reports it.
#[test]
fn a_2025_gift_is_refused() {
    for (us, canada) in [
        (json!([["CharitableContribution", "500"]]), json!([])),
        (json!([]), json!([["CharitableContribution", "500"]])),
    ] {
        let mut us_list = us.as_array().unwrap().clone();
        us_list.push(json!(["OrdinaryInterest", "120000"]));
        let message = refused(household(
            false,
            vec![person("1980-06-15", Value::Array(us_list), canada)],
        ));
        assert!(message.contains("gift credit"), "{message}");
    }
}

/// Nor do they state how 2025's 5.95% divides into the base and first
/// additional CPP rates, or CPP2's ceiling and rate: Canadian wages above the
/// $3,500 basic exemption are refused; wages up to it pay only EI.
#[test]
fn canadian_wages_above_the_2025_basic_exemption_are_refused() {
    let wages = |amount: &str| {
        household(
            false,
            vec![person(
                "1980-06-15",
                json!([]),
                json!([["EmploymentSalary", amount]]),
            )],
        )
    };
    let message = refused(wages("3500.01"));
    assert!(message.contains("CPP"), "{message}");
    assert!(assess(wages("3500")).is_ok());
}

/// A year before the first vendored table has none to assess it by.
#[test]
fn a_year_before_2025_has_no_tables() {
    let mut request = household(
        false,
        vec![person(
            "1980-06-15",
            json!([["OrdinaryInterest", "1000"]]),
            json!([]),
        )],
    );
    request["year"] = json!(2024);
    assert!(matches!(
        assess(request),
        Err(TrialError::Engine(EngineError::NoTables(2024)))
    ));
}

/// Only a year's own assessment may read what its tables leave unstated:
/// every other use of the figures (the simulator's) refuses 2025, and 2025
/// never borrows another year's table.
#[test]
fn other_uses_of_the_figures_refuse_2025() {
    use tax::engine::figures;
    use tax::numeraire::TableIndices;
    assert!(matches!(
        figures::figures(2025, TableIndices::BASE, Decimal::ONE),
        Err(EngineError::Unstated(2025, _))
    ));
    assert!(matches!(
        figures::us_figures(2025, Decimal::ONE),
        Err(EngineError::Unstated(2025, _))
    ));
    assert!(matches!(
        figures::table_year(2024),
        Err(EngineError::NoTables(2024))
    ));
    assert_eq!(figures::table_year(2025).unwrap(), 2025);
    assert_eq!(figures::table_year(2026).unwrap(), 2026);
    assert_eq!(figures::table_year(2030).unwrap(), 2026);
    let stated = figures::stated(2025, TableIndices::BASE, Decimal::ONE).unwrap();
    // Rev. Proc. 2024-40 § 2.01 Table 1's first band and the 2025 Form 1040
    // standard deduction; the T1's 14.5% and BC428's 5.06%.
    assert_eq!(stated.us.ordinary.joint.bands[0].width, 2_385_000);
    assert_eq!(stated.us.basic_deduction.joint, 3_150_000);
    assert_eq!(stated.canada.federal.schedule.bands[0].rate, 145_000);
    assert_eq!(stated.canada.province.schedule.bands[0].rate, 50_600);
    assert_eq!(
        stated.unstated,
        figures::Unstated {
            retirement_limits: true,
            gifts: true,
            cpp_enhancement: true,
            rrsp_limit: true,
            instalment_threshold: true,
        }
    );
}

/// The 2025 payroll row is the CRA's 2025 row, and no year before it has
/// one.
#[test]
fn the_2025_payroll_row_is_its_own() {
    use tax::ca::payroll::in_force;
    assert!(in_force(2024).is_none());
    let row = in_force(2025).unwrap();
    assert_eq!(row.year, 2025);
    assert_eq!(
        (row.exemption, row.ympe, row.insurable),
        (3_500, 71_300, 65_700)
    );
    assert_eq!((row.cpp_ppm, row.ei_ppm), (59_500, 16_400));
    assert!(row.stated().is_none());
    assert_eq!(in_force(2026).unwrap().year, 2026);
}
