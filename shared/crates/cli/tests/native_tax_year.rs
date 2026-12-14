//! The offline native assessment accepts dated invented inputs and values both bills.
use cashflow::{
    CashflowEvent, CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet,
    SocialInsuranceFacet, TaxFacet,
};
use domain::{
    currency::{CAD, Currency, USD},
    id::MemberId,
    time::Date,
};
use rust_decimal::Decimal;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Output, Stdio},
};
use tax::engine::{
    Household,
    native::{NativeSettlement, Observation, Rate, TaxDates, TaxEvidence},
};

fn run(input: &Value) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_finplan-tax"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    serde_json::to_writer(child.stdin.as_mut().unwrap(), input).unwrap();
    child.stdin.take().unwrap().flush().unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn native_year_reports_each_bill_and_checks_payment_evidence() {
    let owner = MemberId::from_path_local(1, 1);
    let earned = Date::from_ymd(2026, 10, 5).unwrap();
    let payment = Date::from_ymd(2027, 4, 15).unwrap();
    let spot = Rate {
        numerator: 3,
        denominator: 4,
    };
    let quote = Decimal::new(75, 2);
    let tax = TaxEvidence {
        dates: BTreeMap::from([(
            owner,
            TaxDates {
                us: payment,
                canada: payment,
                elects_payment_rate: false,
            },
        )]),
        spot_usd_per_cad: BTreeMap::from([(payment, spot)]),
        average_usd_per_cad: Some(Rate {
            numerator: 1,
            denominator: 100,
        }),
    };
    let observation = Observation {
        event: CashflowEvent::IncomeObserved {
            id: "invented-wage".into(),
            category: "wage".into(),
            member: owner,
            amount: Currency::new(Decimal::from(80_000)),
            at: earned,
            facets: FacetBag {
                category: CategoryFacet::Income,
                currency: CurrencyFacet::Cad,
                path_dependence: PathDependenceFacet::Nominal,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
            },
        },
        usd_per_cad: Some(quote),
    };
    let mut request = json!({
        "operation": "native_year",
        "year": 2026,
        "household": Household::born_on(&[owner], Date::from_ymd(1990, 3, 2).unwrap()),
        "joint": false,
        "joint_before": false,
        "observations": [observation],
        "tax": tax,
        "payment_date": payment,
        "payment_usd_per_cad": quote,
    });
    let output = run(&request);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let wire: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(wire["scope"], "native_year");
    let result = &wire["result"];
    let usd = |key: &str| serde_json::from_value::<Currency<USD>>(result[key].clone()).unwrap();
    let cad: Currency<CAD> = serde_json::from_value(result["canada_due_cad"].clone()).unwrap();
    assert!(cad.amount() > Decimal::ZERO);
    assert!(usd("us_due_usd").amount() > Decimal::ZERO);
    assert_eq!(
        usd("canada_funding_usd"),
        NativeSettlement::at_payment_quote(cad, spot).unwrap()
    );
    assert_eq!(
        usd("total_funding_usd"),
        usd("us_due_usd") + usd("canada_funding_usd")
    );

    let mut forecast = request.clone();
    forecast["year"] = json!(2027);
    let implicit_index = run(&forecast);
    assert!(!implicit_index.status.success());
    assert!(String::from_utf8_lossy(&implicit_index.stderr).contains("explicit table indices"));

    let mut too_many_people = request.clone();
    let first = too_many_people["household"]["people"][0].clone();
    too_many_people["household"]["people"] = json!([first.clone(), first.clone(), first.clone()]);
    let oversized = run(&too_many_people);
    assert!(!oversized.status.success());
    assert!(String::from_utf8_lossy(&oversized.stderr).contains("one or two taxpayers"));

    let mut separate_loss = request.clone();
    separate_loss["household"]["people"] = json!([first.clone(), first]);
    separate_loss["us_loss_cents"] = json!([1, 0]);
    let ambiguous_loss = run(&separate_loss);
    assert!(!ambiguous_loss.status.success());
    assert!(String::from_utf8_lossy(&ambiguous_loss.stderr).contains("consecutive joint returns"));

    request["tax"]["average_usd_per_cad"] = Value::Null;
    let missing = run(&request);
    assert!(!missing.status.success());
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("missing annual USD-per-CAD average")
    );
    request["payment_usd_per_cad"] = json!(Decimal::new(8, 1));
    let mismatched = run(&request);
    assert!(!mismatched.status.success());
    assert!(String::from_utf8_lossy(&mismatched.stderr).contains("settlement valuation"));
}
