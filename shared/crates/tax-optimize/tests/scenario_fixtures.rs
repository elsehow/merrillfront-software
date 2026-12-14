//! Independently invented income, gain and loss-bank scenarios.
//! Golden output is an engine regression baseline, not independent tax validation.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use cashflow::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::Decimal;
use serde_json::{Value, json};
use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
use tax::ca::CaLossCarryforward;
use tax::projection::TaxReturnProjection;
use tax::us::loss_carryover::UsCapitalLossCarryover;

const TAX_YEAR: i32 = 2026;
const TOLERANCE: Decimal = Decimal::ONE;

fn scenarios_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root (two ancestors of CARGO_MANIFEST_DIR)")
        .join("crates/tax-optimize/tests/fixtures/invented_tax_scenarios")
}

fn income_event(
    id: &str,
    member: MemberId,
    amount_dollars: i64,
    tax: TaxFacet,
    social_insurance: SocialInsuranceFacet,
) -> CashflowEvent {
    CashflowEvent::IncomeObserved {
        id: id.into(),
        category: "income".into(),
        member,
        amount: Currency::<USD>::new(Decimal::new(amount_dollars, 0)),
        at: Date::from_ymd(TAX_YEAR, 12, 31).unwrap(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance,
            currency: cashflow::CurrencyFacet::Usd,
        },
    }
}

struct Scenario {
    name: &'static str,
    members: Vec<(&'static str, MemberId)>,
    events: Vec<CashflowEvent>,
    banks: BTreeMap<MemberId, CaLossCarryforward>,
}

fn cad(allowable: i64) -> CaLossCarryforward {
    CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(allowable, 0)))
}

fn working_worker_a_self_employed() -> Scenario {
    let worker_a = MemberId::new();
    let worker_b = MemberId::new();
    Scenario {
        name: "working_worker_a_self_employed",
        members: vec![("worker_a", worker_a), ("worker_b", worker_b)],
        events: vec![
            income_event(
                "worker_a_se_2026",
                worker_a,
                72_000,
                TaxFacet::SelfEmploymentNet,
                SocialInsuranceFacet::CaCppSelfEmployed,
            ),
            income_event(
                "worker_b_salary_2026",
                worker_b,
                48_000,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
        ],
        banks: BTreeMap::new(),
    }
}

fn working_worker_a_w2() -> Scenario {
    let worker_a = MemberId::new();
    let worker_b = MemberId::new();
    Scenario {
        name: "working_worker_a_w2",
        members: vec![("worker_a", worker_a), ("worker_b", worker_b)],
        events: vec![
            income_event(
                "worker_a_w2_2026",
                worker_a,
                72_000,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
            income_event(
                "worker_b_salary_2026",
                worker_b,
                48_000,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
        ],
        banks: BTreeMap::new(),
    }
}

fn investment_realization() -> Scenario {
    let worker_a = MemberId::new();
    let worker_b = MemberId::new();
    let mut banks = BTreeMap::new();
    banks.insert(worker_a, cad(12_000));
    Scenario {
        name: "investment_realization",
        members: vec![("worker_a", worker_a), ("worker_b", worker_b)],
        events: vec![
            income_event(
                "worker_a_ltcg_2026",
                worker_a,
                360_000,
                TaxFacet::LTCG,
                SocialInsuranceFacet::None,
            ),
            income_event(
                "worker_a_foreign_div_2026",
                worker_a,
                60_000,
                TaxFacet::ForeignDividendWithheld,
                SocialInsuranceFacet::None,
            ),
            income_event(
                "worker_b_salary_2026",
                worker_b,
                48_000,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
        ],
        banks,
    }
}

fn active_scenarios() -> Vec<Scenario> {
    vec![
        working_worker_a_self_employed(),
        working_worker_a_w2(),
        investment_realization(),
    ]
}

fn line_items<C: domain::currency::CurrencyTag>(r: &AnnualReturn<C>) -> Value {
    let m: BTreeMap<String, String> = r
        .form_lines()
        .map(|(k, v)| (k.to_string(), v.amount().to_string()))
        .collect();
    json!(m)
}

fn settle_to_value(s: &Scenario) -> Value {
    let year = TaxYear(TAX_YEAR);

    let mut us_proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    for ev in &s.events {
        us_proj.observe(ev);
    }
    let us_ret = us_proj.return_for_year(year);

    let mut ca_per_member: BTreeMap<MemberId, AnnualReturn<CAD>> = BTreeMap::new();
    let mut ca_by_label: BTreeMap<&str, AnnualReturn<CAD>> = BTreeMap::new();
    for (label, member) in &s.members {
        let mut proj = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, *member);
        for ev in &s.events {
            proj.observe(ev);
        }
        let ret = proj.return_for_year(year);
        ca_per_member.insert(*member, ret.clone());
        ca_by_label.insert(label, ret);
    }

    let members: Vec<MemberId> = s.members.iter().map(|(_, m)| *m).collect();
    let outcome = tax_optimize::settle_year(
        // 60 at the end of the year.
        &tax::engine::Household::born_on(&members, Date::from_ymd(TAX_YEAR - 60, 1, 1).unwrap()),
        &us_ret,
        &ca_per_member,
        s.banks.clone(),
        UsCapitalLossCarryover::new(
            Currency::<USD>::new(Decimal::ZERO),
            Currency::<USD>::new(Decimal::ZERO),
        ),
    )
    .expect("settle_year (build-data only error path)");
    let st = outcome.settlement;

    let ca_members: BTreeMap<String, Value> = ca_by_label
        .iter()
        .map(|(label, ret)| ((*label).to_string(), line_items(ret)))
        .collect();

    json!({
        "us_line_items": line_items(&us_ret),
        "ca_by_member": ca_members,
        "settlement_usd": {
            "us_tax":  st.us_tax.amount().to_string(),
            "ca_tax":  st.ca_tax.amount().to_string(),
            "ftc":     st.ftc.amount().to_string(),
            "us_paid": st.us_paid.amount().to_string(),
            "ca_paid": st.ca_paid.amount().to_string(),
        }
    })
}

fn expected_path(dir: &Path) -> PathBuf {
    dir.join("expected_settlement.json")
}

fn dec(v: &Value, ptr: &str) -> Decimal {
    let s = v.pointer(ptr).and_then(Value::as_str).unwrap_or("0");
    Decimal::from_str_exact(s).unwrap_or(Decimal::ZERO)
}

fn assert_matches(actual: &Value, expected: &Value, label: &str) {
    assert_eq!(
        actual["us_line_items"], expected["us_line_items"],
        "{label}: US line items differ"
    );
    assert_eq!(
        actual["ca_by_member"], expected["ca_by_member"],
        "{label}: per-member CA line items differ"
    );
    for field in ["us_tax", "ca_tax", "ftc", "us_paid", "ca_paid"] {
        let ptr = format!("/settlement_usd/{field}");
        let diff = (dec(actual, &ptr) - dec(expected, &ptr)).abs();
        assert!(
            diff <= TOLERANCE,
            "{label}: settlement.{field} diff {diff} > {TOLERANCE} (actual {}, expected {})",
            dec(actual, &ptr),
            dec(expected, &ptr),
        );
    }
}

#[test]
fn active_scenarios_match_baseline() {
    for s in active_scenarios() {
        let dir = scenarios_dir().join(s.name);
        let actual = settle_to_value(&s);
        let raw = std::fs::read_to_string(expected_path(&dir))
            .unwrap_or_else(|e| panic!("read {}: {e}", expected_path(&dir).display()));
        let expected: Value = serde_json::from_str(&raw).expect("parse expected_settlement.json");
        assert_matches(&actual, &expected, s.name);
    }
}

#[test]
fn active_scenarios_within_plausibility_window() {
    for s in active_scenarios() {
        let v = settle_to_value(&s);
        let total = dec(&v, "/settlement_usd/us_paid") + dec(&v, "/settlement_usd/ca_paid");
        assert!(
            total > Decimal::ZERO && total < Decimal::from(200_000),
            "{}: household tax {total} outside plausibility window",
            s.name
        );
    }
}

#[test]
#[ignore]
fn capture_baselines() {
    for s in active_scenarios() {
        let dir = scenarios_dir().join(s.name);
        std::fs::create_dir_all(&dir).unwrap();
        let v = settle_to_value(&s);
        std::fs::write(
            expected_path(&dir),
            serde_json::to_string_pretty(&v).unwrap() + "\n",
        )
        .unwrap();
        eprintln!("captured: {}", expected_path(&dir).display());
    }
}
