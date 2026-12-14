//! Integration test: load minimal_household.yaml and check the event
//! log + identifiers it returns.

use plan_loader::load_plan;
use std::path::PathBuf;

fn fixture_path(name: &str) -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push("tests/fixtures");
    p.push(name);
    p
}

#[test]
fn load_minimal_household_yields_expected_event_counts() {
    let path = fixture_path("minimal_household.yaml");
    let compiled = load_plan(&path).expect("load_plan failed");

    // Expected events: 1 Founded, 1 Birthed, 1 AccountEvent::Opened +
    // 1 AccountEvent::Contributed (portfolio bootstrap from
    // `initial_wealth`, merrillfront-3tw task 13), 1 RecurringIncomeStarted,
    // 2 RecurringExpenseStarted (essential + flexible), 1 IncomePlanned (bonus),
    // plus 24 RecurringIncomeModified growth steps (alice_salary
    // real_growth_rate 0.005, one per year 2027..=2050; merrillfront-3yzi —
    // rent/travel are 0.0 so emit none). Total 32.
    let total = compiled.log.iter().count();
    assert_eq!(total, 32, "expected 32 events, got {}", total);

    // Members map has exactly the YAML's declared members.
    assert_eq!(compiled.members.len(), 1);
    assert!(compiled.members.contains_key("alice"));
}

#[test]
fn invented_household_goals_compile_in_priority_order() {
    let compiled = load_plan(fixture_path("invented_integration.yaml")).unwrap();
    assert!(compiled.log.iter().count() > 0);
    // ADR 0076: goals compile in strictly ascending priority order. Check the
    // structural invariant without enumerating specific IDs — plan content
    // should not be coupled to test source.
    let prios: Vec<u32> = compiled.goals.iter().map(|g| g.priority).collect();
    assert!(!prios.is_empty(), "at least one goal must load");
    assert!(
        prios.windows(2).all(|w| w[0] < w[1]),
        "goals must be in strictly ascending priority order, got: {prios:?}"
    );
}

#[test]
fn load_plan_with_no_members_errors() {
    let yaml = r#"
evaluation_date: 2026-05-08
initial_wealth: 100000
members: []
expenses:
  essential: []
  flexible: []
"#;
    use plan_loader::schema::Plan;
    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    let err = plan_loader::compile::compile(plan).unwrap_err();
    assert!(matches!(err, plan_loader::CompileError::NoMembers));
}

#[test]
fn load_plan_with_nan_income_amount_errors() {
    // YAML doesn't directly support NaN, but a float overflow / bad parse
    // can produce one. Manually inject via the schema to exercise the path.
    use plan_loader::schema::{Expenses, Member, Plan, RecurringCashflow, SexYaml};
    let plan = Plan {
        evaluation_date: Some(chrono::NaiveDate::from_ymd_opt(2026, 5, 8).unwrap()),
        opening_tax_year: None,
        initial_wealth: 100_000.0,
        ca_net_capital_loss_carryforward: Default::default(),
        us_capital_loss_carryover: Default::default(),
        disability_insurance: Default::default(),
        hazards: Default::default(),
        tax: Default::default(),
        cash_buffer: Default::default(),
        preferences: Default::default(),
        goals: vec![],
        housing_needs: vec![],
        housing_whole_house_rent_edge: Default::default(),
        uncertainty: vec![],
        children: None,
        members: vec![Member {
            name: "alice".into(),
            birth_year: 1985,
            sex: SexYaml::Female,
            descendants: vec![],
            heirs: None,
            tax_facts: Default::default(),
        }],
        income: vec![RecurringCashflow {
            name: "bad".into(),
            member: None,
            amount_per_yr: f64::NAN,
            start_year: None,
            end_year: 2050,
            real_growth_rate: 0.0,
            priority: 0,
            beneficiary: None,
            tax_character: None,
            employer: None,
            currency: None,
            label: None,
            description: None,
            cadence: None,
        }],
        expenses: Expenses {
            essential: vec![],
            flexible: vec![],
        },
        lump_sums: vec![],
        accounts: None,
        policy: None,
        descendants: vec![],
        heirs: None,
    };
    let err = plan_loader::compile::compile(plan).unwrap_err();
    match err {
        plan_loader::CompileError::InvalidAmount(_) => {}
        other => panic!("expected InvalidAmount, got {:?}", other),
    }
}

#[test]
// Independently invented insurance contracts exercise owner attribution and tax flags.
fn disability_insurance_block_compiles_per_owner_configured_events() {
    use cashflow::CashflowEvent;
    use cashflow::facet::CurrencyFacet;
    use plan_loader::schema::Plan;
    let yaml = r#"
evaluation_date: 2026-05-08
initial_wealth: 100000
members:
  - { name: insured_a, birth_year: 1972, sex: male }
  - { name: insured_b, birth_year: 1974, sex: female }
disability_insurance:
  insured_a:
    monthly_premium: 55
    monthly_benefit: 2400
    elimination_months: 3
    benefit_to_age: 65
    own_occ: true
    benefit_taxable: false
    currency: cad
  insured_b:
    monthly_premium: 0
    monthly_benefit: 3800
    elimination_months: 4
    benefit_to_age: 65
    own_occ: false
    benefit_taxable: true
    currency: cad
expenses:
  essential: []
  flexible: []
"#;
    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    let compiled = plan_loader::compile::compile(plan).expect("compile");
    let insured_a = compiled.members["insured_a"];
    let insured_b = compiled.members["insured_b"];

    let mut configs: Vec<CashflowEvent> = compiled
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter(|ev| matches!(ev, CashflowEvent::DisabilityInsuranceConfigured { .. }))
        .collect();
    assert_eq!(configs.len(), 2, "one configured event per insured owner");

    // Stable order: BTreeMap iterates insured_a < insured_b.
    configs.sort_by_key(|ev| match ev {
        CashflowEvent::DisabilityInsuranceConfigured { member, .. } => *member != insured_a,
        _ => unreachable!(),
    });
    match &configs[0] {
        CashflowEvent::DisabilityInsuranceConfigured {
            member,
            monthly_premium,
            monthly_benefit,
            elimination_months,
            benefit_to_age,
            own_occ,
            benefit_taxable,
            currency,
        } => {
            assert_eq!(*member, insured_a);
            assert_eq!(monthly_premium.amount(), rust_decimal::Decimal::from(55));
            assert_eq!(monthly_benefit.amount(), rust_decimal::Decimal::from(2400));
            assert_eq!(*elimination_months, 3);
            assert_eq!(*benefit_to_age, 65);
            assert!(*own_occ);
            assert!(!*benefit_taxable, "own-occ self-paid ⇒ tax-free");
            assert_eq!(*currency, CurrencyFacet::Cad);
        }
        _ => unreachable!(),
    }
    match &configs[1] {
        CashflowEvent::DisabilityInsuranceConfigured {
            member,
            monthly_premium,
            own_occ,
            benefit_taxable,
            ..
        } => {
            assert_eq!(*member, insured_b);
            assert_eq!(
                monthly_premium.amount(),
                rust_decimal::Decimal::ZERO,
                "employer-paid group LTD ⇒ $0 household premium"
            );
            assert!(!*own_occ, "group LTD is any-occ");
            assert!(*benefit_taxable, "employer-paid ⇒ taxable benefit");
        }
        _ => unreachable!(),
    }
}

#[test]
fn disability_insurance_unknown_owner_errors() {
    use plan_loader::schema::Plan;
    let yaml = r#"
evaluation_date: 2026-05-08
initial_wealth: 100000
members:
  - { name: insured_a, birth_year: 1972, sex: male }
disability_insurance:
  ghost:
    monthly_premium: 55
    monthly_benefit: 2400
    elimination_months: 3
    benefit_to_age: 65
    own_occ: true
expenses:
  essential: []
  flexible: []
"#;
    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    let err = plan_loader::compile::compile(plan).unwrap_err();
    match err {
        plan_loader::CompileError::UnknownMember(name) => assert_eq!(name, "ghost"),
        other => panic!("expected UnknownMember(ghost), got {:?}", other),
    }
}

#[test]
fn load_plan_with_unknown_member_in_income_errors() {
    let yaml = r#"
evaluation_date: 2026-05-08
initial_wealth: 100000
members:
  - name: alice
    birth_year: 1985
    sex: female
income:
  - name: bobs_salary
    member: bob
    amount_per_yr: 50000
    end_year: 2050
    real_growth_rate: 0.0
expenses:
  essential: []
  flexible: []
"#;
    use plan_loader::schema::Plan;
    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    let err = plan_loader::compile::compile(plan).unwrap_err();
    match err {
        plan_loader::CompileError::UnknownMember(name) => assert_eq!(name, "bob"),
        other => panic!("expected UnknownMember(bob), got {:?}", other),
    }
}

#[test]
fn plan_parses_household_and_per_member_descendants() {
    let yaml = r#"
evaluation_date: 2026-01-01
initial_wealth: 100000
members:
  - { name: insured_a, birth_year: 1972, sex: male }
  - name: child1
    birth_year: 2015
    sex: male
    descendants:
      - count: 2
descendants:
  - members: [child1]
expenses:
  essential: []
  flexible: []
"#;
    use plan_loader::schema::Plan;
    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    assert_eq!(plan.descendants.len(), 1);
    assert_eq!(plan.descendants[0].members, vec!["child1".to_string()]);
    let child1 = plan.members.iter().find(|m| m.name == "child1").unwrap();
    assert_eq!(child1.descendants.len(), 1);
    assert_eq!(child1.descendants[0].count, 2);
}

#[test]
fn empty_descendants_still_default() {
    let yaml = r#"
evaluation_date: 2026-01-01
initial_wealth: 100000
members:
  - { name: insured_a, birth_year: 1972, sex: male }
expenses:
  essential: []
  flexible: []
"#;
    use plan_loader::schema::Plan;
    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    assert!(plan.descendants.is_empty());
    assert!(plan.members[0].descendants.is_empty());
}

#[test]
fn load_plan_with_descendants_household_kids_smoke() {
    use std::io::Write;
    let plan_yaml = r#"
evaluation_date: 2026-05-01
initial_wealth: 1000000
members:
  - { name: insured_a, birth_year: 1972, sex: male }
  - { name: insured_b, birth_year: 1974, sex: female }
  - name: child1
    birth_year: 2015
    sex: male
    descendants:
      - count: 2
descendants:
  - members: [child1]
expenses:
  essential: []
  flexible: []
"#;
    let mut tmp = tempfile::NamedTempFile::new().unwrap();
    tmp.write_all(plan_yaml.as_bytes()).unwrap();

    let template_yaml = std::fs::read_to_string(fixture_path("lifecycle.synthetic.yaml"))
        .expect("read descendant_default.yaml");
    let template: plan_loader::DescendantTemplate = serde_yaml::from_str(&template_yaml).unwrap();

    // depth=0: child1 gets template-derived adult phase + gifts from insured_a + insured_b.
    let d0 = plan_loader::load_plan_with_descendants(tmp.path(), &template, 0).unwrap();
    assert_eq!(d0.compiled.members.len(), 3);
    assert!(d0.plans_by_member.contains_key("child1"));

    // depth=1: + 2 grandkids materialized.
    let d1 = plan_loader::load_plan_with_descendants(tmp.path(), &template, 1).unwrap();
    assert_eq!(d1.compiled.members.len(), 5);
    assert_eq!(d1.plans_by_member.len(), 3);
}

/// tmkt: an expense with NO `member:` key is a SHARED household expense —
/// it compiles with `Condition::AnyMemberAlive(adults)` (in member
/// declaration order) so the projection keeps it alive until the LAST
/// adult dies (survivor-phase consumption). An expense WITH a `member:`
/// key is personal: `Condition::MemberAlive(member)`. Pre-tmkt, unset
/// member silently attributed to the primary and ALL household essentials
/// died with the primary while the survivor lived on ~$0.
#[test]
fn unset_member_expense_compiles_as_shared_survivorship_stream() {
    let yaml = r#"
evaluation_date: 2026-05-08
initial_wealth: 1000000
members:
  - name: insured_a
    birth_year: 1970
    sex: male
  - name: insured_b
    birth_year: 1973
    sex: female
expenses:
  essential:
    - name: living_expenses
      amount_per_yr: 33000
      end_year: 2060
  flexible:
    - name: insured_b_hobby
      member: insured_b
      amount_per_yr: 850
      end_year: 2060
"#;
    use cashflow::{Condition, event::CashflowEvent};
    use plan_loader::schema::Plan;
    let plan: Plan = serde_yaml::from_str(yaml).unwrap();
    let compiled = plan_loader::compile::compile(plan).unwrap();
    let insured_a = compiled.members["insured_a"];
    let insured_b = compiled.members["insured_b"];

    let expenses: Vec<CashflowEvent> = compiled
        .log
        .iter()
        .filter(|e| e.variant == "CashflowEvent::RecurringExpenseStarted")
        .map(|e| cashflow::codec::decode(e).unwrap())
        .collect();
    assert_eq!(expenses.len(), 2);

    let shared = expenses
        .iter()
        .find_map(|e| match e {
            CashflowEvent::RecurringExpenseStarted {
                category,
                payer,
                condition,
                ..
            } if category == "living_expenses" => Some((payer, condition)),
            _ => None,
        })
        .expect("living_expenses compiled");
    assert_eq!(
        *shared.1,
        Condition::AnyMemberAlive(vec![insured_a, insured_b]),
        "unset-member expense is shared: survives until the LAST adult dies"
    );
    assert_eq!(
        *shared.0, insured_a,
        "payer attribution stays primary (routing)"
    );

    let personal = expenses
        .iter()
        .find_map(|e| match e {
            CashflowEvent::RecurringExpenseStarted {
                category,
                payer,
                condition,
                ..
            } if category == "insured_b_hobby" => Some((payer, condition)),
            _ => None,
        })
        .expect("insured_b_hobby compiled");
    assert_eq!(
        *personal.1,
        Condition::MemberAlive(insured_b),
        "explicit-member expense is personal: dies with its member"
    );
    assert_eq!(*personal.0, insured_b);
}
