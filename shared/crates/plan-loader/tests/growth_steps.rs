//! Integration tests for `real_growth_rate` → Modified event-stream encoding
//! (merrillfront-3yzi).
//!
//! The loader emits one `Recurring{Income,Expense}Modified` with
//! `RecurringChange::PercentIncrease(rate)` at Jan 1 of every plan year after
//! the stream's first, so a declared real growth rate actually reaches the
//! projection (previously parsed-and-ignored). Negative growth is rejected on
//! INCOME streams only: a negative `PercentIncrease` on a salary stream is the
//! disability-reduction signature in `sim::income_seam`, so a loader-emitted
//! one would corrupt hazard state.

use cashflow::event::CashflowEvent;
use cashflow::{Direction, RecurringChange, YearMonth, schedule_from_log};
use domain::id::RecurringId;
use domain::time::Date;
use plan_loader::schema::Plan;
use rust_decimal::Decimal;

const GROWTH_PLAN: &str = r#"
evaluation_date: 2026-05-08
initial_wealth: 100000
members:
  - name: alice
    birth_year: 1985
    sex: female
income:
  - name: alice_salary
    member: alice
    amount_per_yr: 120000
    end_year: 2028
    real_growth_rate: 0.005
expenses:
  essential:
    - name: groceries
      amount_per_yr: 12000
      end_year: 2028
      real_growth_rate: 0.008
  flexible:
    - name: travel
      amount_per_yr: 6000
      end_year: 2028
      real_growth_rate: -0.01
"#;

fn yaml_plan(yaml: &str) -> Plan {
    serde_yaml::from_str(yaml).expect("parse inline plan YAML")
}

/// Decode every cashflow event in the log (skipping non-cashflow variants).
fn cashflow_events(log: &events::EventLog) -> Vec<CashflowEvent> {
    log.iter()
        .filter(|env| env.variant.starts_with("CashflowEvent::"))
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .collect()
}

fn income_modifications(events: &[CashflowEvent]) -> Vec<(RecurringId, RecurringChange, Date)> {
    events
        .iter()
        .filter_map(|ev| match ev {
            CashflowEvent::RecurringIncomeModified { id, change, at } => {
                Some((*id, change.clone(), *at))
            }
            _ => None,
        })
        .collect()
}

fn expense_modifications(events: &[CashflowEvent]) -> Vec<(RecurringId, RecurringChange, Date)> {
    events
        .iter()
        .filter_map(|ev| match ev {
            CashflowEvent::RecurringExpenseModified { id, change, at } => {
                Some((*id, change.clone(), *at))
            }
            _ => None,
        })
        .collect()
}

#[test]
fn income_growth_emits_yearly_percent_steps() {
    let compiled = plan_loader::compile::compile(yaml_plan(GROWTH_PLAN)).expect("compile");
    let events = cashflow_events(&compiled.log);

    let salary_id = events
        .iter()
        .find_map(|ev| match ev {
            CashflowEvent::RecurringIncomeStarted { id, category, .. }
                if category == "alice_salary" =>
            {
                Some(*id)
            }
            _ => None,
        })
        .expect("salary stream started");

    // end_year 2028, start (eval) 2026 → steps at Jan 1 2027 and Jan 1 2028.
    let mods = income_modifications(&events);
    assert_eq!(mods.len(), 2, "one step per year after the first: {mods:?}");
    for (i, (id, change, at)) in mods.iter().enumerate() {
        assert_eq!(*id, salary_id, "step targets the started salary stream");
        assert_eq!(
            *at,
            Date::from_ymd(2027 + i as i32, 1, 1).unwrap(),
            "steps land on Jan 1 of each subsequent plan year"
        );
        match change {
            RecurringChange::PercentIncrease(p) => assert_eq!(*p, 0.005),
            other => panic!("expected PercentIncrease, got {other:?}"),
        }
    }
}

#[test]
fn growth_step_envelopes_are_stamped_at_their_effective_date() {
    let compiled = plan_loader::compile::compile(yaml_plan(GROWTH_PLAN)).expect("compile");
    for env in compiled.log.iter() {
        if env.variant != "CashflowEvent::RecurringIncomeModified" {
            continue;
        }
        let Ok(CashflowEvent::RecurringIncomeModified { at, .. }) = cashflow::codec::decode(env)
        else {
            panic!("decode growth step");
        };
        assert_eq!(
            env.occurred_at.date(),
            at,
            "envelope occurred_at mirrors the payload's effective date"
        );
    }
}

#[test]
fn expense_growth_emits_steps_for_both_categories() {
    let compiled = plan_loader::compile::compile(yaml_plan(GROWTH_PLAN)).expect("compile");
    let events = cashflow_events(&compiled.log);
    let mods = expense_modifications(&events);

    // groceries (essential, +0.008) and travel (flexible, -0.01), 2 steps each.
    assert_eq!(mods.len(), 4, "two streams x two years: {mods:?}");
    let rates: Vec<f64> = mods
        .iter()
        .map(|(_, change, _)| match change {
            RecurringChange::PercentIncrease(p) => *p,
            other => panic!("expected PercentIncrease, got {other:?}"),
        })
        .collect();
    assert_eq!(rates.iter().filter(|r| **r == 0.008).count(), 2);
    assert_eq!(
        rates.iter().filter(|r| **r == -0.01).count(),
        2,
        "negative growth is legal on EXPENSE streams (no income-seam collision)"
    );
}

#[test]
fn zero_growth_emits_no_modification_events() {
    let yaml = r#"
evaluation_date: 2026-05-08
initial_wealth: 100000
members:
  - name: alice
    birth_year: 1985
    sex: female
income:
  - name: alice_salary
    member: alice
    amount_per_yr: 120000
    end_year: 2050
    real_growth_rate: 0.0
expenses:
  essential: []
  flexible: []
"#;
    let compiled = plan_loader::compile::compile(yaml_plan(yaml)).expect("compile");
    let events = cashflow_events(&compiled.log);
    assert!(
        income_modifications(&events).is_empty() && expense_modifications(&events).is_empty(),
        "zero-rate streams must emit no Modified events (byte-stable for flat plans)"
    );
}

#[test]
fn single_year_stream_emits_no_steps() {
    // start_year == end_year (the annuity_fidelity shape): nothing to step.
    let yaml = r#"
evaluation_date: 2026-05-08
initial_wealth: 100000
members:
  - name: alice
    birth_year: 1985
    sex: female
income:
  - name: annuity
    member: alice
    amount_per_yr: 24000
    end_year: 2026
    real_growth_rate: 0.005
expenses:
  essential: []
  flexible: []
"#;
    let compiled = plan_loader::compile::compile(yaml_plan(yaml)).expect("compile");
    assert!(income_modifications(&cashflow_events(&compiled.log)).is_empty());
}

#[test]
fn negative_income_growth_errors() {
    let mut plan = yaml_plan(GROWTH_PLAN);
    plan.income[0].real_growth_rate = -0.01;
    let err = plan_loader::compile::compile(plan).unwrap_err();
    assert!(
        matches!(err, plan_loader::CompileError::NegativeIncomeGrowth { .. }),
        "negative income growth collides with the disability-reduction \
         convention and must be rejected; got {err:?}"
    );
}

#[test]
fn non_finite_growth_errors() {
    let mut plan = yaml_plan(GROWTH_PLAN);
    plan.income[0].real_growth_rate = f64::NAN;
    let err = plan_loader::compile::compile(plan).unwrap_err();
    assert!(matches!(
        err,
        plan_loader::CompileError::InvalidGrowthRate { .. }
    ));

    let mut plan = yaml_plan(GROWTH_PLAN);
    plan.expenses.essential[0].real_growth_rate = f64::INFINITY;
    let err = plan_loader::compile::compile(plan).unwrap_err();
    assert!(matches!(
        err,
        plan_loader::CompileError::InvalidGrowthRate { .. }
    ));
}

#[test]
fn expense_growth_at_or_below_minus_one_errors() {
    // factor (1 + rate) <= 0 would zero or sign-flip the stream.
    let mut plan = yaml_plan(GROWTH_PLAN);
    plan.expenses.flexible[0].real_growth_rate = -1.0;
    let err = plan_loader::compile::compile(plan).unwrap_err();
    assert!(matches!(
        err,
        plan_loader::CompileError::InvalidGrowthRate { .. }
    ));
}

#[test]
fn schedule_reflects_compounded_growth_with_end_cap() {
    let compiled = plan_loader::compile::compile(yaml_plan(GROWTH_PLAN)).expect("compile");
    let schedule = schedule_from_log(&compiled.log, Date::from_ymd(2032, 12, 31).unwrap());

    let income_at = |y: i32, m: u32| -> Decimal {
        schedule
            .flows_at(YearMonth::new(y, m).unwrap())
            .iter()
            .filter(|f| f.direction == Direction::In)
            .map(|f| f.amount.amount())
            .sum()
    };

    // 120000/yr = 10000/mo, +0.5%/yr stepped each Jan 1.
    assert_eq!(income_at(2026, 6), Decimal::new(10_000, 0), "year 0: base");
    assert_eq!(
        income_at(2027, 6),
        Decimal::new(10_000, 0) * Decimal::new(1005, 3),
        "year 1: base x 1.005"
    );
    assert_eq!(
        income_at(2028, 6),
        Decimal::new(10_000, 0) * Decimal::new(1005, 3) * Decimal::new(1005, 3),
        "year 2: base x 1.005^2 (compounded)"
    );
    assert_eq!(
        income_at(2029, 6),
        Decimal::ZERO,
        "end_year cap holds: growth steps must not extend the stream"
    );

    // Expense side: groceries 1000/mo at +0.8%/yr, in the OUT direction.
    let essential_at = |y: i32, m: u32| -> Decimal {
        schedule
            .flows_at(YearMonth::new(y, m).unwrap())
            .iter()
            .filter(|f| {
                f.direction == Direction::Out
                    && f.facets.category == cashflow::facet::CategoryFacet::Essential
            })
            .map(|f| f.amount.amount())
            .sum()
    };
    assert_eq!(essential_at(2026, 6), Decimal::new(1_000, 0));
    assert_eq!(
        essential_at(2027, 6),
        Decimal::new(1_000, 0) * Decimal::new(1008, 3)
    );
}
