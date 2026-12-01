//! A midyear plan is a remaining-cash forecast plus full-year tax context.
use cashflow::{CashflowEvent, CashflowState, CashflowView};
use domain::time::Date;
use plan_loader::{compile::compile, schema::Plan};
use rust_decimal::prelude::ToPrimitive;

fn plan() -> Plan {
    serde_yaml::from_str(r#"
evaluation_date: 2026-09-04
initial_wealth: 100000
members: [{name: alice, birth_year: 1985, sex: female}]
income:
  - {name: salary, member: alice, amount_per_yr: 120000, start_year: 2026, end_year: 2028, real_growth_rate: 0.01, currency: cad, tax_character: employment_salary, employer: canadian}
expenses:
  essential: [{name: rent, amount_per_yr: 12000, end_year: 2028}]
  flexible: []
lump_sums:
  - {name: past_bonus, category: income, member: alice, amount: 5000, date: 2026-06-01}
opening_tax_year:
  as_of: 2026-09-04
  provenance: synthetic opening fixture
  income:
    - member: alice
      tax_character: employment_salary
      employer: canadian
      usd: {value: 60000, low: 60000, high: 60000, provenance: synthetic ledger}
      cad: {value: 80000, low: 80000, high: 80000, provenance: synthetic ledger}
  tax_paid_usd: {value: 1000, low: 0, high: 2000, provenance: assumed installment}
  tax_paid_cad:
    alice: {value: 20000, low: 20000, high: 20000, provenance: synthetic ledger}
  remaining_income:
    salary: {value: 39000, low: 30000, high: 45000, provenance: synthetic forecast}
"#).unwrap()
}

#[test]
fn midyear_start_cuts_past_cash_preserves_tax_context_and_restores_next_year_pay() {
    let compiled = compile(plan()).unwrap();
    let state = CashflowState::from_log(&compiled.log);
    let view = CashflowView::new(&state);
    let schedule = view.schedule();
    assert!(
        schedule
            .by_month
            .keys()
            .all(|ym| (ym.year(), ym.month()) >= (2026, 9))
    );
    let sum = |year, predicate: fn(&cashflow::schedule::RealizedCashflow) -> bool| -> f64 {
        schedule
            .by_month
            .iter()
            .filter(|(ym, _)| ym.year() == year)
            .flat_map(|(_, flows)| flows)
            .filter(|flow| predicate(flow))
            .map(|flow| flow.amount.amount().to_f64().unwrap())
            .sum()
    };
    assert!((sum(2026, |f| f.is_income_not_savings()) - 39000.0).abs() < 0.01);
    assert!((sum(2026, |f| f.is_essential()) - 3900.0).abs() < 0.01);
    assert!((sum(2027, |f| f.is_income_not_savings()) - 121200.0).abs() < 0.01);
    assert!((sum(2028, |f| f.is_income_not_savings()) - 122412.0).abs() < 0.01);
    let income = cashflow::projection::recurring_and_planned_income_observed(
        &compiled.log,
        Date::from_ymd(2026, 12, 31).unwrap(),
    );
    let gross: f64 = income
        .iter()
        .filter(|ev| matches!(ev, CashflowEvent::IncomeObserved { at, .. } if at.year() == 2026))
        .map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, .. } => amount.amount().to_f64().unwrap(),
            _ => panic!("unexpected materialized event"),
        })
        .sum();
    assert!(
        (gross - 39000.0).abs() < 0.01,
        "tax-only opening income never becomes cash"
    );
    let mut incremental = CashflowState::empty();
    for event in compiled.log.iter() {
        incremental.fold(event);
    }
    assert_eq!(CashflowView::new(&incremental).schedule(), schedule);
    let holdings = events::project(&compiled.log, &portfolio::HoldingsProjection, None).unwrap();
    let wealth: f64 = holdings
        .per_account
        .values()
        .map(|a| a.balance.amount().to_f64().unwrap())
        .sum();
    assert_eq!(
        wealth, 100000.0,
        "YTD income and taxes are already in starting wealth"
    );
}

#[test]
fn january_first_start_keeps_a_complete_year() {
    let mut p = plan();
    let date = chrono::NaiveDate::from_ymd_opt(2026, 1, 1).unwrap();
    p.evaluation_date = Some(date);
    p.lump_sums.clear();
    let opening = p.opening_tax_year.as_mut().unwrap();
    opening.as_of = date;
    opening.income.clear();
    let amount = opening.remaining_income.get_mut("salary").unwrap();
    amount.value = 120000.0;
    amount.low = 120000.0;
    amount.high = 120000.0;
    let compiled = compile(p).unwrap();
    let state = CashflowState::from_log(&compiled.log);
    let view = CashflowView::new(&state);
    let months: Vec<_> = view
        .schedule()
        .by_month
        .iter()
        .filter(|(ym, _)| ym.year() == 2026)
        .collect();
    assert_eq!(months.len(), 12);
    for (_, flows) in months {
        let income: f64 = flows
            .iter()
            .filter(|f| f.is_income_not_savings())
            .map(|f| f.amount.amount().to_f64().unwrap())
            .sum();
        assert_eq!(income, 10000.0);
    }
}

#[test]
fn uncertain_opening_inputs_require_consistent_dates_ranges_and_complete_forecasts() {
    for failure in 0..4 {
        let mut p = plan();
        let opening = p.opening_tax_year.as_mut().unwrap();
        match failure {
            0 => opening.as_of = chrono::NaiveDate::from_ymd_opt(2026, 9, 3).unwrap(),
            1 => opening.tax_paid_usd.low = 1001.0,
            2 => {
                opening.remaining_income.clear();
            }
            3 => opening.income[0].cad.provenance.clear(),
            _ => unreachable!(),
        }
        assert!(matches!(
            compile(p),
            Err(plan_loader::CompileError::OpeningTaxYear(_))
        ));
    }
}
