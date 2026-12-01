use cashflow::event::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use cashflow::{CashflowState, Condition, CurrencyFacet, Period};
use domain::currency::{Currency, USD};
use domain::id::{AccountId, EventId, MemberId, RecurringId};
use domain::symbol::Symbol;
use domain::time::{Date, TimeRange, Timestamp};
use events::{Actor, EventLog, SystemActor};
use market::MarketState;
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;
use sim::action::Action;
use sim::optimizable::OptimizableStrategy;
use sim::strategy::Strategy;
use sim::view::SimView;
use sim::{HouseholdSnapshot, PortfolioState, TaxState};
use std::collections::BTreeMap;
use strategy::fixed_plan::{FixedPlanH, FixedPlanParams};
use test_support::{ts, usd};

fn stream(log: &mut EventLog, category: CategoryFacet, monthly: i64, start: Date) {
    let member = MemberId::new();
    let facets = FacetBag {
        category,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: SocialInsuranceFacet::None,
        currency: CurrencyFacet::Usd,
    };
    let event = if category == CategoryFacet::Income {
        CashflowEvent::RecurringIncomeStarted {
            id: RecurringId::new(),
            category: "test".into(),
            member,
            amount_per_period: usd(monthly),
            period: Period::Monthly,
            start,
            end: None,
            facets,
        }
    } else {
        CashflowEvent::RecurringExpenseStarted {
            id: RecurringId::new(),
            category: "test".into(),
            payer: member,
            amount_per_period: usd(monthly),
            period: Period::Monthly,
            start,
            end: None,
            condition: Condition::Always,
            facets,
        }
    };
    log.append(cashflow::codec::encode(
        &event,
        EventId::new(),
        ts(2026, 1),
        ts(2026, 1),
        Actor::System(SystemActor::InitialPlanIngest),
    ))
    .unwrap();
}

fn plan(income: i64, essential: i64, flexible: i64, later: i64) -> EventLog {
    let mut log = EventLog::in_memory();
    let start = ts(2026, 1).date();
    stream(&mut log, CategoryFacet::Income, income, start);
    stream(&mut log, CategoryFacet::Essential, essential, start);
    stream(&mut log, CategoryFacet::Discretionary, flexible, start);
    if later != 0 {
        stream(&mut log, CategoryFacet::Income, later, ts(2027, 1).date());
    }
    log
}

fn step(
    log: &EventLog,
    portfolio: &PortfolioState,
    t: Timestamp,
    r: i64,
) -> (Vec<Action>, PortfolioState) {
    let preferences = PreferenceSnapshot::default();
    let policy = FixedPlanH::from_params(
        FixedPlanParams {
            stock_fraction: 0.6,
            housing: Default::default(),
        },
        log,
        &preferences,
    )
    .unwrap();
    let mut market_log = EventLog::in_memory();
    for symbol in ["SYNTH_STOCKS", "SYNTH_BONDS"] {
        market_log
            .append(market::codec::encode(
                &market::events::MarketEvent::ReturnsObserved {
                    symbol: Symbol::new(symbol),
                    return_: domain::rate::ReturnRate::new(Decimal::new(r, 2)),
                },
                EventId::new(),
                t,
                t,
                Actor::System(SystemActor::InitialPlanIngest),
            ))
            .unwrap();
    }
    let market = MarketState::from_log(&market_log);
    let cf = CashflowState::from_log(log);
    let household = HouseholdSnapshot::empty();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2026, 1), 24);
    let view = SimView::new(
        log,
        portfolio,
        &market,
        &cf,
        &preferences,
        &household,
        &tax,
        &horizon,
    );
    let state = policy.init_path(&view, 0);
    let actions = policy.act(&view, &state, t, 0);
    let next = policy.fold_portfolio(portfolio.clone(), &state, &actions, &view, t);
    (actions, next)
}

fn amounts(actions: &[Action]) -> (f64, f64, f64) {
    actions
        .iter()
        .find_map(|a| match a {
            Action::Withdrawal(w) => Some((
                w.essential.to_f64_lossy(),
                w.flexible.to_f64_lossy(),
                w.income_offset.to_f64_lossy(),
            )),
            _ => None,
        })
        .unwrap()
}

#[test]
fn unresolved_future_income_and_housing_costs_do_not_change_current_actions() {
    let portfolio = PortfolioState::new(1000.0, 0.6);
    let early = plan(1000, 800, 300, 0);
    let mut later = plan(1000, 800, 300, 90000);
    stream(
        &mut later,
        CategoryFacet::Essential,
        20000,
        ts(2027, 1).date(),
    );
    let a = step(&early, &portfolio, ts(2026, 1), 0);
    let b = step(&later, &portfolio, ts(2026, 1), 0);
    assert_eq!(a.0, b.0);
    assert_eq!(a.1, b.1);
    assert_ne!(
        amounts(&step(&early, &portfolio, ts(2027, 1), 0).0),
        amounts(&step(&later, &portfolio, ts(2027, 1), 0).0)
    );
}

#[test]
fn consumption_uses_current_income_and_reports_unfunded_demands() {
    let (actions, next) = step(
        &plan(1000, 800, 300, 0),
        &PortfolioState::new(0.0, 0.6),
        ts(2026, 1),
        0,
    );
    assert_eq!(amounts(&actions), (800.0, 200.0, 1000.0));
    assert_eq!(next.total_balance(), 0.0);
    let (actions, next) = step(
        &plan(100, 800, 300, 0),
        &PortfolioState::new(50.0, 0.6),
        ts(2026, 1),
        0,
    );
    assert_eq!(amounts(&actions), (150.0, 0.0, 100.0));
    assert_eq!(next.total_balance(), 0.0);
}

#[test]
fn multi_account_depleted_earner_cannot_mint_the_consumed_paycheck() {
    let holdings = portfolio::Holdings {
        per_account: (0..2)
            .map(|_| {
                (
                    AccountId::new(),
                    portfolio::AccountHoldings {
                        balance: Currency::<USD>::zero(),
                        lots: vec![],
                    },
                )
            })
            .collect::<BTreeMap<_, _>>(),
    };
    let initial = PortfolioState::from_holdings(&holdings);
    let (_, next) = step(&plan(1000, 800, 300, 0), &initial, ts(2026, 1), 0);
    assert_eq!(next.total_balance(), 0.0);
    let (_, next) = step(&plan(1500, 800, 300, 0), &initial, ts(2026, 1), 0);
    assert!((next.total_balance() - 400.0).abs() < 1e-8);
}

#[test]
fn consumption_precedes_returns_and_allocation_is_explicit() {
    let (actions, next) = step(
        &plan(100, 800, 300, 0),
        &PortfolioState::new(2000.0, 0.6),
        ts(2026, 1),
        -50,
    );
    assert!((next.total_balance() - 500.0).abs() < 1e-5);
    assert!(
        actions
            .iter()
            .any(|a| matches!(a, Action::Allocation(d) if d.stock_fraction == 0.6))
    );
}

#[test]
fn invalid_allocations_cannot_enter_a_trial() {
    for stock_fraction in [-0.1, 1.1, f32::NAN, f32::INFINITY] {
        assert!(
            FixedPlanH::from_params(
                FixedPlanParams {
                    stock_fraction,
                    housing: Default::default()
                },
                &EventLog::in_memory(),
                &PreferenceSnapshot::default()
            )
            .is_err()
        );
    }
}
