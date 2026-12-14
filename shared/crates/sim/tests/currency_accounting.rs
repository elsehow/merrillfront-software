//! Synthetic source rows only: verify the runner's live, forecast, shadow and
//! completed cashflow views share one local-currency accounting clock.
use cashflow::{
    CashflowEvent, CategoryFacet, CurrencyFacet, FacetBag, MfnWindow, PathDependenceFacet,
    TaxFacet, YearMonth,
};
use domain::{
    currency::Currency,
    id::{EventId, MemberId},
    rate::ReturnRate,
    symbol::Symbol,
    time::Timestamp,
};
use events::{Actor, EventLog, StrategyId, SystemActor};
use sim::{
    MCRunner, MockSampler, PortfolioState, Strategy, StrategyView,
    action::{Action, AllocationDecision, WithdrawalDecision},
    currency_accounting::{CurrencyPath, CurrencyPolicy},
};
use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex},
};
use test_support::{monthly_turns, ts};
fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}
/// Each month opens at its CAD/USD level; its inflation and returns are
/// drawn after it is decided.
fn rows(with_ca: bool) -> MockSampler {
    let mut events = vec![];
    let mut opening = vec![];
    for (i, (us, ca, fx_level)) in [(1., 2., 2.), (-0.5, -0.5, 4.), (0., 0., 1.)]
        .into_iter()
        .enumerate()
    {
        let t = ts(2026, i as u32 + 1);
        for (name, rate) in [
            (sim::inflation::US_CONTRACT, us),
            (sim::inflation::CA_CONTRACT, ca),
            ("SYNTH_CADUSD", fx_level),
            ("SYNTH_STOCKS", 0.),
            ("SYNTH_BONDS", 0.),
        ] {
            if !with_ca && name == sim::inflation::CA_CONTRACT {
                continue;
            }
            let e = market::MarketEvent::ReturnsObserved {
                symbol: Symbol::new(name),
                return_: ReturnRate::new(rust_decimal::Decimal::from_f64_retain(rate).unwrap()),
            };
            let env = market::codec::encode(&e, EventId::new(), t, t, actor());
            if name == "SYNTH_CADUSD" {
                opening.push(env);
            } else {
                events.push(env);
            }
        }
    }
    MockSampler::new(events).with_opening(opening)
}
fn log() -> EventLog {
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    for m in 1..=3 {
        let t = ts(2026, m);
        for currency in [CurrencyFacet::Usd, CurrencyFacet::Cad] {
            for nominal in [false, true] {
                let facets = FacetBag {
                    category: CategoryFacet::Income,
                    currency,
                    path_dependence: if nominal {
                        PathDependenceFacet::Nominal
                    } else {
                        PathDependenceFacet::Independent
                    },
                    tax: TaxFacet::TaxFree,
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                };
                let ev = CashflowEvent::IncomePlanned {
                    id: format!("{currency:?}-{nominal}-{m}").into(),
                    category: "income".into(),
                    member,
                    amount: Currency::from_f64(100.),
                    planned_for: t.date(),
                    facets: facets.clone(),
                };
                log.append(cashflow::codec::encode(&ev, EventId::new(), t, t, actor()))
                    .unwrap();
                if currency == CurrencyFacet::Cad {
                    let ev = CashflowEvent::ExpenseObserved {
                        id: format!("expense-{nominal}-{m}").into(),
                        category: "spending".into(),
                        payer: member,
                        amount: Currency::from_f64(20.),
                        at: t.date(),
                        facets: FacetBag {
                            category: CategoryFacet::Essential,
                            ..facets
                        },
                    };
                    log.append(cashflow::codec::encode(&ev, EventId::new(), t, t, actor()))
                        .unwrap();
                }
            }
        }
    }
    log
}
#[derive(Default)]
struct Save {
    seen: Arc<Mutex<Vec<(f64, f64)>>>,
    skip_growth: bool,
}
impl Strategy for Save {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("currency-budget-test".into())
    }
    fn init_path<V: StrategyView>(&self, view: &V, _: u64) {
        let p = view
            .cashflow_valuation(YearMonth::new(2026, 3).unwrap())
            .unwrap();
        assert_eq!(p.usd_price_level(), rust_decimal::Decimal::ONE);
        assert_eq!(p.cad_price_level(), Some(rust_decimal::Decimal::ONE));
    }
    fn act<V: StrategyView>(&self, view: &V, _: &(), t: Timestamp, _: u64) -> Vec<Action> {
        let m = YearMonth::from_date(t.date());
        let (mut income, mut essential, mut flexible) = ([0.], [0.], [0.]);
        view.cashflow().income_essential_flex_by_mfn(
            MfnWindow::from_origin(m, 1),
            &mut income,
            &mut essential,
            &mut flexible,
        );
        let next = view
            .cashflow()
            .sum_by_mfn(MfnWindow::from_origin(m.add_months(1), 1), |f| {
                f.is_income_not_savings()
            })[0];
        self.seen.lock().unwrap().push((income[0], next));
        let p = view.portfolio();
        let shadow = view.with_portfolio(p.state());
        assert_eq!(shadow.cashflow_valuation(m), view.cashflow_valuation(m));
        vec![
            Action::Withdrawal(
                WithdrawalDecision::single_account_default(
                    Currency::from_f64(essential[0]),
                    Currency::zero(),
                    Currency::zero(),
                )
                .with_income_offset(Currency::from_f64(income[0])),
            ),
            Action::Allocation(AllocationDecision {
                stock_fraction: 0.6,
                per_account: BTreeMap::new(),
            }),
        ]
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _: &(),
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let Action::Withdrawal(w) = &actions[0] else {
            panic!()
        };
        let Action::Allocation(a) = &actions[1] else {
            panic!()
        };
        let mut next =
            sim::portfolio_state::consumption::fold(prior, w, a, t, w.income_offset.to_f64_lossy());
        if !self.skip_growth {
            next.grow_with_nominal_contracts(
                0.,
                0.,
                view.market().observed_inflation().unwrap(),
                &BTreeMap::new(),
            );
        }
        next
    }
}
fn policy() -> CurrencyPolicy {
    CurrencyPolicy {
        initial_cad_to_usd: 0.5,
        expected_us_inflation_annual: 0.,
        expected_ca_inflation_annual: 0.,
    }
}
#[test]
fn monthly_cash_forecasts_and_completed_scoring_retain_their_own_prices() {
    let strategy = Save::default();
    let seen = strategy.seen.clone();
    let runner = MCRunner::with_strategy_and_portfolio(
        rows(true),
        strategy,
        monthly_turns((2026, 1), 3),
        PortfolioState::new(5000., 0.6),
    )
    .with_currency_policy(policy());
    let result = runner.run_path(&log(), 7);
    let observed = seen.lock().unwrap();
    // This month's income at its opening prices; next month's at the price
    // level known when this month is decided, before its inflation is drawn
    // (100% in January, -50% in February), with no expected inflation.
    assert_eq!(*observed, vec![(300., 300.), (200., 200.), (450., 0.)]);
    assert!((result.portfolio_state.total_balance() - 5870.).abs() < 1e-8);
    let mut scratch = sim::CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    let window = MfnWindow::from_origin(YearMonth::new(2026, 1).unwrap(), 3);
    assert_eq!(
        view.cashflow_scored()
            .sum_by_mfn(window, |f| f.is_income_not_savings()),
        vec![300., 200., 450.]
    );
    assert_eq!(
        view.cashflow_scored()
            .sum_by_mfn(window, |f| f.is_essential()),
        vec![20., 10., 50.]
    );
    let currency = result.currency.as_ref().unwrap();
    assert_eq!(currency.observed.len(), 3); // forecast endpoint never exported as a realized world
    assert_eq!(
        &CurrencyPath::replay(&result.log, &result.realized_price_level_by_month, policy())
            .unwrap(),
        currency
    );
}
#[test]
#[should_panic(expected = "missing current nominal currency observation")]
fn missing_ca_contract_leg_cannot_be_replaced_by_us_inflation() {
    MCRunner::with_strategy_and_portfolio(
        rows(false),
        Save::default(),
        monthly_turns((2026, 1), 3),
        PortfolioState::new(5000., 0.6),
    )
    .with_currency_policy(policy())
    .run_path(&log(), 7);
}
#[test]
#[should_panic(expected = "currency and portfolio opening clocks differ")]
fn stale_asset_price_clock_cannot_fund_next_months_cash() {
    MCRunner::with_strategy_and_portfolio(
        rows(true),
        Save {
            skip_growth: true,
            ..Save::default()
        },
        monthly_turns((2026, 1), 3),
        PortfolioState::new(5000., 0.6),
    )
    .with_currency_policy(policy())
    .run_path(&log(), 7);
}

#[test]
fn replay_uses_currency_observation_dates_not_unrelated_market_rows() {
    let runner = MCRunner::with_strategy_and_portfolio(
        rows(true),
        Save::default(),
        monthly_turns((2026, 1), 3),
        PortfolioState::new(5000., 0.6),
    )
    .with_currency_policy(policy());
    let result = runner.run_path(&log(), 7);
    let mut reordered = EventLog::in_memory();
    let t = Timestamp::from_date(domain::time::Date::from_ymd(2026, 1, 15).unwrap());
    reordered
        .append(market::codec::encode(
            &market::MarketEvent::ReturnsObserved {
                symbol: Symbol::new("UNRELATED"),
                return_: ReturnRate::new(rust_decimal::Decimal::ZERO),
            },
            EventId::new(),
            t,
            t,
            actor(),
        ))
        .unwrap();
    for row in result.log.iter() {
        reordered.append(row.clone()).unwrap();
    }
    assert_eq!(
        CurrencyPath::replay(&reordered, &result.realized_price_level_by_month, policy()).unwrap(),
        result.currency.unwrap()
    );
}

#[test]
fn forward_currency_assumptions_use_months_with_observed_fx_changes() {
    let column = |name: &str, values: &[f64]| sim::Column::Sampled {
        symbol: Symbol::new(name),
        series: values
            .iter()
            .map(|v| ReturnRate::new(rust_decimal::Decimal::from_f64_retain(*v).unwrap()))
            .collect(),
    };
    let mut columns = vec![
        // The first FX level has no predecessor. Its contemporaneous inflation
        // must be excluded from forecasts just as it is from sampled paths.
        column(sim::inflation::US_CONTRACT, &[0.5, 0.01, -0.01]),
        column(sim::inflation::CA_CONTRACT, &[0.9, 0.02, 0.]),
        column("SYNTH_CADUSD", &[1.3, 1.4, 1.5]),
    ];
    let p = CurrencyPolicy::from_shared_calendar(0.73, &columns).unwrap();
    assert_eq!(p.initial_cad_to_usd, 0.73);
    assert_eq!(p.expected_us_inflation_annual, 0.);
    assert!((p.expected_ca_inflation_annual - (1.01_f64.powi(12) - 1.)).abs() < 1e-12);
    columns[1] = column(sim::inflation::CA_CONTRACT, &[0.02]);
    assert!(CurrencyPolicy::from_shared_calendar(0.73, &columns).is_err());
    columns.remove(1);
    assert!(CurrencyPolicy::from_shared_calendar(0.73, &columns).is_err());
}
