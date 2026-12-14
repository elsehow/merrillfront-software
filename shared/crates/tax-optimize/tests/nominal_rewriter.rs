//! Synthetic complete settlement paths: no household data or study futures.
use cashflow::{CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet, YearMonth};
use domain::{
    AccountType,
    currency::{CAD, Currency, CurrencyFacet, USD},
    id::{AccountId, EventId, HouseholdId, MemberId, RecurringId},
    time::{Date, Timestamp},
};
use events::{Actor, EventLog, StrategyId, SystemActor};
use rust_decimal::Decimal;
use sim::strategy::Strategy;
use sim::tax_state::TaxForecast;
use sim::{
    Action, ActionRewriter, FrozenDriver, MCRunner, MockSampler, PortfolioState, ReplayChain,
    SimView, StrategyView,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use tax::{
    AnnualReturn, Jurisdiction, TaxYear, lines,
    numeraire::{NominalAnnualReturn, PriceLevel, TableIndices},
    us::{federal::FilingStatus, loss_carryover::UsCapitalLossCarryover},
};
use tax_optimize::{
    TaxSettlementRewriter,
    settlement_rewriter::{AnnualOpeningTableIndex, TableAmendment},
    threader::NominalYearThreader,
};

fn ts(y: i32, m: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, 1).unwrap())
}
fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}
fn inflation(t: Timestamp) -> f64 {
    match (t.year(), t.month()) {
        (2027, 10) => 0.25,
        (2027, 11) => -0.2,
        (2028, 1) => 0.5,
        (2029, 1) => -0.2,
        _ => 0.,
    }
}
fn facets(nominal: bool) -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: if nominal {
            PathDependenceFacet::Nominal
        } else {
            PathDependenceFacet::Independent
        },
        tax: TaxFacet::EmploymentSalary,
        social_insurance: cashflow::SocialInsuranceFacet::None,
        currency: CurrencyFacet::Usd,
    }
}
fn prior(nominal: bool, prepaid: i64) -> (EventLog, AccountId, MemberId) {
    prior_with_cash(nominal, prepaid, 200_000.)
}
fn prior_with_cash(nominal: bool, prepaid: i64, cash: f64) -> (EventLog, AccountId, MemberId) {
    let (account, member, household) = (AccountId::new(), MemberId::new(), HouseholdId::new());
    let mut log = EventLog::in_memory();
    let start = ts(2027, 10);
    log.append(plan::codec::household::encode(
        &plan::HouseholdEvent::Founded {
            id: household,
            founding_member: member,
        },
        EventId::new(),
        start,
        start,
        actor(),
    ))
    .unwrap();
    // 60 at the end of 2027, as in `reference`.
    testkit::append_births(
        &mut log,
        &[(member, Date::from_ymd(1967, 1, 1).unwrap())],
        start,
    );
    for event in [
        portfolio::AccountEvent::Opened {
            id: account,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
            account_type: AccountType::Cash,
            brokerage: None,
            opened_at: start.date(),
            currency: CurrencyFacet::Usd,
        },
        portfolio::AccountEvent::Contributed {
            id: account,
            amount: Currency::<USD>::from_f64(cash),
            source: None,
        },
    ] {
        log.append(portfolio::build_account_event(
            &event,
            EventId::new(),
            start,
            actor(),
        ))
        .unwrap();
    }
    for event in [
        CashflowEvent::RecurringIncomeStarted {
            id: RecurringId::new(),
            category: "salary".into(),
            member,
            amount_per_period: Currency::<USD>::from_f64(10_000.),
            period: cashflow::event::Period::Monthly,
            start: start.date(),
            end: Some(ts(2028, 12).date()),
            facets: facets(nominal),
        },
        CashflowEvent::TaxYearOpening {
            as_of: start.date(),
            income: vec![],
            provenance: "synthetic opening prepayment".into(),
            tax_paid_usd: Currency::new(Decimal::from(prepaid)),
            tax_paid_cad: BTreeMap::new(),
        },
    ] {
        log.append(cashflow::codec::encode(
            &event,
            EventId::new(),
            start,
            start,
            actor(),
        ))
        .unwrap();
    }
    (log, account, member)
}

struct SaveIncome {
    saved_fraction: f64,
}
impl Strategy for SaveIncome {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("nominal-test-save-income".into())
    }
    fn init_path<V: StrategyView>(&self, _: &V, _: u64) {}
    fn act<V: StrategyView>(&self, _: &V, _: &(), _: Timestamp, _: u64) -> Vec<Action> {
        vec![]
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        mut book: PortfolioState,
        _: &(),
        _: &[Action],
        view: &V,
        now: Timestamp,
    ) -> PortfolioState {
        if view.household().n_alive_members() == 0 {
            return book;
        }
        let income = view
            .cashflow()
            .net_income_at_mfn(cashflow::MfnWindow::from_origin(
                YearMonth::from_date(now.date()),
                1,
            ))[0];
        let account = *book.account_ids().next().unwrap();
        book.credit_usd_to_account(&account, income * self.saved_fraction, now.date());
        book.grow_with_nominal_contracts(0., 0., inflation(now), &BTreeMap::new());
        book
    }
}
struct ObserveForecast {
    tax: TaxSettlementRewriter,
    forecasts: Arc<Mutex<Vec<TaxForecast>>>,
}
impl ActionRewriter for ObserveForecast {
    fn needs_cashflow_prices(&self) -> bool {
        self.tax.needs_cashflow_prices()
    }
    fn project_tax(
        &mut self,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Result<Option<TaxForecast>, sim::Refused> {
        // At the next turn's entry, all previous payment actions have been
        // applied. The source may already include this turn's new observations;
        // restoring the recorded prefix must leave that suffix unconsumed.
        let binding = "a".repeat(64);
        let bytes = serde_json::to_vec(&self.tax.archive(&binding).unwrap()).unwrap();
        let checkpoint = serde_json::from_slice(&bytes).unwrap();
        self.tax
            .restore_checkpoint(&checkpoint, view.log(), &binding)
            .unwrap();
        let forecast = self.tax.project_tax(view, now)?;
        if let Some(f) = &forecast {
            self.forecasts.lock().unwrap().push(f.clone());
        }
        Ok(forecast)
    }
    fn rewrite(&mut self, actions: Vec<Action>, view: &SimView<'_>, now: Timestamp) -> Vec<Action> {
        self.tax.rewrite(actions, view, now)
    }
    fn settle(
        &mut self,
        actions: Vec<Action>,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Result<Vec<Action>, sim::Refused> {
        self.tax.settle(actions, view, now)
    }
}
fn carry() -> UsCapitalLossCarryover {
    UsCapitalLossCarryover::new(Currency::from_f64(10_000.), Currency::zero())
}
fn run(
    nominal: bool,
    rate: f64,
    prepaid: i64,
) -> (
    sim::runner::PathResult,
    sim::runner::PathResult,
    Vec<TaxForecast>,
) {
    run_with_funding(nominal, rate, prepaid, 200_000., 1.)
}
fn run_with_funding(
    nominal: bool,
    rate: f64,
    prepaid: i64,
    cash: f64,
    saved_fraction: f64,
) -> (
    sim::runner::PathResult,
    sim::runner::PathResult,
    Vec<TaxForecast>,
) {
    run_scenario(
        nominal,
        rate,
        prepaid,
        cash,
        saved_fraction,
        Scenario::Survives,
    )
}
#[derive(Clone, Copy)]
enum Scenario {
    Survives,
    MovingFx,
    JanuaryDeath,
    Revision { amount: i64 },
    TableAmendment,
    Modeled,
}

fn table_amendment() -> TableAmendment {
    TableAmendment {
        announced: Date::from_ymd(2029, 2, 15).unwrap(),
        affected_year: 2027,
        indices: TableIndices {
            ca: PriceLevel::new(Decimal::new(5, 1)).unwrap(),
            bc: Some(PriceLevel::BASE),
            ..TableIndices::BASE
        },
    }
}

fn run_scenario(
    nominal: bool,
    rate: f64,
    prepaid: i64,
    cash: f64,
    saved_fraction: f64,
    scenario: Scenario,
) -> (
    sim::runner::PathResult,
    sim::runner::PathResult,
    Vec<TaxForecast>,
) {
    let (mut prior, account, member) = prior_with_cash(nominal, prepaid, cash);
    if matches!(scenario, Scenario::Modeled) {
        let mut dated = EventLog::in_memory();
        for env in prior.iter() {
            if let Ok(mut event @ CashflowEvent::RecurringIncomeStarted { .. }) =
                cashflow::codec::decode(env)
            {
                if let CashflowEvent::RecurringIncomeStarted { facets, .. } = &mut event {
                    facets.currency = CurrencyFacet::Cad;
                    facets.social_insurance = cashflow::SocialInsuranceFacet::CaCppEiEmployee;
                }
                dated
                    .append(cashflow::codec::encode(
                        &event,
                        env.id,
                        env.occurred_at,
                        env.recorded_at,
                        actor(),
                    ))
                    .unwrap();
            } else {
                dated.append(env.clone()).unwrap();
            }
        }
        prior = dated;
    }
    let turns: Vec<_> = (0..if matches!(scenario, Scenario::JanuaryDeath) {
        4
    } else if matches!(scenario, Scenario::TableAmendment) {
        19
    } else if matches!(scenario, Scenario::Revision { .. }) {
        18
    } else {
        16
    })
        .map(|i| {
            let month = 9 + i;
            ts(2027 + month / 12, (month % 12 + 1) as u32)
        })
        .collect();
    let emissions: Vec<Vec<_>> = turns
        .iter()
        .map(|t| {
            let mut market = vec![(
                sim::inflation::US_CONTRACT,
                Decimal::try_from(inflation(*t)).unwrap(),
            )];
            if matches!(scenario, Scenario::MovingFx | Scenario::Modeled) {
                market.push((
                    "SYNTH_CADUSD",
                    match t.year() {
                        2027 => Decimal::new(125, 2),
                        2028 => Decimal::from(2),
                        _ => Decimal::new(16, 1),
                    },
                ));
            }
            let mut records: Vec<_> = market
                .into_iter()
                .map(|(symbol, value)| {
                    market::codec::encode(
                        &market::MarketEvent::ReturnsObserved {
                            symbol: domain::symbol::Symbol::new(symbol),
                            return_: domain::rate::ReturnRate::new(value),
                        },
                        EventId::new(),
                        *t,
                        *t,
                        actor(),
                    )
                })
                .collect();
            if matches!(scenario, Scenario::Modeled) && *t == ts(2028, 11) {
                let mut facets = facets(true);
                facets.category = CategoryFacet::TaxObservation;
                facets.tax = TaxFacet::OrdinaryInterest;
                records.push(cashflow::codec::encode_accounted(
                    &CashflowEvent::IncomeObserved {
                        id: "invented-interest-without-payer".into(),
                        category: "interest".into(),
                        member,
                        amount: Currency::from_f64(100.),
                        at: t.date(),
                        facets,
                    },
                    cashflow::accounting::AccountingValuation::new(
                        Decimal::ONE,
                        Decimal::new(5, 1),
                    )
                    .unwrap(),
                    EventId::new(),
                    *t,
                    *t,
                    actor(),
                ));
            }
            if matches!(scenario, Scenario::JanuaryDeath) && *t == ts(2028, 1) {
                records.push(plan::codec::household::encode(
                    &plan::HouseholdEvent::MemberDeceased {
                        household: HouseholdId::new(),
                        member,
                        wealth_at_death: Currency::from_f64(cash),
                    },
                    EventId::new(),
                    *t,
                    *t,
                    actor(),
                ));
            }
            if let Scenario::Revision { amount } = scenario {
                let correction = *t == ts(2029, 2);
                if correction || *t == ts(2027, 12) || *t == ts(2028, 12) {
                    let mut f = facets(true);
                    f.category = CategoryFacet::TaxObservation;
                    f.tax = TaxFacet::RealizedGainCA;
                    f.currency = CurrencyFacet::Cad;
                    records.push(cashflow::codec::encode_accounted(
                        &CashflowEvent::IncomeObserved {
                            id: "synthetic-late-tax-fact".into(),
                            category: "capital_gains".into(),
                            member,
                            amount: Currency::new(Decimal::from(if correction {
                                amount
                            } else {
                                50_000
                            })),
                            at: if correction {
                                ts(2027, 12).date()
                            } else {
                                t.date()
                            },
                            facets: f,
                        },
                        // A source-priced NOMINAL correction must not acquire
                        // February's price or exchange-rate translation.
                        cashflow::accounting::AccountingValuation::new(
                            Decimal::from(2),
                            Decimal::new(7, 1),
                        )
                        .unwrap(),
                        EventId::new(),
                        *t,
                        *t,
                        actor(),
                    ));
                }
            }
            records
        })
        .collect();
    let driver = FrozenDriver::by_phase(73, turns.clone(), emissions.clone());
    let book =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), sim::NoStrategy, vec![], &prior)
            .unwrap()
            .run_path(&prior, 73)
            .portfolio_state;
    let rates = BTreeMap::from([(2027, rate), (2028, rate)]);
    let make = |forecast| {
        let constructor = if forecast {
            TaxSettlementRewriter::new_nominal_recording
        } else {
            TaxSettlementRewriter::new_nominal
        };
        let rewriter = constructor(
            BTreeMap::from([(account, AccountType::Cash)]),
            BTreeMap::new(),
            carry(),
            AnnualOpeningTableIndex {
                bc_indexation: Default::default(),
                opening_year: 2027,
                opening_index: PriceLevel::BASE.into(),
            },
        )
        .with_withholding_rates(rates.clone())
        .with_table_amendments(if matches!(scenario, Scenario::TableAmendment) {
            vec![table_amendment()]
        } else {
            vec![]
        })
        .unwrap()
        .with_tax_forecast(forecast)
        .with_forecast_sources(forecast.then(|| {
            Arc::new(sim::forecast_source::ForecastSources {
                start: turns[0],
                sources: vec![(
                    turns.len(),
                    sim::forecast_source::SourceTemplate::new(
                        &prior,
                        &prior,
                        &std::collections::HashMap::new(),
                        turns[0].date(),
                    )
                    .unwrap(),
                )],
            })
        }));
        if matches!(scenario, Scenario::Modeled) {
            rewriter.with_modeled_native_tax().unwrap()
        } else {
            rewriter
        }
    };
    let forecasts = Arc::new(Mutex::new(Vec::new()));
    let mut observing = ObserveForecast {
        tax: make(true),
        forecasts: forecasts.clone(),
    };
    let full = MCRunner::with_strategy_and_portfolio(
        MockSampler::by_phase(emissions.into_iter().flatten().collect()),
        SaveIncome { saved_fraction },
        turns.clone(),
        book.clone(),
    )
    .with_withholding_rates(rates.clone())
    .run_path_with_rewriter(&prior, 73, &mut observing)
    .unwrap();
    if matches!(scenario, Scenario::TableAmendment) {
        let binding = "a".repeat(64);
        let saved = observing.tax.archive(&binding).unwrap();
        let bytes = serde_json::to_vec(&saved).unwrap();
        let mut restored = make(true);
        restored
            .restore_checkpoint(&saved, &full.log, &binding)
            .unwrap();
        assert_eq!(
            serde_json::to_vec(&restored.archive(&binding).unwrap()).unwrap(),
            bytes
        );
    }
    // Replay doesn't request decision forecasts. Matching results establish that
    // the full runner's repeated forecasts did not consume live carryforwards.
    let replay = MCRunner::with_strategy_and_portfolio(
        ReplayChain::new([driver]),
        SaveIncome { saved_fraction },
        turns.clone(),
        book,
    )
    .with_withholding_rates(rates.clone())
    .with_compact_trade_log()
    .run_path_with_rewriter(&prior, 73, &mut make(false))
    .unwrap();
    // Replaying the sampler may change envelope IDs. The source valuation
    // of an accounting fact must survive unchanged, including corrections.
    let observations = |log: &EventLog| {
        log.iter()
            .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
            .map(|e| (e.schema_version, e.payload.clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(observations(&full.log), observations(&replay.log));
    let recorded = forecasts.lock().unwrap().clone();
    (full, replay, recorded)
}

#[test]
fn modeled_native_tax_runs_forecasts_withholding_and_dated_settlement() {
    let (full, replay, forecasts) = run_scenario(true, 0.08, 0, 200_000., 1., Scenario::Modeled);
    assert_eq!(full.portfolio_state, replay.portfolio_state);
    assert!(forecasts[0].compatibility.is_empty());
    assert!(
        forecasts[0]
            .years
            .iter()
            .any(|year| year.withheld.amount() > Decimal::ZERO)
    );
    assert!(forecasts.iter().any(|forecast| {
        forecast
            .compatibility
            .get(&2028)
            .is_some_and(|reason| reason.contains("payer"))
    }));
    let report = tax_optimize::nominal_report::replay_modeled(&full, &report_policy(0.08)).unwrap();
    assert_eq!(report.years.len(), 2);
    assert!(
        report.years[0]
            .assessed
            .native_taxes()
            .unwrap()
            .canada_due
            .amount()
            > Decimal::ZERO
    );
    assert!(report.years[0].withheld_nominal_usd.amount() > Decimal::ZERO);
    assert!(
        report.years[1]
            .assessed
            .compatibility_reason()
            .unwrap()
            .contains("payer")
    );
    assert!(report.unpaid_nominal_usd.amount().abs() < Decimal::new(1, 6));
}

#[test]
fn a_prior_year_table_amendment_is_unknown_until_the_next_month_and_settled_once() {
    let (path, replay, forecasts) =
        run_scenario(true, 0., 0, 200_000., 1., Scenario::TableAmendment);
    assert_eq!(path.portfolio_state, replay.portfolio_state);
    let original = reference(true, 0., 0)[&2027];
    let amended = tax_optimize::nominal_report::replay_amended(
        &path,
        &report_policy(0.),
        vec![table_amendment()],
    )
    .unwrap();
    let revised = amended
        .years
        .iter()
        .find(|assessment| assessment.year == 2027)
        .unwrap();
    let additional = revised.net_due_nominal_usd.amount() - original;
    assert!(additional > Decimal::ZERO);
    assert_eq!(revised.table_index, table_amendment().indices);

    let mut payments = BTreeMap::<Timestamp, Decimal>::new();
    for envelope in path.log.iter() {
        if let Ok((
            CashflowEvent::TaxPaid {
                year: cashflow::TaxYear(2027),
                amount,
                ..
            },
            Some(valuation),
        )) = cashflow::codec::decode_with_valuation(envelope)
        {
            *payments.entry(envelope.occurred_at).or_default() +=
                amount.amount() * valuation.usd_price_level();
        }
    }
    assert_eq!(
        payments.keys().copied().collect::<Vec<_>>(),
        [ts(2028, 1), ts(2029, 3)]
    );
    assert!((payments[&ts(2028, 1)] - original).abs() < Decimal::new(1, 6));
    assert!((payments[&ts(2029, 3)] - additional).abs() < Decimal::new(1, 6));

    let forecast = |month| {
        forecasts
            .iter()
            .find(|f| f.as_of == ts(2029, month))
            .unwrap()
    };
    assert!(forecast(2).years.iter().all(|year| year.year != 2027));
    let expected_forecast = forecast(3)
        .years
        .iter()
        .find(|year| year.year == 2027)
        .unwrap();
    assert!(
        (expected_forecast.net_due().amount()
            * path.realized_price_level_by_month[&YearMonth::new(2029, 2).unwrap()]
            - additional)
            .abs()
            < Decimal::new(1, 6)
    );
    assert!(forecast(4).years.iter().all(|year| year.year != 2027));
}
fn reference(nominal: bool, rate: f64, prepaid: i64) -> BTreeMap<i32, Decimal> {
    let member = MemberId::from_path_local(0, 0);
    let mut t = NominalYearThreader::new(BTreeMap::new(), carry()).with_household(
        tax::engine::Household::born_on(&[member], Date::from_ymd(1967, 1, 1).unwrap()),
    );
    [
        (2027, if nominal { 30_000 } else { 32_500 }),
        (2028, if nominal { 120_000 } else { 175_000 }),
    ]
    .into_iter()
    .map(|(year, income)| {
        // Independently assembled nominal annual totals from the known monthly
        // salary and price schedule, not the rewriter's cache or forecast.
        let mut us = AnnualReturn::<USD>::empty(TaxYear(year), Jurisdiction::Us);
        us.line_items.insert(
            lines::US_1040_LINE_1A.into(),
            Currency::new(Decimal::from(income)),
        );
        let mut ca = AnnualReturn::<CAD>::empty(TaxYear(year), Jurisdiction::Ca);
        ca.line_items.insert(
            lines::CA_T1_LINE_10100.into(),
            Currency::new(Decimal::from(income) / Decimal::new(73, 2)),
        );
        tax::engine::tally_form_lines(&mut us, member);
        tax::engine::tally_form_lines(&mut ca, member);
        let assessed = t
            .settle(
                &NominalAnnualReturn::from_nominal(us),
                &BTreeMap::from([(member, NominalAnnualReturn::from_nominal(ca))]),
                &BTreeSet::new(),
                FilingStatus::Single,
                tax::fx::pinned_cad_usd(),
                PriceLevel::BASE,
            )
            .unwrap();
        (
            year,
            assessed.as_nominal().total().amount()
                - Decimal::from(income) * Decimal::try_from(rate).unwrap()
                - if year == 2027 {
                    Decimal::from(prepaid)
                } else {
                    Decimal::ZERO
                },
        )
    })
    .collect()
}
fn verify(nominal: bool, rate: f64, prepaid: i64) {
    let (full, replay, forecasts) = run(nominal, rate, prepaid);
    assert_eq!(full.portfolio_state, replay.portfolio_state);
    let expected = reference(nominal, rate, prepaid);
    let mut observed = BTreeMap::<i32, Decimal>::new();
    for env in full.log.iter() {
        if let Ok((CashflowEvent::TaxPaid { year, amount, .. }, Some(v))) =
            cashflow::codec::decode_with_valuation(env)
        {
            *observed.entry(year.0).or_default() += amount.amount() * v.usd_price_level();
        }
        if let Ok((CashflowEvent::TaxRefunded { year, amount, .. }, Some(v))) =
            cashflow::codec::decode_with_valuation(env)
        {
            *observed.entry(year.0).or_default() -= amount.amount() * v.usd_price_level();
        }
    }
    for (year, due) in &expected {
        assert!(
            (observed[year] - due).abs() < Decimal::new(1, 6),
            "year{year}: observed {:?}, expected {due}",
            observed[year]
        );
        let month = ts(year + 1, 1);
        let f = forecasts.iter().find(|f| f.as_of == month).unwrap();
        let projected = f
            .years
            .iter()
            .find(|p| p.year == *year)
            .unwrap()
            .net_due()
            .amount();
        // January is decided at its opening, before its inflation is drawn
        // (+50% in 2028, -20% in 2029): the reserve is projected at the price
        // known then, December's, with no inflation expected. The payment is
        // at January's closing price (1.5 and 1.2), so the reserve misses by
        // January's own inflation.
        let decision_price = if *year == 2027 {
            Decimal::ONE
        } else {
            Decimal::new(15, 1)
        };
        assert!(
            (projected * decision_price - due).abs() < Decimal::new(1, 6),
            "January reserve uses the prices known when January is decided: \
             projected {projected}, due {due}"
        );
    }
    for path in [&full, &replay] {
        let report = tax_optimize::nominal_report::replay(path, &report_policy(rate)).unwrap();
        assert_eq!(report.years.len(), 2);
        assert!(report.unpaid_nominal_usd.amount().abs() < Decimal::new(1, 6));
        assert_eq!(path.portfolio_state.unpaid_tax_usd(), 0.);
        for row in &report.years {
            assert!(
                (row.net_due_nominal_usd.amount() - expected[&row.year]).abs() < Decimal::new(1, 6)
            );
            assert!(
                (row.cash_paid_nominal_usd.amount()
                    - row.cash_refunded_nominal_usd.amount()
                    - expected[&row.year])
                    .abs()
                    < Decimal::new(1, 6)
            );
        }
    }
    let mut price = 1.;
    let mut saved = 0.;
    for i in 0..15 {
        let month = 9 + i;
        let date = ts(2027 + month / 12, (month % 12 + 1) as u32);
        saved += 10_000. * (1. - rate) / if nominal { price } else { 1. };
        price *= 1. + inflation(date);
    }
    let due_2027: f64 = expected[&2027].to_string().parse().unwrap();
    let due_2028: f64 = expected[&2028].to_string().parse().unwrap();
    let expected_cash = 200_000. + saved - due_2027 / 1.5 - due_2028 / 1.2;
    assert!((full.portfolio_state.total_balance() - expected_cash).abs() < 1e-6);
}
#[test]
fn real_salary_tax_withholding_and_payment_inflation_conserve_nominal_dollars() {
    verify(false, 0.1, 2_000);
}
#[test]
fn nominal_contract_is_not_reinflated_and_excess_withholding_is_refunded() {
    verify(true, 0.75, 5_000);
}

#[test]
fn late_loss_reassesses_prior_years_and_carryforwards_without_refunding_unpaid_taxes() {
    for cash in [0., 5_000., 200_000.] {
        let (full, replay, forecasts) = run_scenario(
            true,
            0.,
            0,
            cash,
            0.,
            Scenario::Revision { amount: -100_000 },
        );
        assert!(
            (full.portfolio_state.net_worth_f64() - replay.portfolio_state.net_worth_f64()).abs()
                < 1e-6
        );
        for path in [&full, &replay] {
            // Independent completed-log replay starts with the original banks,
            // assembles the final corrected returns once, and checks actual cash
            // plus each year's outstanding debt against those final liabilities.
            let report = tax_optimize::nominal_report::replay(path, &report_policy(0.)).unwrap();
            assert_eq!(report.years.len(), 2);
            assert!(
                report.years[0]
                    .ca_loss_banks_nominal
                    .values()
                    .any(|b| b.balance().amount() == Decimal::from(25_000))
            );
            assert!(
                report.years[1]
                    .ca_loss_banks_nominal
                    .values()
                    .all(|b| b.balance().amount() == Decimal::ZERO)
            );
            if cash == 0. {
                assert_eq!(report.refunds_real_usd.amount(), Decimal::ZERO);
                assert_eq!(report.payments_real_usd.amount(), Decimal::ZERO);
                assert!(report.unpaid_nominal_usd.amount() > Decimal::ZERO);
            } else if cash == 200_000. {
                assert!(report.refunds_real_usd.amount() > Decimal::ZERO);
                assert!(report.unpaid_nominal_usd.amount().abs() < Decimal::new(1, 6));
                // Both bills remain positive: a refund is nevertheless due
                // because the now-smaller bills had already been paid.
                assert!(
                    report
                        .years
                        .iter()
                        .all(|y| y.net_due_nominal_usd.amount() > Decimal::ZERO)
                );
            }
            assert!(!path.log.iter().any(|e| e.occurred_at == ts(2029, 3)
                && matches!(
                    cashflow::codec::decode(e),
                    Ok(CashflowEvent::TaxRefunded { .. })
                )));
        }
        // February is decided before its correction is drawn: its forecast
        // revises no earlier year. February's settlement, after the draw,
        // reassesses both (the reports above), so March's sees none either.
        let february = forecasts.iter().find(|f| f.as_of == ts(2029, 2)).unwrap();
        assert!(february.years.iter().all(|y| y.year >= 2029));
        let march = forecasts.iter().find(|f| f.as_of == ts(2029, 3)).unwrap();
        assert!(march.years.iter().all(|y| y.year >= 2029));
    }
}

#[test]
fn late_positive_correction_collects_only_the_additional_original_year_bill_once() {
    let (full, replay, forecasts) = run_scenario(
        true,
        0.,
        0,
        200_000.,
        0.,
        Scenario::Revision { amount: 100_000 },
    );
    for path in [&full, &replay] {
        let report = tax_optimize::nominal_report::replay(path, &report_policy(0.)).unwrap();
        assert!(report.unpaid_nominal_usd.amount().abs() < Decimal::new(1, 6));
        let mut months = BTreeSet::new();
        for env in path.log.iter() {
            if let Ok(CashflowEvent::TaxPaid { year, paid_at, .. }) = cashflow::codec::decode(env)
                && year.0 == 2027
            {
                months.insert((paid_at.year(), paid_at.month()));
            }
        }
        assert_eq!(months, BTreeSet::from([(2028, 1), (2029, 2)]));
        assert_eq!(report.refunds_real_usd.amount(), Decimal::ZERO);
    }
    // February is decided before its correction is drawn: its forecast does
    // not reopen 2027. February's settlement, after the draw, collects the
    // additional bill (the payment months above).
    let february = forecasts.iter().find(|f| f.as_of == ts(2029, 2)).unwrap();
    assert!(february.years.iter().all(|y| y.year != 2027));
}

fn terminal_case(mismatched_prices: bool) {
    let (original, account, member) = prior(false, 2_000);
    let mut log = EventLog::in_memory();
    for env in original
        .iter()
        .filter(|e| e.variant != "CashflowEvent::RecurringIncomeStarted")
    {
        log.append(env.clone()).unwrap();
    }
    let observed = ts(2027, 11);
    let mut f = facets(false);
    f.category = CategoryFacet::TaxObservation;
    f.tax = TaxFacet::OrdinaryInterest;
    let event = CashflowEvent::IncomeObserved {
        id: "source-interest".into(),
        category: "interest".into(),
        member,
        amount: Currency::<USD>::from_f64(100_000.),
        at: observed.date(),
        facets: f,
    };
    log.append(cashflow::codec::encode_accounted(
        &event,
        cashflow::accounting::AccountingValuation::new(Decimal::from(2), Decimal::new(73, 2))
            .unwrap(),
        EventId::new(),
        observed,
        observed,
        actor(),
    ))
    .unwrap();
    let now = ts(2028, 1);
    log.append(plan::codec::household::encode(
        &plan::HouseholdEvent::MemberDeceased {
            household: HouseholdId::new(),
            member,
            wealth_at_death: Currency::from_f64(200_000.),
        },
        EventId::new(),
        now,
        now,
        actor(),
    ))
    .unwrap();
    let mut book =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), sim::NoStrategy, vec![], &log)
            .unwrap()
            .run_path(&log, 73)
            .portfolio_state;
    book.grow_with_nominal_contracts(0., 0., 0.25, &BTreeMap::new());
    let market = market::MarketState::empty();
    let cashflow = cashflow::CashflowState::empty();
    let preference = preference::PreferenceSnapshot::default();
    let household = sim::HouseholdSnapshot::empty();
    let tax = sim::TaxState::default();
    let horizon = domain::time::TimeRange::new(ts(2027, 10), 60);
    let view = SimView::new(
        &log,
        &book,
        &market,
        &cashflow,
        &preference,
        &household,
        &tax,
        &horizon,
    )
    .with_price_level_series(Some((
        BTreeMap::from([(
            YearMonth::from_date(now.date()),
            if mismatched_prices {
                Decimal::ONE
            } else {
                Decimal::new(125, 2)
            },
        )]),
        Decimal::new(125, 2),
    )));
    let mut rewriter = TaxSettlementRewriter::new_nominal(
        BTreeMap::from([(account, AccountType::Cash)]),
        BTreeMap::new(),
        carry(),
        AnnualOpeningTableIndex {
            bc_indexation: Default::default(),
            opening_year: 2027,
            opening_index: PriceLevel::BASE.into(),
        },
    )
    .with_tax_forecast(true);
    let forecast = rewriter.project_tax(&view, now).unwrap().unwrap();
    assert_eq!(
        forecast.years.iter().map(|y| y.year).collect::<Vec<_>>(),
        vec![2027, 2028]
    );
    let actions = rewriter.settle(vec![], &view, now).unwrap();
    let nominal_due: Decimal = actions
        .iter()
        .filter_map(|a| match a {
            Action::ExogenousDebit {
                kind: sim::action::ExogenousDebitKind::NominalTax { payments },
                ..
            } => Some(
                payments
                    .iter()
                    .map(|p| p.amount_nominal_usd.amount())
                    .sum::<Decimal>(),
            ),
            _ => None,
        })
        .sum();
    assert!(nominal_due > Decimal::ZERO);
    let forecast_due: Decimal = forecast.years.iter().map(|y| y.net_due().amount()).sum();
    assert!(
        (forecast_due * Decimal::new(125, 2) - nominal_due).abs() < Decimal::new(1, 6),
        "terminal payment has no intervening growth"
    );
    assert!(
        rewriter.settle(vec![], &view, now).unwrap().is_empty(),
        "settlement is once only"
    );
}

#[test]
fn january_last_death_settles_both_years_without_forecasting_post_death_prices() {
    terminal_case(false);
}

#[test]
#[should_panic(expected = "nominal accounting and cashflow opening prices disagree")]
fn inconsistent_book_and_cashflow_prices_fail_closed() {
    terminal_case(true);
}

fn report_policy(rate: f64) -> tax_optimize::nominal_report::NominalReportPolicy {
    tax_optimize::nominal_report::NominalReportPolicy {
        table_index: AnnualOpeningTableIndex {
            bc_indexation: Default::default(),
            opening_year: 2027,
            opening_index: PriceLevel::BASE.into(),
        },
        withholding_rates: BTreeMap::from([(2027, rate), (2028, rate)]),
        initial_ca_loss_banks: BTreeMap::new(),
        initial_us_carryover: carry(),
        tax_fx_pinned: false,
    }
}

#[test]
fn report_requires_actual_refund_receipts_not_just_intended_actions() {
    let (mut path, _, _) = run(true, 0.75, 5_000);
    let mut incomplete = EventLog::in_memory();
    for env in path
        .log
        .iter()
        .filter(|e| e.variant != "CashflowEvent::TaxRefunded")
    {
        incomplete.append(env.clone()).unwrap();
    }
    path.log = incomplete;
    let error = tax_optimize::nominal_report::replay(&path, &report_policy(0.75)).unwrap_err();
    assert!(
        error.to_string().contains("payment/refund does not match"),
        "{error}"
    );
}

#[test]
fn report_rejects_missing_payment_cash_and_inconsistent_account_clock() {
    let (mut path, _, _) = run(false, 0.1, 2_000);
    let mut incomplete = EventLog::in_memory();
    for env in path
        .log
        .iter()
        .filter(|e| e.variant != "CashflowEvent::TaxPaid")
    {
        incomplete.append(env.clone()).unwrap();
    }
    path.log = incomplete;
    let error = tax_optimize::nominal_report::replay(&path, &report_policy(0.1)).unwrap_err();
    assert!(
        error.to_string().contains("unpaid assessments differ"),
        "{error}"
    );
    *path
        .realized_price_level_by_month
        .last_entry()
        .unwrap()
        .get_mut() = Decimal::from(99);
    assert!(matches!(
        tax_optimize::nominal_report::replay(&path, &report_policy(0.1)),
        Err(tax_optimize::nominal_report::NominalReportError::AccountingClockMismatch)
    ));
}

#[test]
fn report_separates_partial_cash_payment_from_unpaid_assessment() {
    // The synthetic strategy spends current earnings and keeps only $100 in
    // the account. Assessment remains based on all salary actually received.
    let (full, replay, _) = run_with_funding(false, 0., 0, 100., 0.);
    assert_eq!(full.portfolio_state, replay.portfolio_state);
    let expected = reference(false, 0., 0);
    for path in [&full, &replay] {
        let report = tax_optimize::nominal_report::replay(path, &report_policy(0.)).unwrap();
        assert!(report.payments_real_usd.amount() > Decimal::ZERO);
        assert!(report.unpaid_nominal_usd.amount() > Decimal::ZERO);
        for row in &report.years {
            assert!(
                (row.net_due_nominal_usd.amount() - expected[&row.year]).abs() < Decimal::new(1, 6)
            );
            assert!(
                (row.cash_paid_nominal_usd + row.unpaid_nominal_usd - row.net_due_nominal_usd)
                    .amount()
                    .abs()
                    < Decimal::new(5, 3)
            );
        }
        assert!(
            (report.payments_real_usd.amount() - Decimal::from(100)).abs() < Decimal::new(1, 6)
        );
    }
}

#[test]
fn completed_report_uses_each_assessment_date_fx_not_the_final_path_rate() {
    let (full, replay, _) = run_scenario(false, 0.1, 2_000, 200_000., 1., Scenario::MovingFx);
    assert_eq!(full.portfolio_state, replay.portfolio_state);
    for path in [&full, &replay] {
        let report = tax_optimize::nominal_report::replay(path, &report_policy(0.1)).unwrap();
        assert_eq!(
            report
                .years
                .iter()
                .map(|y| y.settlement_cad_to_usd)
                .collect::<Vec<_>>(),
            vec![Decimal::new(5, 1), Decimal::new(625, 3)]
        );
        assert!(report.unpaid_nominal_usd.amount().abs() < Decimal::new(1, 6));
    }
}

#[test]
fn completed_report_reconciles_both_january_death_assessments_without_extra_growth() {
    let (full, replay, _) = run_scenario(false, 0.1, 2_000, 200_000., 1., Scenario::JanuaryDeath);
    assert_eq!(full.portfolio_state, replay.portfolio_state);
    for path in [&full, &replay] {
        let report = tax_optimize::nominal_report::replay(path, &report_policy(0.1)).unwrap();
        assert_eq!(
            report.years.iter().map(|y| y.year).collect::<Vec<_>>(),
            vec![2027, 2028]
        );
        assert!(report.years.iter().all(|y| y.assessed_at == ts(2028, 1)));
        assert_eq!(
            path.portfolio_state
                .accounting_valuation()
                .usd_price_level(),
            Decimal::ONE
        );
        assert!(report.unpaid_nominal_usd.amount().abs() < Decimal::new(1, 6));
    }
}
