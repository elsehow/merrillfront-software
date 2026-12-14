//! Deterministic native-runner checks: no household Monte Carlo or external data.
use cashflow::{
    CashflowEvent, CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, TaxFacet,
};
use domain::{
    AccountType,
    currency::{Currency, USD},
    id::{AccountId, EventId, HouseholdId, MemberId, RecurringId},
    sex::Sex,
};
use events::EventLog;
use sim::{MCRunner, PortfolioState, action::Action};
use std::collections::BTreeMap;
use strategy::conditional_plan::{
    Assumptions, Forecast, ForecastPolicy,
    native::NativePolicy,
    schedule::{Actor, Schedule, Stretch},
};
use tax_optimize::{
    ChainedRewriter, SequencerRewriter, TaxSettlementRewriter, sequencing::TaxAwareSequencer,
};
use testkit::{
    MonthlyExpense, append_birthed, append_founded, append_recurring_expense, essential_usd_facets,
    ingest_actor, ts, ymd,
};

#[path = "conditional_native/policy_archive.rs"]
mod policy_archive;
#[path = "conditional_native/runner_checkpoint.rs"]
mod runner_checkpoint;

fn prepared(income: f64, essential: f64, months: usize) -> ForecastPolicy {
    ForecastPolicy::new(
        Forecast {
            income: vec![income; months],
            essential: vec![essential; months],
            flexible: vec![0.; months],
        },
        100_000.,
        Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
    )
    .unwrap()
}
fn schedule(p: &ForecastPolicy) -> Schedule<'_> {
    Schedule::new(
        Actor {
            policy: p,
            housing: None,
        },
        vec![],
    )
    .unwrap()
}
fn log(income: i64, essential: i64, tax: TaxFacet) -> EventLog {
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    let actor = ingest_actor();
    let at = ts(2026, 1);
    append_founded(&mut log, HouseholdId::new(), member, at, &actor);
    append_birthed(&mut log, member, ymd((1971, 1, 1)), Sex::Male, at, &actor);
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer: member,
            amount: essential,
            category: "essential",
            start: at.date(),
            end: None,
            facets: essential_usd_facets(),
        },
        at,
        &actor,
    );
    let ev = CashflowEvent::RecurringIncomeStarted {
        id: RecurringId::new(),
        category: "salary".into(),
        member,
        amount_per_period: Currency::<USD>::from_f64(income as f64),
        period: cashflow::Period::Monthly,
        start: at.date(),
        end: None,
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance: Default::default(),
            currency: CurrencyFacet::Usd,
        },
    };
    log.append(cashflow::codec::encode(&ev, EventId::new(), at, at, actor))
        .unwrap();
    log
}
fn run(
    schedule: Schedule<'_>,
    log: &EventLog,
    book: PortfolioState,
    months: usize,
    withholding: f64,
    settlement: bool,
) -> sim::runner::PathResult {
    run_mode(schedule, log, book, months, withholding, settlement, false)
}
#[allow(clippy::too_many_arguments)]
fn run_mode(
    schedule: Schedule<'_>,
    log: &EventLog,
    book: PortfolioState,
    months: usize,
    withholding: f64,
    settlement: bool,
    observed: bool,
) -> sim::runner::PathResult {
    let types = book
        .accounts()
        .map(|(id, a)| (*id, a.account_type))
        .collect::<BTreeMap<_, _>>();
    let policy = NativePolicy::new(schedule, ts(2026, 1)).unwrap();
    let policy = if observed {
        policy.with_observed_forecast(settlement).unwrap()
    } else {
        policy
    };
    let runner = MCRunner::with_strategy_and_portfolio(
        testkit::block1_sampler(
            testkit::flat_series(0., 0., 0., 0.),
            ts(2026, 1),
            "conditional-native",
        ),
        policy,
        test_support::monthly_turns((2026, 1), months),
        book,
    )
    .with_withholding_rates(BTreeMap::from([(2026, withholding), (2027, withholding)]))
    .with_rebalance_policy(1.0, 1);
    let seq = SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types.clone());
    if settlement {
        let tax = TaxSettlementRewriter::new(types, BTreeMap::new(), Default::default())
            .with_withholding_rates(BTreeMap::from([(2026, withholding), (2027, withholding)]))
            .with_tax_forecast(observed)
            .with_consumption_funding(observed);
        runner
            .run_path_with_rewriter(log, 42, &mut ChainedRewriter::new(seq, tax))
            .unwrap()
    } else {
        runner
            .run_path_with_rewriter(log, 42, &mut { seq })
            .unwrap()
    }
}
fn actions(result: &sim::runner::PathResult) -> Vec<Action> {
    result
        .log
        .iter()
        .filter_map(|e| sim::action::codec::decode(e).ok())
        .collect()
}

#[test]
fn continued_reference_matches_the_next_native_month_and_preserves_a_wealth_surprise() {
    use strategy::conditional_plan::{
        native::{NativeSpec, NativeSpending, PreparedNative},
        reference::Refresh,
    };
    let mut prior = log(0, 100, TaxFacet::TaxFree);
    let member = sim::HouseholdSnapshot::from_log(&prior)
        .unwrap()
        .sorted_alive_member_ids()[0];
    let mut facets = essential_usd_facets();
    facets.category = CategoryFacet::Discretionary;
    append_recurring_expense(
        &mut prior,
        MonthlyExpense {
            payer: member,
            amount: 300,
            category: "travel",
            start: ymd((2026, 1, 1)),
            end: None,
            facets,
        },
        ts(2026, 1),
        &ingest_actor(),
    );
    let prepare = |months, wealth| {
        PreparedNative::new(NativeSpec {
            schema_version: 1,
            // Explicit library capture below; no CLI input admission is claimed.
            accounted_reference: false,
            spending: NativeSpending::Tpaw,
            accounting: None,
            market_forecast: None,
            dated_market_forecast: None,
            expected_wealth_usd: wealth,
            assumptions: Assumptions {
                gamma: 0.79,
                stock_monthly: 0.004,
                bond_monthly: 0.001,
                stock_annual_log_variance: 0.03,
            },
            own: Forecast {
                income: vec![0.; months],
                essential: vec![100.; months],
                flexible: vec![300.; months],
            },
            own_source: None,
            shared: vec![],
            housing: None,
        })
        .unwrap()
    };
    let book = PortfolioState::new(10_000., 0.6);
    let rewriter = |book: &PortfolioState| {
        let types = book
            .accounts()
            .map(|(id, a)| (*id, a.account_type))
            .collect::<BTreeMap<_, _>>();
        ChainedRewriter::new(
            SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types.clone()),
            TaxSettlementRewriter::new(types.clone(), BTreeMap::new(), Default::default())
                .with_tax_forecast(true)
                .with_consumption_funding(true),
        )
    };
    fn runner<'a>(
        policy: NativePolicy<'a>,
        start_month: u32,
        months: usize,
        book: PortfolioState,
    ) -> MCRunner<sim::BlockBootstrapSampler, policy_archive::RestoringPolicy<'a>> {
        MCRunner::with_strategy_and_portfolio(
            testkit::block1_sampler(
                testkit::flat_series(0., 0., 0., 0.),
                ts(2026, start_month),
                "reference-refresh",
            ),
            policy_archive::RestoringPolicy {
                base: policy,
                enabled: true,
            },
            test_support::monthly_turns((2026, start_month), months),
            book,
        )
    }
    let original = prepare(24, 10_000.);
    let binding = "a".repeat(64);
    let capture = original
        .policy(ts(2026, 1))
        .unwrap()
        .with_observed_forecast(true)
        .unwrap()
        .capture_accounted_reference(binding.clone())
        .unwrap();
    let (captured, state) = runner(capture, 1, 24, book.clone())
        .run_path_with_rewriter_and_state(&prior, 42, &mut rewriter(&book))
        .unwrap();
    let reference = state.into_inner().into_accounted_reference().unwrap();
    let opening = reference.financial_wealth()[1];
    let spending = |result: &sim::runner::PathResult| {
        actions(result)
            .iter()
            .filter_map(|a| match a {
                Action::Withdrawal(w) => Some(
                    w.essential.to_f64_lossy()
                        + w.flexible.to_f64_lossy()
                        + w.discretionary.to_f64_lossy(),
                ),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let original_spending = spending(&captured);
    assert_eq!(original_spending.len(), 24);
    let refresh = Refresh {
        original_month: cashflow::YearMonth::new(2026, 1).unwrap(),
        current_month: cashflow::YearMonth::new(2026, 2).unwrap(),
        current_usd_per_original_usd: 1.,
    };
    for actual in [opening, opening * 0.8] {
        let remaining = prepare(23, actual);
        let continued = remaining
            .policy(ts(2026, 2))
            .unwrap()
            .with_observed_forecast(true)
            .unwrap()
            .with_continued_reference(&binding, reference.clone(), refresh)
            .unwrap();
        let current_book = PortfolioState::new(actual, 0.6);
        let result = runner(continued, 2, 23, current_book.clone())
            .run_path_with_rewriter(&prior, 42, &mut rewriter(&current_book))
            .unwrap();
        let observed = spending(&result);
        assert_eq!(observed.len(), 23);
        if actual == opening {
            assert!(
                (observed[0] - original_spending[1]).abs() < 0.01,
                "refresh changed the native next-month decision: {observed:?} vs {original_spending:?}"
            );
        } else {
            assert!(
                observed[0] < original_spending[1],
                "actual wealth loss must still affect spending"
            );
            let fresh = remaining
                .policy(ts(2026, 2))
                .unwrap()
                .with_observed_forecast(true)
                .unwrap()
                .capture_accounted_reference("b".repeat(64))
                .unwrap();
            let rebuilt = runner(fresh, 2, 23, current_book.clone())
                .run_path_with_rewriter(&prior, 42, &mut rewriter(&current_book))
                .unwrap();
            assert!(
                (observed[0] - spending(&rebuilt)[0]).abs() > 0.01,
                "continuing the original reference must not silently recapture it at current wealth"
            );
        }
        assert!(
            remaining
                .policy(ts(2026, 1))
                .unwrap()
                .with_observed_forecast(true)
                .unwrap()
                .with_continued_reference(&binding, reference.clone(), refresh)
                .is_err()
        );
    }
}

#[test]
fn native_spending_choice_survives_preparation_and_observed_forecast_updates() {
    use strategy::conditional_plan::native::{NativeSpec, NativeSpending, PreparedNative};
    let spec = NativeSpec {
        accounted_reference: false,
        schema_version: 1,
        spending: NativeSpending::PlannedSpending,
        accounting: None,
        market_forecast: None,
        dated_market_forecast: None,
        expected_wealth_usd: 100_000.,
        assumptions: Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
        own: Forecast {
            income: vec![0.; 24],
            essential: vec![100.; 24],
            flexible: vec![0.; 24],
        },
        own_source: None,
        shared: vec![],
        housing: None,
    };
    let encoded = serde_json::to_value(&spec).unwrap();
    assert!(encoded.get("spending").is_none());
    assert!(encoded.get("dated_market_forecast").is_none());
    let decoded: NativeSpec = serde_json::from_value(encoded.clone()).unwrap();
    assert_eq!(decoded.spending, NativeSpending::PlannedSpending);
    let mut invalid = encoded;
    invalid["spending"] = serde_json::json!("unknown");
    assert!(serde_json::from_value::<NativeSpec>(invalid).is_err());
    for observed in [false, true] {
        let spending = |mode| {
            let mut input = spec.clone();
            input.spending = mode;
            let prepared = PreparedNative::new(input).unwrap();
            let policy = prepared.policy(ts(2026, 1)).unwrap();
            let policy = if observed {
                policy.with_observed_forecast(false).unwrap()
            } else {
                policy
            };
            let runner = MCRunner::with_strategy_and_portfolio(
                testkit::block1_sampler(
                    testkit::flat_series(0., 0., 0., 0.),
                    ts(2026, 1),
                    "spending-mode",
                ),
                policy,
                test_support::monthly_turns((2026, 1), 2),
                PortfolioState::new(100_000., 0.6),
            );
            let path = runner.run_path(&log(0, 100, TaxFacet::TaxFree), 42);
            actions(&path)
                .into_iter()
                .filter_map(|a| match a {
                    Action::Withdrawal(w) => {
                        Some(w.flexible.to_f64_lossy() + w.discretionary.to_f64_lossy())
                    }
                    _ => None,
                })
                .sum::<f64>()
        };
        assert_eq!(spending(NativeSpending::PlannedSpending), 0.);
        assert!(spending(NativeSpending::Tpaw) > 1000.);
    }
}

#[test]
fn bond_income_uses_one_growth_and_tax_path_with_full_and_compact_logs() {
    use domain::{rate::ReturnRate, symbol::Symbol};
    use sim::{BlockBootstrapSampler, Column, IdentityRewriter, ReplayChain};
    let months = 6;
    let mut prior = log(1000, 1000, TaxFacet::TaxFree);
    let member = sim::household_state::HouseholdSnapshot::from_log(&prior)
        .unwrap()
        .alive_member_ids()
        .next()
        .unwrap();
    let book = PortfolioState::new(100_000., 0.);
    let account = *book.account_ids().next().unwrap();
    prior
        .append(portfolio::build_account_event(
            &portfolio::AccountEvent::Opened {
                id: account,
                legal_owners: std::collections::BTreeSet::from([member]),
                tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: ts(2026, 1).date(),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            ts(2026, 1),
            ingest_actor(),
        ))
        .unwrap();
    let columns = [
        ("SYNTH_STOCKS", 0.),
        ("SYNTH_BONDS", 1.01 / 1.03 - 1.),
        ("SYNTH_US_CONTRACT_INFLATION", 0.03),
        ("SYNTH_BOND_INTEREST", 0.01 / 1.01),
    ]
    .into_iter()
    .map(|(name, value)| Column::Sampled {
        symbol: Symbol::new(name),
        series: vec![ReturnRate::new(rust_decimal::Decimal::try_from(value).unwrap()); months + 2],
    })
    .collect();
    let turns = test_support::monthly_turns((2026, 1), months);
    let chain = ReplayChain::capture(
        BlockBootstrapSampler::from_columns(
            columns,
            1,
            0,
            ts(2026, 1),
            events::SamplerId("interest-test".into()),
        ),
        &prior,
        &turns,
        &[991],
    );
    let forecast = prepared(1000., 1000., months);
    let policy = || {
        NativePolicy::new(
            Schedule::new(
                Actor {
                    policy: &forecast,
                    housing: None,
                },
                vec![Stretch {
                    until: months - 1,
                    actor: Actor {
                        policy: &forecast,
                        housing: None,
                    },
                    held: Some(0.),
                }],
            )
            .unwrap(),
            ts(2026, 1),
        )
        .unwrap()
    };
    // On the proved books, which keep nominal cents while each month's 3%
    // inflation re-expresses the lots: no re-expression reaches them as a
    // change of cost, so the coupon reinvested is not taxed again on sale.
    let full =
        MCRunner::with_strategy_and_portfolio(chain.clone(), policy(), turns.clone(), book.clone())
            .with_proved_books(true)
            .run_path_with_rewriter(&prior, 991, &mut IdentityRewriter)
            .unwrap();
    let replay = MCRunner::with_strategy_and_portfolio(chain.clone(), policy(), turns, book)
        .with_proved_books(true)
        .with_compact_trade_log()
        .run_path_with_rewriter(&prior, 991, &mut IdentityRewriter)
        .unwrap();
    let interest = |result: &sim::runner::PathResult| {
        result
            .log
            .iter()
            .filter_map(|e| cashflow::codec::decode_with_valuation(e).ok())
            .filter_map(|e| match e {
                (
                    CashflowEvent::IncomeObserved {
                        id,
                        member: owner,
                        amount,
                        facets,
                        at,
                        ..
                    },
                    valuation,
                ) if id == "bond_interest" => {
                    assert_eq!(owner, member);
                    assert_eq!(facets.tax, TaxFacet::OrdinaryInterest);
                    assert_eq!(facets.category, CategoryFacet::TaxObservation);
                    let valuation = valuation.expect("growth income needs source valuation");
                    assert_eq!(
                        valuation.usd_price_level(),
                        result.realized_price_level_by_month[&cashflow::YearMonth::from_date(at)]
                    );
                    Some((amount, valuation))
                }
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let receipts = interest(&full);
    assert_eq!(
        full.realized_price_level_by_month,
        replay.realized_price_level_by_month
    );
    let mut expected = 1.;
    for level in full.realized_price_level_by_month.values() {
        expected *= 1.03;
        assert_eq!(
            *level,
            rust_decimal::Decimal::from_f64_retain(expected).unwrap()
        );
    }
    assert_eq!(full.portfolio_state.basis_price_level(), expected);
    assert_eq!(replay.portfolio_state.basis_price_level(), expected);
    assert!(!receipts.is_empty());
    assert!(receipts.iter().all(|(v, _)| v.to_f64_lossy() > 0.));
    assert_eq!(receipts, interest(&replay));
    assert_eq!(
        full.portfolio_state.total_balance().to_bits(),
        replay.portfolio_state.total_balance().to_bits()
    );
    assert!(
        full.portfolio_state
            .clone()
            .take_investment_income()
            .is_empty()
    );
    for result in [&full, &replay] {
        for event in result
            .log
            .iter()
            .filter_map(|e| cashflow::codec::decode(e).ok())
        {
            if let CashflowEvent::IncomeObserved { amount, facets, .. } = event
                && matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                )
            {
                assert!(
                    amount.to_f64_lossy().abs() < 0.01,
                    "coupon taxed twice: {amount:?}"
                );
            }
        }
    }
}

#[test]
fn observed_take_home_pay_is_credited_once_even_when_forecast_is_different() {
    // Forecast expects only $100; actual ledger has $10k gross less 25% withheld.
    // A depleted household consumes $5k and saves precisely $2.5k each month.
    let p = prepared(100., 5000., 3);
    let result = run(
        schedule(&p),
        &log(10000, 5000, TaxFacet::EmploymentSalary),
        PortfolioState::new(0., 0.6),
        3,
        0.25,
        false,
    );
    assert!((result.portfolio_state.total_balance() - 7500.).abs() < 0.01);
    for a in actions(&result) {
        if let Action::Withdrawal(w) = a {
            assert_eq!(w.income_offset.to_f64_lossy(), 7500.);
            assert_eq!(w.essential.to_f64_lossy(), 5000.);
        }
    }
}

#[test]
fn current_native_expense_replaces_forecast_tax_reserve_without_becoming_consumption() {
    // Prepared essential includes a forecast liability. Only the actual native
    // $5k expense is consumed; the tax rewriter owns any real liability.
    let p = prepared(10000., 20000., 2);
    let result = run(
        schedule(&p),
        &log(10000, 5000, TaxFacet::TaxFree),
        PortfolioState::new(100_000., 0.6),
        2,
        0.,
        false,
    );
    assert!((result.portfolio_state.total_balance() - 110_000.).abs() < 0.01);
    assert!(
        actions(&result)
            .iter()
            .all(|a| !matches!(a, Action::Withdrawal(w) if w.essential.to_f64_lossy() != 5000.))
    );
}

#[test]
fn insufficient_funds_are_not_reported_as_funded_consumption() {
    let p = prepared(100000., 5000., 2);
    let result = run(
        schedule(&p),
        &log(1000, 5000, TaxFacet::TaxFree),
        PortfolioState::new(2000., 0.6),
        2,
        0.,
        false,
    );
    let paid: Vec<_> = actions(&result)
        .into_iter()
        .filter_map(|a| match a {
            Action::Withdrawal(w) => Some(w.essential.to_f64_lossy()),
            _ => None,
        })
        .collect();
    assert_eq!(paid, vec![3000., 1000.]);
    assert_eq!(result.portfolio_state.total_balance(), 0.);
}

#[test]
fn native_annual_tax_debit_is_in_addition_to_withholding_not_a_second_forecast_debit() {
    let p = prepared(1., 5000., 13);
    let result = run(
        schedule(&p),
        &log(30000, 5000, TaxFacet::EmploymentSalary),
        PortfolioState::new(100_000., 0.6),
        13,
        0.1,
        true,
    );
    let debits: f64 = actions(&result)
        .into_iter()
        .filter_map(|a| match a {
            Action::ExogenousDebit {
                per_account_attribution,
                ..
            } => Some(
                per_account_attribution
                    .values()
                    .map(|v| v.to_f64_lossy())
                    .sum::<f64>(),
            ),
            _ => None,
        })
        .sum();
    assert!(debits > 0., "fixture must exercise annual settlement");
    let expected = 100_000. + 13. * (27000. - 5000.) - debits;
    assert!(
        (result.portfolio_state.total_balance() - expected).abs() < 0.01,
        "actual={} expected={expected} tax={debits}",
        result.portfolio_state.total_balance()
    );
}

#[test]
fn native_allocation_changes_on_the_fork_month_and_never_earlier() {
    let p = prepared(1000., 1000., 4);
    let own = Actor {
        policy: &p,
        housing: None,
    };
    let chain = Schedule::new(
        own,
        vec![
            Stretch {
                until: 2,
                actor: own,
                held: Some(0.2),
            },
            Stretch {
                until: 3,
                actor: own,
                held: Some(0.8),
            },
        ],
    )
    .unwrap();
    let result = run(
        chain,
        &log(1000, 1000, TaxFacet::TaxFree),
        PortfolioState::new(100_000., 0.6),
        4,
        0.,
        false,
    );
    let allocations: Vec<_> = actions(&result)
        .into_iter()
        .filter_map(|a| match a {
            Action::Allocation(a) => Some(a.stock_fraction),
            _ => None,
        })
        .collect();
    assert_eq!(&allocations[..3], &[0.2, 0.2, 0.8]);
}

#[test]
fn runner_owned_usd_buffer_preserves_cash_and_can_fund_consumption() {
    for (income, expected) in [(10000, 115000.), (0, 85000.)] {
        let p = prepared(income as f64, 5000., 3);
        let mut book = PortfolioState::new(100000., 0.6);
        book.install_cash_buffer(10000., CurrencyFacet::Usd);
        assert!(NativePolicy::validate_book(&book).is_ok());
        let result = run(
            schedule(&p),
            &log(income, 5000, TaxFacet::TaxFree),
            book,
            3,
            0.,
            true,
        );
        assert!((result.portfolio_state.total_balance() - expected).abs() < 0.01);
        assert!(result.portfolio_state.cash_buffer().is_some());
    }
    let mut cad = PortfolioState::new(100000., 0.6);
    cad.install_cash_buffer(10000., CurrencyFacet::Cad);
    assert!(NativePolicy::validate_book(&cad).is_err());
}

#[test]
fn reserved_accounts_are_not_silently_spendable() {
    let mut book = PortfolioState::new(1000., 0.6);
    book.credit_cad_cash_bucket(AccountId::new(), 500., CurrencyFacet::Usd);
    assert!(NativePolicy::validate_book(&book).is_err());
    // Ordinary retirement accounts must also fail, not just overlay buckets.
    for ty in [
        AccountType::RothIra,
        AccountType::Plan457b,
        AccountType::Rrsp,
    ] {
        let id = AccountId::new();
        let member = MemberId::new();
        let accounts = BTreeMap::from([(
            id,
            portfolio::Account {
                id,
                legal_owners: std::collections::BTreeSet::from([member]),
                tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
                account_type: ty,
                brokerage: None,
                closed_at: None,
                opened_at: ts(2026, 1).date(),
                currency: CurrencyFacet::Usd,
            },
        )]);
        let holdings = portfolio::Holdings {
            per_account: BTreeMap::from([(
                id,
                portfolio::AccountHoldings {
                    cash: Currency::from_f64(1000.),
                    lots: vec![],
                },
            )]),
        };
        let reserved = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
        assert!(NativePolicy::validate_book(&reserved).is_err());
    }
}

#[test]
fn paycheck_funded_consumption_preserves_embedded_gains_and_only_mints_saved_pay_basis() {
    let mut log = log(10000, 5000, TaxFacet::TaxFree);
    let owner = sim::household_state::HouseholdSnapshot::from_log(&log)
        .unwrap()
        .alive_member_ids()
        .next()
        .unwrap();
    let id = AccountId::new();
    log.append(portfolio::build_account_event(
        &portfolio::AccountEvent::Opened {
            id,
            legal_owners: std::collections::BTreeSet::from([owner]),
            tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(owner),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: ts(2020, 1).date(),
            currency: CurrencyFacet::Usd,
        },
        EventId::new(),
        ts(2020, 1),
        ingest_actor(),
    ))
    .unwrap();
    let holdings = portfolio::Holdings {
        per_account: BTreeMap::from([(
            id,
            portfolio::AccountHoldings {
                cash: Currency::zero(),
                lots: vec![portfolio::Lot {
                    id: domain::id::LotId::new(),
                    symbol: domain::symbol::Symbol::new("SYNTH_STOCKS"),
                    quantity: domain::quantity::Quantity::new(rust_decimal::Decimal::from(
                        1_000_000,
                    )),
                    us_basis: Currency::zero(),
                    ca_cost: Currency::zero(),
                    market_unit_price: Currency::from_f64(1.),
                    acquired_at: ts(2020, 1).date(),
                    purchased_at: None,
                }],
            },
        )]),
    };
    let book = PortfolioState::from_holdings(&holdings);
    let p = prepared(8000., 5000., 12);
    let result = run(schedule(&p), &log, book, 12, 0., false);
    assert!((result.portfolio_state.total_balance() - 1_060_000.).abs() < 0.01);
    let basis: f64 = result
        .portfolio_state
        .accounts()
        .flat_map(|(_, a)| a.lots_iter())
        .map(|l| l.quantity * l.basis.us_per_unit)
        .sum();
    assert!((basis - 60_000.).abs() < 0.01, "saved pay basis={basis}");
    let gains: f64 = result
        .log
        .iter()
        .filter_map(|e| cashflow::codec::decode(e).ok())
        .filter_map(|e| match e {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                Some(amount.to_f64_lossy())
            }
            _ => None,
        })
        .sum();
    assert_eq!(gains, 0.);
}

#[test]
fn unpaid_tax_is_saved_from_pay_before_consumption_when_assets_are_empty() {
    let p = prepared(30000., 30000., 1);
    let result = run_mode(
        schedule(&p),
        &log(30000, 30000, TaxFacet::EmploymentSalary),
        PortfolioState::new(0., 0.6),
        1,
        0.,
        true,
        true,
    );
    let paid: f64 = actions(&result)
        .iter()
        .filter_map(|a| match a {
            Action::Withdrawal(w) => {
                Some((w.essential + w.flexible + w.discretionary).to_f64_lossy())
            }
            _ => None,
        })
        .sum();
    let saved = result.portfolio_state.total_balance();
    assert!(saved > 1000., "must retain the unpaid tax, saved={saved}");
    assert!(paid < 29000.);
    assert!(
        (paid + saved - 30000.).abs() < 0.01,
        "reservation must not debit cash"
    );
}

#[test]
fn live_tax_budget_still_debits_actual_tax_only_once() {
    let p = prepared(30000., 5000., 13);
    let result = run_mode(
        schedule(&p),
        &log(30000, 5000, TaxFacet::EmploymentSalary),
        PortfolioState::new(100000., 0.6),
        13,
        0.1,
        true,
        true,
    );
    let mut consumption = 0.;
    let mut debits = 0.;
    let mut credits = 0.;
    for a in actions(&result) {
        match a {
            Action::Withdrawal(w) => {
                consumption += (w.essential + w.flexible + w.discretionary).to_f64_lossy()
            }
            Action::ExogenousDebit {
                per_account_attribution,
                ..
            } => {
                debits += per_account_attribution
                    .values()
                    .map(|v| v.to_f64_lossy())
                    .sum::<f64>()
            }
            Action::ExogenousCredit {
                per_account_attribution,
                ..
            } => {
                credits += per_account_attribution
                    .values()
                    .map(|v| v.to_f64_lossy())
                    .sum::<f64>()
            }
            _ => {}
        }
    }
    assert!(debits > 0.);
    assert!(
        (result.portfolio_state.total_balance()
            - (100000. + 13. * 27000. - consumption - debits + credits))
            .abs()
            < 0.01
    );
}

#[test]
fn native_forecast_refuses_to_read_a_different_lifes_future_before_the_fork() {
    let p = prepared(1000., 500., 12);
    let mut other = p.forecast().clone();
    other.income[6] = 99999.;
    let other = p.revised(other).unwrap();
    let chain = Schedule::new(
        Actor {
            policy: &p,
            housing: None,
        },
        vec![Stretch {
            until: 6,
            actor: Actor {
                policy: &other,
                housing: None,
            },
            held: Some(0.6),
        }],
    )
    .unwrap();
    assert!(
        NativePolicy::new(chain, ts(2026, 1))
            .unwrap()
            .with_observed_forecast(true)
            .is_err()
    );
}

#[test]
fn observed_future_income_changes_spending_before_wealth_is_depleted() {
    let mut log = log(10000, 0, TaxFacet::TaxFree);
    // A known end to this paycheck. The old externally prepared forecast still
    // has twelve paychecks; current-month income and wealth are identical.
    let stream = log
        .iter()
        .find_map(|e| match cashflow::codec::decode(e).ok()? {
            CashflowEvent::RecurringIncomeStarted { id, .. } => Some(id),
            _ => None,
        })
        .unwrap();
    let stop = CashflowEvent::RecurringIncomeStopped {
        id: stream,
        at: ts(2026, 2).date(),
        reason: cashflow::StopReason::UserDirected,
    };
    log.append(cashflow::codec::encode(
        &stop,
        EventId::new(),
        ts(2026, 1),
        ts(2026, 1),
        ingest_actor(),
    ))
    .unwrap();
    let owner = sim::household_state::HouseholdSnapshot::from_log(&log)
        .unwrap()
        .alive_member_ids()
        .next()
        .unwrap();
    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer: owner,
            amount: 50000,
            category: "flex",
            start: ts(2026, 1).date(),
            end: None,
            facets: FacetBag {
                category: CategoryFacet::Discretionary,
                ..essential_usd_facets()
            },
        },
        ts(2026, 1),
        &ingest_actor(),
    );
    let p = ForecastPolicy::new(
        Forecast {
            income: vec![10000.; 12],
            essential: vec![0.; 12],
            flexible: vec![50000.; 12],
        },
        100000.,
        Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
    )
    .unwrap();
    let first_spend = |observed| {
        let result = run_mode(
            schedule(&p),
            &log,
            PortfolioState::new(100000., 0.6),
            12,
            0.,
            false,
            observed,
        );
        actions(&result)
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(w) => Some(w.flexible.to_f64_lossy()),
                _ => None,
            })
            .unwrap()
    };
    let revised = first_spend(true);
    let stale = first_spend(false);
    assert!(
        revised < stale - 100.,
        "future budget must respond: revised={revised}, stale={stale}"
    );
}

fn mixed_book(liquid: f64, reserved: f64) -> (PortfolioState, AccountId, AccountId) {
    mixed_book_kind(liquid, reserved, AccountType::RothIra)
}

#[test]
fn nominal_retirement_growth_is_deflated_once_and_keeps_access_and_basis() {
    let (mut book, taxable, retirement) = mixed_book_kind(1000., 1000., AccountType::Ucrp);
    book.set_funding_policy(sim::portfolio_state::funding::FundingPolicy::UnrestrictedOnly);
    let before = book.account(&retirement).unwrap().clone();
    let credits = BTreeMap::from([(retirement, 0.06)]);
    let inflation = 1.03_f64.powf(1. / 12.) - 1.;
    for _ in 0..12 {
        book.grow_with_nominal_contracts(0.1, -0.1, inflation, &credits);
    }
    assert!((book.account(&retirement).unwrap().balance() - 1000. * 1.06 / 1.03).abs() < 1e-8);
    assert!(!book.can_fund(&retirement));
    assert_eq!(
        book.account(&retirement).unwrap().stock_fraction(),
        before.stock_fraction()
    );
    assert!((book.account(&taxable).unwrap().balance() - 1000. * 1.1_f64.powi(12)).abs() < 1e-8);
}
fn mixed_book_kind(
    liquid: f64,
    reserved: f64,
    kind: AccountType,
) -> (PortfolioState, AccountId, AccountId) {
    let retirement = AccountId::from_path_local(0, 0);
    let taxable = AccountId::from_path_local(0, 1);
    let member = MemberId::new();
    let accounts = [(retirement, kind), (taxable, AccountType::Taxable)]
        .into_iter()
        .map(|(id, account_type)| {
            (
                id,
                portfolio::Account {
                    id,
                    legal_owners: std::collections::BTreeSet::from([member]),
                    tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
                    account_type,
                    brokerage: None,
                    closed_at: None,
                    opened_at: ts(2026, 1).date(),
                    currency: CurrencyFacet::Usd,
                },
            )
        })
        .collect();
    let holdings = portfolio::Holdings {
        per_account: [(retirement, reserved), (taxable, liquid)]
            .into_iter()
            .map(|(id, balance)| {
                (
                    id,
                    portfolio::AccountHoldings {
                        cash: Currency::from_f64(balance),
                        lots: vec![],
                    },
                )
            })
            .collect(),
    };
    (
        PortfolioState::from_holdings_with_accounts(&holdings, &accounts),
        taxable,
        retirement,
    )
}
#[test]
fn reserved_wealth_neither_funds_spending_nor_receives_saved_pay() {
    let p = prepared(10000., 5000., 3);
    let (book, taxable, retirement) = mixed_book(0., 1_000_000.);
    assert!(NativePolicy::validate_book(&book).is_ok());
    let mut eligible = book.clone();
    eligible.set_funding_policy(sim::portfolio_state::funding::FundingPolicy::UnrestrictedOnly);
    let policy = schedule(&p);
    let direct = strategy::conditional_plan::detailed::actions(
        &policy,
        &mut policy.initial(),
        0,
        &eligible,
        true,
    )
    .unwrap();
    for a in direct {
        if let Action::Withdrawal(w) = a {
            assert!(
                (w.essential + w.flexible + w.discretionary).to_f64_lossy() <= 10_000.01,
                "the direct adapter must also respect reserved assets"
            );
        }
    }
    let result = run(
        schedule(&p),
        &log(10000, 5000, TaxFacet::TaxFree),
        book,
        3,
        0.,
        false,
    );
    assert!(
        (result
            .portfolio_state
            .account(&retirement)
            .unwrap()
            .balance()
            - 1_000_000.)
            .abs()
            < 0.01
    );
    assert!((result.portfolio_state.account(&taxable).unwrap().balance() - 15_000.).abs() < 0.01);
    for a in actions(&result) {
        if let Action::Withdrawal(w) = a {
            assert!(!w.per_account_attribution.contains_key(&retirement));
        }
    }
    let (book, _, retirement) = mixed_book(1000., 1_000_000.);
    let result = run(
        schedule(&p),
        &log(0, 5000, TaxFacet::TaxFree),
        book,
        3,
        0.,
        false,
    );
    let consumed: f64 = actions(&result)
        .iter()
        .filter_map(|a| match a {
            Action::Withdrawal(w) => {
                Some((w.essential + w.flexible + w.discretionary).to_f64_lossy())
            }
            _ => None,
        })
        .sum();
    assert!((consumed - 1000.).abs() < 0.01);
    assert!(
        (result
            .portfolio_state
            .account(&retirement)
            .unwrap()
            .balance()
            - 1_000_000.)
            .abs()
            < 0.01
    );
}

#[test]
fn tax_settlement_does_not_draw_reserved_accounts_when_liquid_assets_run_out() {
    let p = prepared(20_000., 20_000., 13);
    let (book, _, retirement) = mixed_book(0., 1_000_000.);
    // Non-observed mode deliberately spends all income, leaving the tax bill
    // unfunded. The native runner must retain that debt instead of raiding Roth.
    let result = run(
        schedule(&p),
        &log(20_000, 20_000, TaxFacet::EmploymentSalary),
        book,
        13,
        0.,
        true,
    );
    let book = result.portfolio_state;
    assert_eq!(book.account(&retirement).unwrap().balance(), 1_000_000.);
    assert!(book.unpaid_tax_usd() > 0.);
    assert!(book.net_worth_f64() < book.total_balance());
}

#[test]
fn actual_arrears_reserve_future_pay_before_consumption() {
    struct Assessment;
    impl sim::action_rewriter::ActionRewriter for Assessment {
        fn rewrite(
            &mut self,
            mut a: Vec<Action>,
            _: &sim::SimView<'_>,
            t: domain::time::Timestamp,
        ) -> Vec<Action> {
            if t.date().month() == 1 {
                a.push(Action::ExogenousDebit {
                    per_account_attribution: BTreeMap::new(),
                    kind: sim::action::ExogenousDebitKind::Tax {
                        payments: vec![sim::action::TaxObligation {
                            jurisdiction: cashflow::TaxJurisdiction::Us,
                            year: cashflow::TaxYear(2025),
                            amount: Currency::from_f64(1500.),
                        }],
                    },
                });
            }
            a
        }
    }
    let p = prepared(1000., 1000., 3);
    let policy = NativePolicy::new(schedule(&p), ts(2026, 1))
        .unwrap()
        .with_observed_forecast(false)
        .unwrap();
    let runner = MCRunner::with_strategy_and_portfolio(
        testkit::block1_sampler(testkit::flat_series(0., 0., 0., 0.), ts(2026, 1), "arrears"),
        policy,
        test_support::monthly_turns((2026, 1), 3),
        PortfolioState::new(0., 0.),
    );
    let result = runner
        .run_path_with_rewriter(&log(1000, 1000, TaxFacet::TaxFree), 42, &mut Assessment)
        .unwrap();
    let spending: Vec<_> = actions(&result)
        .iter()
        .filter_map(|a| match a {
            Action::Withdrawal(w) => {
                Some((w.essential + w.flexible + w.discretionary).to_f64_lossy())
            }
            _ => None,
        })
        .collect();
    assert_eq!(spending, vec![1000., 0., 500.]);
    assert_eq!(result.portfolio_state.unpaid_tax_usd(), 0.);
    assert_eq!(result.portfolio_state.total_balance(), 0.);
}

#[test]
fn reserved_accounts_keep_their_allocation_and_still_receive_returns() {
    let p = prepared(0., 0., 3);
    let (book, _, retirement) = mixed_book(1000., 1_000_000.);
    assert_eq!(book.account(&retirement).unwrap().stock_fraction(), 1.);
    let actor = Actor {
        policy: &p,
        housing: None,
    };
    let held = Schedule::new(
        actor,
        vec![Stretch {
            until: 2,
            actor,
            held: Some(0.2),
        }],
    )
    .unwrap();
    let runner = MCRunner::with_strategy_and_portfolio(
        testkit::block1_sampler(
            testkit::flat_series(0.1, 0., 0., 0.),
            ts(2026, 1),
            "reserved-growth",
        ),
        NativePolicy::new(held, ts(2026, 1)).unwrap(),
        test_support::monthly_turns((2026, 1), 2),
        book,
    )
    .with_rebalance_policy(0., 1);
    let result = runner.run_path(&log(0, 0, TaxFacet::TaxFree), 42);
    let held = result.portfolio_state.account(&retirement).unwrap();
    assert!(
        (held.balance() - 1_210_000.).abs() < 0.01,
        "actual balance {}, fraction {}",
        held.balance(),
        held.stock_fraction()
    );
    assert_eq!(
        held.stock_fraction(),
        1.,
        "liquid allocation cannot rebalance reserved assets"
    );
}

#[test]
fn dated_retirement_access_funds_spending_without_rebalancing_or_receiving_pay() {
    for (pay, expense, kind) in [
        (0., 5000., AccountType::RothIra),
        (0., 5000., AccountType::Plan457b),
        (10000., 0., AccountType::RothIra),
    ] {
        let p = prepared(pay, expense, 4);
        let (book, taxable, retirement) = mixed_book_kind(0., 1_000_000., kind);
        let actor = Actor {
            policy: &p,
            housing: None,
        };
        let held = Schedule::new(
            actor,
            vec![Stretch {
                until: 3,
                actor,
                held: Some(0.2),
            }],
        )
        .unwrap();
        let policy = NativePolicy::new(held, ts(2026, 1))
            .unwrap()
            .with_retirement_access(BTreeMap::from([(retirement, ts(2026, 2).date())]));
        let types = book
            .accounts()
            .map(|(id, a)| (*id, a.account_type))
            .collect::<BTreeMap<_, _>>();
        let runner = MCRunner::with_strategy_and_portfolio(
            testkit::block1_sampler(
                testkit::flat_series(0., 0., 0., 0.),
                ts(2026, 1),
                "dated-access",
            ),
            policy,
            test_support::monthly_turns((2026, 1), 3),
            book,
        )
        .with_rebalance_policy(0., 1);
        let mut prior = log(pay as i64, expense as i64, TaxFacet::TaxFree);
        let owner = prior
            .iter()
            .find_map(|env| match cashflow::codec::decode(env).ok()? {
                CashflowEvent::RecurringIncomeStarted { member, .. } => Some(member),
                _ => None,
            })
            .unwrap();
        for (id, account_type) in &types {
            prior
                .append(portfolio::codec::account::encode(
                    &portfolio::AccountEvent::Opened {
                        id: *id,
                        account_type: *account_type,
                        legal_owners: std::collections::BTreeSet::from([owner]),
                        tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(owner),
                        brokerage: None,
                        opened_at: ts(2026, 1).date(),
                        currency: CurrencyFacet::Usd,
                    },
                    EventId::new(),
                    ts(2026, 1),
                    ts(2026, 1),
                    ingest_actor(),
                ))
                .unwrap();
        }
        let result = runner
            .run_path_with_rewriter(
                &prior,
                42,
                &mut SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types),
            )
            .unwrap();
        let held = result.portfolio_state.account(&retirement).unwrap();
        assert_eq!(
            held.stock_fraction(),
            1.,
            "access does not authorize a retirement rebalance"
        );
        if pay == 0. {
            let draws: Vec<_> = actions(&result)
                .into_iter()
                .filter_map(|a| match a {
                    Action::Withdrawal(w) => Some(w.essential.to_f64_lossy()),
                    _ => None,
                })
                .collect();
            assert_eq!(draws, vec![0., 5000., 5000.]);
            assert!((held.balance() - 990_000.).abs() < 0.01);
            let tax_receipts: Vec<_> = result
                .log
                .iter()
                .filter_map(|e| match cashflow::codec::decode(e).ok()? {
                    CashflowEvent::IncomeObserved { facets, amount, .. }
                        if matches!(
                            facets.tax,
                            TaxFacet::RothIraDistribution | TaxFacet::Plan457bDistribution
                        ) =>
                    {
                        Some((facets.category, amount.to_f64_lossy()))
                    }
                    _ => None,
                })
                .collect();
            if kind == AccountType::RothIra {
                assert!(
                    tax_receipts.is_empty(),
                    "qualified Roth withdrawals are tax free"
                );
            } else {
                assert_eq!(
                    tax_receipts,
                    vec![(CategoryFacet::TaxObservation, 5000.); 2]
                );
            }
        } else {
            assert_eq!(held.balance(), 1_000_000.);
            assert!(
                (result.portfolio_state.account(&taxable).unwrap().balance() - 30_000.).abs()
                    < 0.01
            );
        }
    }
}

#[test]
fn native_discrete_rent_is_paid_once_and_scores_the_home_actually_lived() {
    discrete_housing_fixture(false, false, false);
}
#[test]
fn native_owner_purchase_payment_sale_and_service_reconcile() {
    discrete_housing_fixture(true, false, false);
}
#[test]
fn native_home_sale_gain_reaches_tax_settlement_without_becoming_income() {
    discrete_housing_fixture(true, true, false);
}
#[test]
fn native_terminal_estate_keeps_home_equity_without_post_death_housing_actions() {
    discrete_housing_fixture(true, false, true);
    discrete_housing_fixture(false, false, true);
}

#[test]
fn native_currency_housing_cash_and_nominal_report_reconcile() {
    discrete_housing_currency_fixture(true, false, false, true);
    discrete_housing_currency_fixture(false, false, false, true);
    discrete_housing_currency_fixture(true, true, false, true);
    discrete_housing_currency_fixture(true, false, true, true);
    discrete_housing_currency_fixture(false, false, true, true);
}

#[test]
#[should_panic(expected = "nominal housing requires the rate the month opens at")]
fn native_nominal_mortgage_cannot_reuse_a_stale_benchmark() {
    discrete_housing_currency_source_fixture(true, false, false, true, true);
}

/// A conditional plan built by hand, given dated access to a 529 plan the
/// tax-aware sequencer never ranks. It counts the 529 plan's $99,000 in what it
/// may spend and buys the home in the first month: $23,000 of essential
/// spending, $22,100 of it the home's cash costs. The sequencer draws only on
/// the month's $5,000 of pay and the taxable account's $1,000, so $6,000 is
/// paid. Scoring reads the month as what was paid: the cash costs take all of
/// it, the $800 of shelter is still valued, and $17,000 is an essential
/// shortfall. It used to refuse the month ("housing costs exceed funded
/// spending"), and the housing fold asserted it never happened.
#[test]
fn a_short_housing_month_is_read_as_what_was_paid() {
    use strategy::conditional_plan::{
        housing::{Choice, Home, Phase, Purchase},
        native::{
            NativeHome, NativeHousingSpec, NativeOwnershipAssumption, NativeSpec, PreparedNative,
        },
    };
    let mut prior = log(5000, 900, TaxFacet::TaxFree);
    let household = sim::HouseholdSnapshot::from_log(&prior).unwrap();
    let member = household.alive_member_ids().next().unwrap();
    let partner = MemberId::new();
    let at = ts(2026, 1);
    testkit::append_partner_added(
        &mut prior,
        household.id().unwrap(),
        partner,
        at,
        &ingest_actor(),
    );
    append_birthed(
        &mut prior,
        partner,
        ymd((1971, 1, 1)),
        Sex::Female,
        at,
        &ingest_actor(),
    );
    testkit::append_marriage(
        &mut prior,
        household.id().unwrap(),
        (member, partner),
        at,
        &ingest_actor(),
    );
    for (name, amount, start, end, flexible) in [
        (
            "housing_family",
            100,
            (2026, 1, 1),
            Some((2026, 12, 31)),
            false,
        ),
        (
            "housing_family_flex_rent_r1",
            50,
            (2026, 1, 1),
            Some((2026, 12, 31)),
            true,
        ),
        ("housing_empty_nest", 100, (2027, 1, 1), None, false),
    ] {
        let mut facets = essential_usd_facets();
        if flexible {
            facets.category = CategoryFacet::Discretionary;
        }
        append_recurring_expense(
            &mut prior,
            MonthlyExpense {
                payer: member,
                amount,
                category: name,
                start: ymd(start),
                end: end.map(ymd),
                facets,
            },
            at,
            &ingest_actor(),
        );
    }
    let (book, _, plan_529) = mixed_book_kind(
        1_000.,
        99_000.,
        AccountType::Plan529 {
            beneficiary: partner,
        },
    );
    let types: BTreeMap<_, _> = book
        .accounts()
        .map(|(id, a)| (*id, a.account_type))
        .collect();
    for (id, account_type) in &types {
        prior
            .append(portfolio::codec::account::encode(
                &portfolio::AccountEvent::Opened {
                    id: *id,
                    account_type: *account_type,
                    legal_owners: std::collections::BTreeSet::from([member]),
                    tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
                    brokerage: None,
                    opened_at: at.date(),
                    currency: CurrencyFacet::Usd,
                },
                EventId::new(),
                at,
                at,
                ingest_actor(),
            ))
            .unwrap();
    }
    let home = Home {
        beds: 2,
        price_percentile: 50,
        neighbourhood: "fixture".into(),
        property_type: "condo".into(),
    };
    let rent = Choice {
        home: home.clone(),
        priority: 1,
        rent: vec![100.; 25],
        purchase: None,
    };
    let owned = Choice {
        rent: vec![150.; 25],
        purchase: Some(Purchase {
            price: 100_000.,
            carrying: 100.,
            down: 0.2,
            closing: 0.02,
            selling: 0.05,
            amortization: 300,
        }),
        ..rent.clone()
    };
    let contract = NativeHome {
        purchase: strategy::housing::HomePurchase {
            phase: strategy::housing::HousingPhase::new("family"),
            rung: 1,
            purchase_month_offset: 0,
            sale_month_offset: Some(12),
            selling_cost_fraction: 0.05,
            price: Currency::from_f64(100_000.),
            down_payment_fraction: 0.2,
            amortization_months: 300,
            term_months: 60,
            rate_convention: strategy::housing::RateConvention::CanadianFixed,
            rate_spread_annual: 0.,
            imputed_rent_monthly: Currency::from_f64(100.),
            carrying_cost_monthly: Currency::from_f64(100.),
            transaction_cost_fraction: 0.02,
            purchase_window: None,
        },
        comparable_rent_cad: Some(800.),
    };
    let prepared = PreparedNative::new(NativeSpec {
        accounted_reference: false,
        spending: Default::default(),
        accounting: None,
        market_forecast: None,
        dated_market_forecast: None,
        own_source: None,
        schema_version: 1,
        expected_wealth_usd: 100_000.,
        assumptions: Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
        own: Forecast {
            income: vec![5000.; 25],
            essential: vec![1000.; 25],
            flexible: vec![0.; 25],
        },
        shared: vec![],
        housing: Some(NativeHousingSpec {
            ownership_assumption: Some(
                NativeOwnershipAssumption::EqualSpousalJointPrincipalResidence,
            ),
            phases: vec![
                Phase {
                    id: "family".into(),
                    start: 0,
                    end: 12,
                    choices: vec![rent.clone(), owned],
                },
                Phase {
                    id: "empty_nest".into(),
                    start: 12,
                    end: 25,
                    choices: vec![rent],
                },
            ],
            priority_demands: vec![],
            cad_to_usd_at_pricing: 1.,
            contracts: BTreeMap::from([("family:r1".into(), contract)]),
        }),
    })
    .unwrap();
    // Dated access to the 529 plan from the first month, which no plan file
    // can give: a plan cannot declare a 529 plan.
    let policy = prepared
        .policy(at)
        .unwrap()
        .with_observed_forecast(false)
        .unwrap()
        .with_retirement_access(BTreeMap::from([(plan_529, at.date())]));
    let runner = MCRunner::with_strategy_and_portfolio(
        HousingMarket {
            local_currency: false,
            omit_rate_after_opening: false,
            base: testkit::block1_sampler(
                testkit::flat_series(0., 0., 0., 0.),
                at,
                "short-housing",
            ),
            spike: false,
            deaths: vec![],
        },
        policy,
        test_support::monthly_turns((2026, 1), 25),
        book,
    );
    let result = runner
        .run_path_with_rewriter(
            &prior,
            42,
            &mut SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types),
        )
        .unwrap();
    let receipts: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.variant == sim::housing_accounting::VARIANT)
        .map(|e| sim::housing_accounting::decode(e).unwrap())
        .collect();
    let bought = &receipts[0];
    assert!(
        bought.home_value_cad > 0.,
        "the home is bought in the first month"
    );
    // The sequencer never drew on the 529 plan.
    assert!((result.portfolio_state.account(&plan_529).unwrap().balance() - 99_000.).abs() < 0.01);

    let mut scratch = sim::CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    let paid = view.collect_withdrawals_by_month()[0].clone().unwrap();
    assert_eq!(
        bought.observation.as_ref().unwrap().essential_demand_usd,
        23_000.
    );
    assert_eq!(bought.cash_cost_usd, 22_100.);
    assert_eq!(paid.total(), Currency::from_f64(6_000.));
    let observed = scoring::trade_value::observe(&view).unwrap();
    let essentials = observed.details.essential_periods.unwrap();
    assert!((essentials[0].shortfall_usd - 17_000.).abs() < 0.01);
}

struct HousingMarket {
    local_currency: bool,
    omit_rate_after_opening: bool,
    base: sim::BlockBootstrapSampler,
    spike: bool,
    deaths: Vec<testkit::ForcedDeathSampler>,
}
impl HousingMarket {
    fn level(
        &self,
        symbol: &str,
        value: f64,
        t: domain::time::Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> events::EventEnvelope {
        let env = market::codec::encode(
            &market::MarketEvent::ReturnsObserved {
                symbol: domain::symbol::Symbol::new(symbol),
                return_: domain::rate::ReturnRate::new(
                    rust_decimal::Decimal::from_f64_retain(value).unwrap(),
                ),
            },
            EventId::from_path_local(seed, *counter),
            t,
            t,
            events::Actor::System(events::SystemActor::Sampler(events::SamplerId(
                "home-currency-fixture".into(),
            ))),
        );
        *counter += 1;
        env
    }
}
impl sim::Sampler for HousingMarket {
    type PathState = <sim::BlockBootstrapSampler as sim::Sampler>::PathState;
    fn init_path(&self, view: &sim::SimView<'_>, seed: u64) -> Self::PathState {
        sim::Sampler::init_path(&self.base, view, seed)
    }
    /// A month opens with the market's opening level, the exchange rate and
    /// the government rate a mortgage is struck at.
    fn opening(
        &self,
        view: &sim::SimView<'_>,
        state: &mut Self::PathState,
        t: domain::time::Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<events::EventEnvelope> {
        let mut events = sim::Sampler::opening(&self.base, view, state, t, seed, counter);
        if self.local_currency {
            events.retain(|e| {
                !matches!(market::codec::decode(e),
                Ok(market::MarketEvent::ReturnsObserved { symbol, .. })
                    if symbol.as_str() == "SYNTH_CADUSD")
            });
            if !(self.omit_rate_after_opening && t > ts(2026, 1)) {
                events.push(self.level(
                    sim::global_developed::CA_NOMINAL_GOVERNMENT_RATE,
                    0.03,
                    t,
                    seed,
                    counter,
                ));
            }
            events.push(self.level("SYNTH_CADUSD", 1., t, seed, counter));
        }
        events
    }
    /// The month's draws: any death, the market's row, the house's move (a
    /// spike in July), and, in local currency, each country's contract
    /// inflation.
    fn sample(
        &self,
        view: &sim::SimView<'_>,
        state: &mut Self::PathState,
        t: domain::time::Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<events::EventEnvelope> {
        let mut events = Vec::new();
        for death in &self.deaths {
            events.extend(sim::Sampler::sample(death, view, &mut (), t, seed, counter));
        }
        events.extend(sim::Sampler::sample(
            &self.base, view, state, t, seed, counter,
        ));
        let event = market::MarketEvent::ReturnsObserved {
            symbol: domain::symbol::Symbol::new("SYNTH_HOUSE_CAPGAIN"),
            return_: domain::rate::ReturnRate::new(rust_decimal::Decimal::from(
                if self.spike && t == ts(2026, 7) {
                    10
                } else {
                    0
                },
            )),
        };
        events.push(market::codec::encode(
            &event,
            EventId::from_path_local(seed, *counter),
            t,
            t,
            events::Actor::System(events::SystemActor::Sampler(events::SamplerId(
                "home-tax-fixture".into(),
            ))),
        ));
        *counter += 1;
        if self.local_currency {
            events.retain(|e| {
                !matches!(market::codec::decode(e),
                Ok(market::MarketEvent::ReturnsObserved { symbol, .. })
                    if symbol.as_str() == sim::inflation::LEGACY)
            });
            // A joint synthetic calendar, not a second sampled path. Distinct
            // country inflation exposes accidental use of the USD index for CAD.
            for (symbol, value) in [
                (sim::inflation::US_CONTRACT, 0.02),
                (sim::inflation::CA_CONTRACT, 0.04),
            ] {
                events.push(self.level(symbol, value, t, seed, counter));
            }
        }
        events
    }
}
fn discrete_housing_fixture(owned: bool, taxable_sale: bool, terminal: bool) {
    discrete_housing_currency_fixture(owned, taxable_sale, terminal, false);
}
fn discrete_housing_currency_fixture(
    owned: bool,
    taxable_sale: bool,
    terminal: bool,
    local_currency: bool,
) {
    discrete_housing_currency_source_fixture(owned, taxable_sale, terminal, local_currency, false);
}
fn discrete_housing_currency_source_fixture(
    owned: bool,
    taxable_sale: bool,
    terminal: bool,
    local_currency: bool,
    omit_rate_after_opening: bool,
) {
    discrete_housing_reference_fixture(
        owned,
        taxable_sale,
        terminal,
        local_currency,
        omit_rate_after_opening,
        false,
    );
}

#[test]
fn accounted_reference_replays_native_housing_and_nominal_taxes() {
    discrete_housing_reference_fixture(true, true, false, true, false, true);
}

#[test]
fn early_death_cannot_produce_a_complete_accounted_reference() {
    discrete_housing_reference_fixture(true, false, true, true, false, true);
}

fn discrete_housing_reference_fixture(
    owned: bool,
    taxable_sale: bool,
    terminal: bool,
    local_currency: bool,
    omit_rate_after_opening: bool,
    reference_run: bool,
) {
    use strategy::conditional_plan::{
        housing::{Choice, Home, Phase, Purchase},
        native::{
            NativeHome, NativeHousingSpec, NativeOwnershipAssumption, NativeSpec, PreparedNative,
        },
    };
    let mut prior = log(5000, 900, TaxFacet::TaxFree);
    let member = sim::HouseholdSnapshot::from_log(&prior)
        .unwrap()
        .alive_member_ids()
        .next()
        .unwrap();
    if owned {
        let household = sim::HouseholdSnapshot::from_log(&prior)
            .unwrap()
            .id()
            .unwrap();
        let partner = MemberId::new();
        testkit::append_partner_added(&mut prior, household, partner, ts(2026, 1), &ingest_actor());
        append_birthed(
            &mut prior,
            partner,
            ymd((1971, 1, 1)),
            Sex::Female,
            ts(2026, 1),
            &ingest_actor(),
        );
        testkit::append_marriage(
            &mut prior,
            household,
            (member, partner),
            ts(2026, 1),
            &ingest_actor(),
        );
    }
    for (name, amount, start, end, flexible) in [
        (
            "housing_family",
            100,
            (2026, 1, 1),
            Some((2026, 12, 31)),
            false,
        ),
        (
            "housing_family_flex_rent_r1",
            50,
            (2026, 1, 1),
            Some((2026, 12, 31)),
            true,
        ),
        ("housing_empty_nest", 100, (2027, 1, 1), None, false),
        ("travel", 200, (2026, 1, 1), None, true),
    ] {
        let mut facets = essential_usd_facets();
        if flexible {
            facets.category = CategoryFacet::Discretionary;
        }
        append_recurring_expense(
            &mut prior,
            MonthlyExpense {
                payer: member,
                amount,
                category: name,
                start: ymd(start),
                end: end.map(ymd),
                facets,
            },
            ts(2026, 1),
            &ingest_actor(),
        );
    }
    let home = Home {
        beds: 2,
        price_percentile: 50,
        neighbourhood: "fixture".into(),
        property_type: "condo".into(),
    };
    let choice = |rent| Choice {
        home: home.clone(),
        priority: 1,
        rent: vec![rent; 25],
        purchase: None,
    };
    let mut selected = choice(150.);
    let mut contracts = BTreeMap::new();
    if owned {
        selected.purchase = Some(Purchase {
            price: 100_000.,
            carrying: 100.,
            down: 0.2,
            closing: 0.02,
            selling: 0.05,
            amortization: 300,
        });
        contracts.insert(
            "family:r1".into(),
            NativeHome {
                purchase: strategy::housing::HomePurchase {
                    phase: strategy::housing::HousingPhase::new("family"),
                    rung: 1,
                    purchase_month_offset: 0,
                    sale_month_offset: Some(12),
                    selling_cost_fraction: 0.05,
                    price: Currency::from_f64(100_000.),
                    down_payment_fraction: 0.2,
                    amortization_months: 300,
                    term_months: 60,
                    rate_convention: strategy::housing::RateConvention::CanadianFixed,
                    rate_spread_annual: 0.,
                    imputed_rent_monthly: Currency::from_f64(100.),
                    carrying_cost_monthly: Currency::from_f64(100.),
                    transaction_cost_fraction: 0.02,
                    purchase_window: None,
                },
                comparable_rent_cad: Some(800.),
            },
        );
    }
    let prepared = PreparedNative::new(NativeSpec {
        accounted_reference: false,
        spending: Default::default(),
        accounting: None,
        market_forecast: None,
        dated_market_forecast: None,
        own_source: None,
        schema_version: 1,
        expected_wealth_usd: 100_000.,
        assumptions: Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
        own: Forecast {
            income: vec![5000.; 25],
            essential: vec![1000.; 25],
            flexible: vec![200.; 25],
        },
        shared: vec![],
        housing: Some(NativeHousingSpec {
            ownership_assumption: owned
                .then_some(NativeOwnershipAssumption::EqualSpousalJointPrincipalResidence),
            phases: vec![
                Phase {
                    id: "family".into(),
                    start: 0,
                    end: 12,
                    choices: vec![choice(100.), selected],
                },
                Phase {
                    id: "empty_nest".into(),
                    start: 12,
                    end: 25,
                    choices: vec![choice(100.)],
                },
            ],
            priority_demands: vec![],
            cad_to_usd_at_pricing: 1.,
            contracts,
        }),
    })
    .unwrap();
    let policy = prepared
        .policy(ts(2026, 1))
        .unwrap()
        .with_observed_forecast(reference_run)
        .unwrap();
    let opening_book = PortfolioState::new(100_000., 0.6);
    let make_runner = |policy, restore| {
        let runner = MCRunner::with_strategy_and_portfolio(
            HousingMarket {
                local_currency,
                omit_rate_after_opening,
                base: testkit::block1_sampler(
                    testkit::flat_series(0., 0., 0., 0.),
                    ts(2026, 1),
                    "housing-continuation",
                ),
                spike: taxable_sale,
                deaths: if terminal {
                    let household = sim::HouseholdSnapshot::from_log(&prior).unwrap();
                    household
                        .sorted_alive_member_ids()
                        .into_iter()
                        .map(|member| testkit::ForcedDeathSampler {
                            household: household.id().unwrap(),
                            member,
                            death_month: Some(6),
                        })
                        .collect()
                } else {
                    vec![]
                },
            },
            policy_archive::RestoringPolicy {
                base: policy,
                enabled: restore,
            },
            test_support::monthly_turns((2026, 1), 25),
            opening_book.clone(),
        );
        if local_currency {
            runner.with_currency_policy(sim::currency_accounting::CurrencyPolicy {
                initial_cad_to_usd: 1.,
                expected_us_inflation_annual: 0.,
                expected_ca_inflation_annual: 0.,
            })
        } else {
            runner
        }
    };
    let types: BTreeMap<_, _> = opening_book
        .accounts()
        .map(|(id, a)| (*id, a.account_type))
        .collect();
    let table_index = tax_optimize::settlement_rewriter::AnnualOpeningTableIndex {
        bc_indexation: Default::default(),
        opening_year: 2026,
        opening_index: tax::numeraire::TableIndices::BASE,
    };
    let make_rewriter = || {
        let seq = SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types.clone());
        let tax = if local_currency {
            TaxSettlementRewriter::new_nominal(
                types.clone(),
                BTreeMap::new(),
                Default::default(),
                table_index,
            )
        } else {
            TaxSettlementRewriter::new(types.clone(), BTreeMap::new(), Default::default())
        }
        .with_consumption_funding(true)
        .with_tax_forecast(reference_run);
        ChainedRewriter::new(seq, tax)
    };
    let (runner, mut result) = if reference_run {
        let binding = "a".repeat(64); // Synthetic fixture identity, not reserved futures.
        let capture = make_runner(
            policy.capture_accounted_reference(binding.clone()).unwrap(),
            true,
        );
        let mut rewriter = make_rewriter();
        let mut session = capture.begin_path_with_rewriter(&prior, 42, &mut rewriter);
        // Preserve the same reference and housing/tax states across purchase,
        // inflation, annual settlement and the sale/forecast boundary.
        for count in [0, 1, 4, 2, 5, 1] {
            session.advance(count).unwrap();
        }
        if terminal {
            assert!(session.is_complete());
            let completed = session.completed_turns();
            assert_eq!(session.advance(100).unwrap(), 0);
            assert_eq!(session.completed_turns(), completed);
        }
        let (captured, state) = session.finish().unwrap();
        let reference = state.into_inner().into_accounted_reference();
        if terminal {
            assert!(
                reference.is_err(),
                "truncated reference must remain incomplete"
            );
            (capture, captured)
        } else {
            let reference = reference.unwrap();
            let retained = serde_json::to_vec(&reference).unwrap();
            let reference: strategy::conditional_plan::reference::AccountedReference =
                serde_json::from_slice(&retained).unwrap();
            assert_eq!(serde_json::to_vec(&reference).unwrap(), retained);
            assert_eq!(reference.binding(), binding);
            assert_eq!(reference.financial_wealth().len(), 25);
            assert!(
                prepared
                    .policy(ts(2026, 1))
                    .unwrap()
                    .with_observed_forecast(true)
                    .unwrap()
                    .with_accounted_reference(&"b".repeat(64), reference.clone())
                    .is_err()
            );
            let policy = prepared
                .policy(ts(2026, 1))
                .unwrap()
                .with_observed_forecast(true)
                .unwrap()
                .with_accounted_reference(&binding, reference)
                .unwrap();
            let runner = make_runner(policy, false);
            let repeated = runner
                .run_path_with_rewriter(&prior, 42, &mut make_rewriter())
                .unwrap();
            assert_eq!(
                serde_json::to_value(actions(&captured)).unwrap(),
                serde_json::to_value(actions(&repeated)).unwrap(),
                "reference-world replay changed native decisions"
            );
            assert_eq!(
                captured.portfolio_state.total_balance(),
                repeated.portfolio_state.total_balance()
            );
            (runner, repeated)
        }
    } else {
        let runner = make_runner(policy, true);
        let result = runner
            .run_path_with_rewriter(&prior, 42, &mut make_rewriter())
            .unwrap();
        (runner, result)
    };
    if local_currency {
        let receipts: Vec<_> = result
            .log
            .iter()
            .filter(|e| e.variant == sim::housing_accounting::VARIANT)
            .map(|e| sim::housing_accounting::decode(e).unwrap())
            .collect();
        let lived = if terminal { 6 } else { 25 };
        // Both spouses die in month 6, after it is decided: the month is
        // carried out as decided (its housing and spending paid from the
        // estate, its pay credited), so it has a receipt too. Only the months
        // lived are scored.
        let decided = if terminal { 7 } else { 25 };
        assert_eq!(receipts.len(), decided);
        for (m, receipt) in receipts.iter().enumerate() {
            let price = receipt
                .valuation
                .expect("native housing must use nominal accounting");
            assert!((price.opening.usd_price_level() - 1.02_f64.powi(m as i32)).abs() < 1e-10);
            assert!((price.opening.cad_price_level() - 1.04_f64.powi(m as i32)).abs() < 1e-10);
        }
        if owned {
            // First closing value grows with Canadian prices; contracted debt
            // is nominal and does not receive that inflation adjustment.
            assert!((receipts[0].home_value_cad - 104_000.).abs() < 1e-8);
            assert!((receipts[0].mortgage_balance_cad - 80_000.).abs() < 1e-8);
            if !terminal {
                assert!(
                    (receipts[11].home_value_cad
                        - 100_000. * 1.04_f64.powi(12) * if taxable_sale { 11. } else { 1. })
                    .abs()
                        < 1e-8
                );
                assert!(receipts[12].sale_proceeds_usd > 0.);
                assert_eq!(receipts[12].home_value_cad, 0.);
            }
        }
        let report_policy = tax_optimize::nominal_report::NominalReportPolicy {
            table_index,
            withholding_rates: BTreeMap::new(),
            initial_ca_loss_banks: BTreeMap::new(),
            initial_us_carryover: Default::default(),
            tax_fx_pinned: false,
        };
        let report = tax_optimize::nominal_report::replay(&result, &report_policy).unwrap();
        assert_eq!(
            report.years.iter().map(|y| y.year).collect::<Vec<_>>(),
            if terminal {
                vec![2025, 2026]
            } else {
                vec![2025, 2026, 2027]
            }
        );
        if taxable_sale {
            assert!(report.cash_tax_real_usd().to_f64_lossy() > 100_000.);
        }
        if !terminal {
            let next_year = &report.years[2];
            use rust_decimal::prelude::ToPrimitive;
            assert!(
                (next_year.table_index.us.value().to_f64().unwrap() - 1.02_f64.powi(12)).abs()
                    < 1e-10
            );
            assert!(
                (next_year.table_index.ca.value().to_f64().unwrap() - 1.04_f64.powi(12)).abs()
                    < 1e-10
            );
        }
        let mut scratch = sim::CompletedPathScratch::new();
        let view = runner.view_for_completed_path(&result, &mut scratch);
        let resources = scoring::trade_value::observe(&view).unwrap();
        let essentials = resources.details.essential_periods.as_ref().unwrap();
        assert_eq!(essentials.len(), lived);
        for (month, (period, receipt)) in essentials.iter().zip(&receipts).enumerate() {
            assert_eq!(period.month, month);
            assert_eq!(
                period.need_usd,
                receipt.observation.as_ref().unwrap().essential_demand_usd
            );
        }
        assert_eq!(
            essentials.iter().map(|p| p.shortfall_usd).sum::<f64>(),
            scoring::score_path(&view).essential_shortfall
        );
        let opening = resources.opening_budget.unwrap();
        // The selected housing choice funds the rent premium in essentials;
        // only travel remains in the flexible target. Do not charge it twice
        // when reporting either spending room or monthly planned spending.
        assert!((opening.flexible_target_usd - 200.).abs() < 0.01);
        assert_eq!(
            opening.essential_target_usd,
            receipts[0]
                .observation
                .as_ref()
                .unwrap()
                .essential_demand_usd
        );
        assert_eq!(
            scoring::monthly_profile_from_view(&view).planned_flex[0],
            opening.flexible_target_usd
        );
        let spent: f64 = view
            .collect_withdrawals_by_month()
            .iter()
            .flatten()
            .map(|w| w.total().to_f64_lossy())
            .sum();
        let sale: f64 = receipts.iter().map(|r| r.sale_proceeds_usd).sum();
        let expected = 100_000. + 5000. * decided as f64 - spent + sale
            - report.cash_tax_real_usd().to_f64_lossy();
        assert!((result.portfolio_state.total_balance() - expected).abs() < 0.01);
        if terminal {
            let observation = scoring::trade_value::observe(&view).unwrap();
            let last = receipts.last().unwrap();
            let equity = (last.home_value_cad - last.mortgage_balance_cad - last.unpaid_costs_cad)
                / last.valuation.unwrap().closing.usd_price_level();
            assert_eq!(observation.lifespan_months, lived as u32);
            assert!(
                (observation.terminal_wealth_usd - result.portfolio_state.total_balance() - equity)
                    .abs()
                    < 0.01
            );
        }
        // Independent replay must not trust a modified cached occurrence map.
        result.currency.as_mut().unwrap().observed.clear();
        assert!(
            tax_optimize::nominal_report::replay(&result, &report_policy)
                .unwrap_err()
                .to_string()
                .contains("differs from source observations")
        );
        return;
    }
    let taxes_paid: f64 = result
        .log
        .iter()
        .filter_map(|e| match cashflow::codec::decode(e) {
            Ok(CashflowEvent::TaxPaid { amount, .. }) => Some(amount.to_f64_lossy()),
            _ => None,
        })
        .sum();
    if taxable_sale {
        assert!(
            taxes_paid > 100_000.,
            "sale gain must reach native tax settlement, paid={taxes_paid}, actions={:?}",
            actions(&result)
                .into_iter()
                .filter(|a| matches!(a, Action::ExogenousDebit { .. }))
                .collect::<Vec<_>>()
        );
    }
    let mut scratch = sim::CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    let withdrawals = view.collect_withdrawals_by_month();
    if terminal {
        // Month 6 is decided before its deaths and carried out from the
        // estate, its pay credited; nothing after it.
        assert!(withdrawals[..7].iter().all(Option::is_some));
        assert!(withdrawals[7..].iter().all(Option::is_none));
        let spent: f64 = withdrawals
            .iter()
            .flatten()
            .map(|w| w.total().to_f64_lossy())
            .sum();
        assert!(
            (view.portfolio().state().total_balance()
                - (100_000. + 5000. * 7. - spent - taxes_paid))
                .abs()
                < 0.01
        );
        let receipts: Vec<_> = result
            .log
            .iter()
            .filter(|e| e.variant == sim::housing_accounting::VARIANT)
            .map(|e| sim::housing_accounting::decode(e).unwrap())
            .collect();
        assert_eq!(receipts.len(), 7);
        let last = receipts.last().unwrap();
        let equity = last.home_value_cad - last.mortgage_balance_cad - last.unpaid_costs_cad;
        assert_eq!(equity > 0., owned);
        let observation = scoring::trade_value::observe(&view).unwrap();
        assert_eq!(observation.lifespan_months, 6);
        assert!(
            (observation.terminal_wealth_usd - view.portfolio().state().total_balance() - equity)
                .abs()
                < 0.01
        );
        assert_eq!(observation.details.essential_periods.unwrap().len(), 6);
        return;
    }
    assert_eq!(
        withdrawals[0].as_ref().unwrap().essential.to_f64_lossy(),
        if owned { 23_000. } else { 1050. }
    );
    assert_eq!(
        withdrawals[12].as_ref().unwrap().essential.to_f64_lossy(),
        1000.
    );
    let spent: f64 = withdrawals
        .iter()
        .flatten()
        .map(|w| w.total().to_f64_lossy())
        .sum();
    let sale_cash: f64 = result
        .log
        .iter()
        .filter(|e| e.variant == sim::housing_accounting::VARIANT)
        .map(|e| {
            sim::housing_accounting::decode(e)
                .unwrap()
                .sale_proceeds_usd
        })
        .sum();
    assert!(
        (view.portfolio().state().total_balance()
            - (100_000. + 5000. * 25. - spent + sale_cash - taxes_paid))
            .abs()
            < 0.01
    );
    assert_eq!(scoring::score_path(&view).essential_shortfall, 0.);
    let receipts: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.variant == sim::housing_accounting::VARIANT)
        .map(|e| sim::housing_accounting::decode(e).unwrap())
        .collect();
    assert_eq!(receipts.len(), 25);
    if owned {
        assert_eq!(receipts[0].cash_cost_usd, 22_100.);
        assert_eq!(receipts[0].mortgage_balance_cad, 80_000.);
        assert!(receipts[1].mortgage_balance_cad < receipts[0].mortgage_balance_cad);
        assert!(receipts[..12].iter().all(|r| r.service_usd == 800.));
        assert!(
            receipts[12..]
                .iter()
                .all(|r| r.service_usd == 0. && r.home_value_cad == 0.)
        );
        assert_eq!(receipts[12].sale_tax.len(), 1);
        assert_eq!(
            receipts[12].sale_tax[0].us_short_term_usd,
            if taxable_sale { 943_000. } else { 0. }
        );
        let gains: Vec<_> = result
            .log
            .iter()
            .filter_map(|e| match cashflow::codec::decode(e) {
                Ok(CashflowEvent::IncomeObserved { amount, facets, .. })
                    if facets.tax == TaxFacet::RealizedSTCGUS =>
                {
                    Some((amount, facets.category))
                }
                _ => None,
            })
            .collect();
        if taxable_sale {
            assert!(
                gains
                    .iter()
                    .any(|(amount, category)| amount.to_f64_lossy() == 943_000.
                        && *category == CategoryFacet::TaxObservation)
            );
            // The next month credits only actual salary, never the tax-only gain.
            assert_eq!(
                withdrawals[13]
                    .as_ref()
                    .unwrap()
                    .income_offset
                    .to_f64_lossy(),
                5000.
            );
        }
        assert_eq!(receipts[12].sale_tax[0].us_long_term_usd, 0.);
        assert!(sale_cash > 15_000.);
        // Capital payments never count as consumption; shelter is delivered
        // and valued throughout the actual occupied period only.
        let resource: f64 = receipts
            .iter()
            .zip(withdrawals.iter().flatten())
            .map(|(r, w)| r.consumption_usd(w).unwrap())
            .sum();
        let funded_housing: f64 = receipts.iter().map(|r| r.cash_cost_usd).sum();
        assert!((resource - (spent - funded_housing + 12. * 800.)).abs() < 0.01);
    } else {
        assert!(
            receipts
                .iter()
                .all(|r| r.cash_cost_usd == 0. && r.service_usd == 0.)
        );
    }
}

#[test]
fn account_fund_routes_preserve_growth_and_native_dividend_tax_with_compact_logs() {
    use domain::{YearMonth, rate::ReturnRate, symbol::Symbol};
    use market::historical::fund_history::FundMonth;
    use sim::{
        BlockBootstrapSampler, Column, IdentityRewriter, ReplayChain,
        account_market::{AccountMarkets, CapitalDistributionTax, IncomeKind, Route},
        dated_market::DatedMarket,
    };
    let months = 6;
    let mut prior = log(0, 0, TaxFacet::TaxFree);
    let member = sim::household_state::HouseholdSnapshot::from_log(&prior)
        .unwrap()
        .alive_member_ids()
        .next()
        .unwrap();
    let (mut book, taxable, retirement) =
        mixed_book_kind(100_000., 100_000., AccountType::Plan457b);
    // The lot-free fixture starts entirely in equities. Establish explicit
    // look-through mixes so the bond route must actually pay distributions.
    let mut counter = 0;
    book.apply_rebalance(&taxable, 50_000., 0., ts(2026, 1).date(), 991, &mut counter);
    book.apply_rebalance(
        &retirement,
        20_000.,
        0.,
        ts(2026, 1).date(),
        991,
        &mut counter,
    );
    assert!(book.account(&taxable).unwrap().bond.value() > 0.);
    for (id, kind) in [
        (taxable, AccountType::Taxable),
        (retirement, AccountType::Plan457b),
    ] {
        prior
            .append(portfolio::build_account_event(
                &portfolio::AccountEvent::Opened {
                    id,
                    legal_owners: std::collections::BTreeSet::from([member]),
                    tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
                    account_type: kind,
                    brokerage: None,
                    opened_at: ts(2026, 1).date(),
                    currency: CurrencyFacet::Usd,
                },
                EventId::new(),
                ts(2026, 1),
                ingest_actor(),
            ))
            .unwrap();
    }
    let calendar = vec![
        YearMonth::new(2020, 1).unwrap(),
        YearMonth::new(2020, 2).unwrap(),
    ];
    let columns = [
        ("SYNTH_STOCKS", 0.),
        ("SYNTH_BONDS", 0.5),
        (sim::inflation::US_CONTRACT, 0.),
        ("SYNTH_BOND_INTEREST", 0.25),
        ("SYNTH_DIV_FGN_QUAL", 0.02),
        ("SYNTH_DIV_WHT_QUAL", 0.01),
    ]
    .into_iter()
    .map(|(name, value)| Column::Sampled {
        symbol: Symbol::new(name),
        series: vec![ReturnRate::new(rust_decimal::Decimal::try_from(value).unwrap()); 2],
    })
    .collect();
    let history = |total, cash, capital| {
        calendar
            .iter()
            .map(|month| FundMonth {
                month: *month,
                nominal_total_return: total,
                distribution_yield: cash,
                capital_gain_distribution_yield: capital,
                quoted_price_return: total - cash - capital,
            })
            .collect::<Vec<_>>()
    };
    let deck = DatedMarket::new(calendar.clone(), columns)
        .unwrap()
        .with_observed_fund("BOND", &history(-0.01, 0.005, 0.003))
        .unwrap()
        .with_observed_fund("MIXED", &history(0.02, 0.01, 0.004))
        .unwrap();
    let routes = std::sync::Arc::new(
        AccountMarkets::new(
            &deck,
            BTreeMap::from([
                (
                    taxable,
                    Route::BondFund {
                        fund: "BOND".into(),
                        income: IncomeKind::OrdinaryDividendUs,
                        capital_distributions: Some(
                            CapitalDistributionTax::UsRicLongTermCaForeignIncome,
                        ),
                    },
                ),
                (
                    retirement,
                    Route::ReinvestingFund {
                        fund: "MIXED".into(),
                    },
                ),
            ]),
        )
        .unwrap(),
    );
    let turns = test_support::monthly_turns((2026, 1), months);
    let chain = ReplayChain::capture(
        BlockBootstrapSampler::from_columns(
            deck.into_columns(),
            1,
            0,
            ts(2026, 1),
            events::SamplerId("account-fund-test".into()),
        ),
        &prior,
        &turns,
        &[991],
    );
    let forecast = prepared(0., 0., months);
    let policy = || {
        NativePolicy::new(schedule(&forecast), ts(2026, 1))
            .unwrap()
            .with_account_markets(routes.clone())
    };
    let full =
        MCRunner::with_strategy_and_portfolio(chain.clone(), policy(), turns.clone(), book.clone())
            .with_rebalance_policy(1., 1)
            .run_path_with_rewriter(&prior, 991, &mut IdentityRewriter)
            .unwrap();
    let replay =
        MCRunner::with_strategy_and_portfolio(chain.clone(), policy(), turns.clone(), book.clone())
            .with_rebalance_policy(1., 1)
            .with_compact_trade_log()
            .run_path_with_rewriter(&prior, 991, &mut IdentityRewriter)
            .unwrap();
    let with_generic_dividends =
        MCRunner::with_strategy_and_portfolio(chain, policy(), turns, book.clone())
            .with_rebalance_policy(1., 1)
            .with_foreign_dividend_emission()
            .run_path_with_rewriter(&prior, 991, &mut IdentityRewriter)
            .unwrap();
    assert_eq!(
        full.portfolio_state.total_balance().to_bits(),
        replay.portfolio_state.total_balance().to_bits()
    );
    for result in [&full, &replay, &with_generic_dividends] {
        let a = result.portfolio_state.account(&retirement).unwrap();
        assert!((a.balance() - 100_000. * 1.02_f64.powi(months as i32)).abs() < 1e-7);
        assert_eq!(
            a.stock_fraction(),
            book.account(&retirement).unwrap().stock_fraction()
        );
        assert!(!result.portfolio_state.can_fund(&retirement));
    }
    let cash = |result: &sim::runner::PathResult| {
        result
            .log
            .iter()
            .filter_map(|e| cashflow::codec::decode_with_valuation(e).ok())
            .filter_map(|(event, valuation)| match event {
                CashflowEvent::IncomeObserved {
                    id,
                    member: owner,
                    amount,
                    facets,
                    ..
                } if id == "fund_dividend" => {
                    assert_eq!(owner, member);
                    assert_eq!(facets.tax, TaxFacet::OrdinaryDividendUS);
                    assert_eq!(facets.category, CategoryFacet::TaxObservation);
                    Some((amount, valuation.unwrap()))
                }
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let capital = |result: &sim::runner::PathResult| {
        result
            .log
            .iter()
            .filter_map(|e| cashflow::codec::decode_with_valuation(e).ok())
            .filter_map(|(event, valuation)| match event {
                CashflowEvent::IncomeObserved {
                    id,
                    member: owner,
                    amount,
                    facets,
                    ..
                } if id == "fund_capital_distribution" => {
                    assert_eq!(owner, member);
                    assert_eq!(facets.tax, TaxFacet::CapitalGainDistributionUS);
                    assert_eq!(facets.category, CategoryFacet::TaxObservation);
                    Some((amount, valuation.unwrap()))
                }
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(capital(&full), capital(&replay));
    let capital_receipts = capital(&full);
    assert_eq!(
        capital_receipts.len(),
        months,
        "retirement fund payouts remain sheltered"
    );
    for (month, (amount, _)) in capital_receipts.iter().enumerate() {
        assert!(
            (amount.to_f64_lossy()
                - book.account(&taxable).unwrap().bond.value()
                    * 0.99_f64.powi(month as i32)
                    * 0.003)
                .abs()
                < 1e-7
        );
    }
    assert_eq!(cash(&full), cash(&replay));
    let receipts = cash(&full);
    assert_eq!(receipts.len(), months);
    let opening_bonds = book.account(&taxable).unwrap().bond.value();
    for (month, (amount, _)) in receipts.iter().enumerate() {
        assert!(
            (amount.to_f64_lossy() - opening_bonds * 0.99_f64.powi(month as i32) * 0.005).abs()
                < 1e-7
        );
    }
    assert!(
        full.portfolio_state
            .clone()
            .take_investment_income()
            .is_empty()
    );
}

#[test]
fn dated_policy_binds_exact_observations_and_both_return_and_inflation_forecasts() {
    use domain::YearMonth;
    use sim::{
        dated_market::DatedMarket,
        market_forecast::{DatedForecast, GlobalForecast},
    };
    use strategy::conditional_plan::native::{
        NativeAccounting, NativeSpec, NativeSpending, PreparedNative,
    };
    let base = GlobalForecast::household();
    let deck = || {
        DatedMarket::global(base)
            .unwrap()
            .window(
                YearMonth::new(2000, 1).unwrap(),
                YearMonth::new(2010, 12).unwrap(),
            )
            .unwrap()
    };
    let deck = deck();
    let moments = DatedForecast::bind(&deck)
        .unwrap()
        .opening_moments(&deck)
        .unwrap();
    let currency =
        sim::currency_accounting::CurrencyPolicy::from_shared_calendar(0.75, deck.columns())
            .unwrap();
    let spec = NativeSpec {
        schema_version: 2,
        accounted_reference: false,
        spending: NativeSpending::Tpaw,
        accounting: Some(NativeAccounting {
            schema_version: 1,
            lot_selection: Default::default(),
            currency,
            tax_tables: tax::numeraire::AnnualOpeningTableIndex {
                bc_indexation: Default::default(),
                opening_year: 2026,
                opening_index: tax::numeraire::TableIndices::BASE,
            },
        }),
        market_forecast: None,
        dated_market_forecast: Some(DatedForecast::bind(&deck).unwrap()),
        expected_wealth_usd: 100_000.,
        assumptions: Assumptions {
            gamma: 2.,
            stock_monthly: moments.stock_monthly,
            bond_monthly: moments.bond_monthly,
            stock_annual_log_variance: moments.stock_annual_log_variance,
        },
        own: Forecast {
            income: vec![0.; 24],
            essential: vec![100.; 24],
            flexible: vec![0.; 24],
        },
        own_source: None,
        shared: vec![],
        housing: None,
    };
    let mut stale = spec.clone();
    let raw = deck.moments("SYNTH_STOCKS", "SYNTH_BONDS").unwrap();
    stale.assumptions.stock_monthly = raw.stock_monthly;
    stale.assumptions.bond_monthly = raw.bond_monthly;
    stale.assumptions.stock_annual_log_variance = raw.stock_annual_log_variance;
    assert!(
        PreparedNative::from_dated(stale, &deck).is_err(),
        "untrimmed forecasts must be re-prepared before anchored scoring"
    );
    let encoded = serde_json::to_value(&spec).unwrap();
    assert!(encoded.get("market_forecast").is_none());
    let decoded: NativeSpec = serde_json::from_value(encoded).unwrap();
    assert!(
        PreparedNative::from_dated(decoded, &deck)
            .unwrap()
            .policy(ts(2026, 1))
            .is_ok()
    );
    assert!(
        PreparedNative::new(spec.clone()).is_err(),
        "unresolved deck cannot use the whole-panel forecast"
    );
    let other_window = DatedMarket::global(base)
        .unwrap()
        .window(
            YearMonth::new(2001, 1).unwrap(),
            YearMonth::new(2010, 12).unwrap(),
        )
        .unwrap();
    assert!(PreparedNative::from_dated(spec.clone(), &other_window).is_err());
    let mut changed = spec.clone();
    changed.market_forecast = Some(base);
    assert!(
        PreparedNative::from_dated(changed, &deck).is_err(),
        "ambiguous market"
    );
    let mut changed = spec.clone();
    changed
        .dated_market_forecast
        .as_mut()
        .unwrap()
        .observations_sha256 = "a".repeat(64);
    assert!(PreparedNative::from_dated(changed, &deck).is_err());
    let mut changed = spec.clone();
    changed
        .dated_market_forecast
        .as_mut()
        .unwrap()
        .base
        .housing_calendar = false;
    assert!(PreparedNative::from_dated(changed, &deck).is_err());
    let mut changed = spec.clone();
    changed.assumptions.stock_monthly = base.moments().unwrap().stock_monthly;
    assert!(
        PreparedNative::from_dated(changed, &deck).is_err(),
        "full-panel return forecast must not leak into a shorter deck"
    );
    let mut changed = spec.clone();
    // Make the forecast observably stale. Periodic synthetic decks can have
    // identical full/window inflation means, so a different window alone is
    // not necessarily a different forecast.
    changed
        .accounting
        .as_mut()
        .unwrap()
        .currency
        .expected_us_inflation_annual += 0.01;
    assert!(
        PreparedNative::from_dated(changed, &deck).is_err(),
        "a mismatched inflation forecast must be rejected"
    );
    let market = sim::MarketSpec::Dated {
        deck: std::sync::Arc::new(deck),
        block_size: 12,
    };
    assert!(PreparedNative::for_market(spec.clone(), &market).is_ok());
    let original_market = sim::MarketSpec::GlobalDevelopedWithHousing {
        equity: base.equity,
        safe_asset: base.safe_asset,
        block_size: 12,
    };
    assert!(PreparedNative::for_market(spec.clone(), &original_market).is_err());
    let mut changed = spec;
    changed.dated_market_forecast = None;
    assert!(
        PreparedNative::for_market(changed, &market).is_err(),
        "supplying observations requires an explicit bound declaration"
    );
}
