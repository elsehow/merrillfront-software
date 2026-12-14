//! Integration test for `apply_exogenous_debits` (merrillfront-0me).
//!
//! Injects a fixed `Action::ExogenousDebit` on a single turn via an
//! `ActionRewriter`. Asserts that:
//!   1. Wealth drops by exactly the debit amount.
//!   2. Exactly one `CashflowEvent::TaxPaid` is emitted into the log.
//!
//! Prior log: a single Cash account with $200,000. A cash-account debit
//! realizes nothing (no lot drain, no IncomeObserved) so wealth drops by
//! exactly the debit amount — no realization noise to account for.
//!
//! Modelled on `crates/sim/tests/withdrawal_realization.rs` (prior log +
//! runner construction) and `crates/tax-optimize/tests/
//! settlement_debit_lands_in_runner.rs` (ActionRewriter injection pattern).

use std::collections::{BTreeMap, BTreeSet};

use cashflow::TaxJurisdiction;
use cashflow::TaxYear;
use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::{AccountId, EventId, MemberId};
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use portfolio::{AccountEvent, build_account_event};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::action::{Action, ExogenousDebitKind, TaxObligation};
use sim::action_rewriter::ActionRewriter;
use sim::view::SimView;
use sim::{MCRunner, MockSampler, MockStrategy};

fn ts(y: i32, m: u32, d: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, d).unwrap())
}

fn ingest_actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Build a prior log with a single Cash account holding `balance` USD.
fn prior_log_cash(account: AccountId, member: MemberId, balance: i64) -> EventLog {
    prior_log_cash_currency(account, member, balance, CurrencyFacet::Usd)
}

fn prior_log_cash_currency(
    account: AccountId,
    member: MemberId,
    balance: i64,
    currency: CurrencyFacet,
) -> EventLog {
    let mut log = EventLog::in_memory();
    let opened = ts(2020, 1, 1);
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: account,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type: AccountType::Cash,
            brokerage: None,
            opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
            currency,
        },
        EventId::new(),
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: account,
            amount: Currency::<USD>::new(Decimal::from(balance)),
            source: None,
        },
        EventId::new(),
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log
}

/// An `ActionRewriter` that appends a single fixed `Action::ExogenousDebit`
/// to whatever the strategy emits, once per turn.
struct InjectDebitRewriter {
    debit: Action,
}

impl ActionRewriter for InjectDebitRewriter {
    fn rewrite(
        &mut self,
        mut actions: Vec<Action>,
        _view: &SimView<'_>,
        _now: domain::time::Timestamp,
    ) -> Vec<Action> {
        actions.push(self.debit.clone());
        actions
    }
}

#[test]
fn exogenous_debit_reduces_wealth_and_emits_taxpaid() {
    let account = AccountId::new();
    let member = MemberId::new();
    let prior = prior_log_cash(account, member, 200_000);

    // The turn year is 2027, so TaxYear(2027).
    let turn = ts(2027, 6, 1);
    let debit_amount = 30_000i64;

    let mut attribution = BTreeMap::new();
    attribution.insert(account, Currency::<USD>::new(Decimal::from(debit_amount)));
    let debit_action = Action::ExogenousDebit {
        per_account_attribution: attribution,
        kind: ExogenousDebitKind::Tax {
            payments: vec![TaxObligation {
                jurisdiction: TaxJurisdiction::Us,
                year: TaxYear(2027),
                amount: Currency::<USD>::new(Decimal::from(debit_amount)),
            }],
        },
    };

    // NoStrategy (MockStrategy emitting nothing is fine; use an allocation
    // no-op so fold_portfolio is the identity). The debit is injected by the
    // rewriter, not the strategy.
    let strategy = MockStrategy::new(
        StrategyId("noop".into()),
        Action::Allocation(sim::action::AllocationDecision {
            stock_fraction: 0.0,
            per_account: std::collections::BTreeMap::new(),
        }),
    );
    let turns = vec![turn];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();

    // Sum of starting account balances from the prior log (projected by runner).
    let before = runner.run_path(&prior, 0).portfolio_state.total_balance();

    let mut rewriter = InjectDebitRewriter {
        debit: debit_action,
    };
    let result = runner
        .run_path_with_rewriter(&prior, 0, &mut rewriter)
        .unwrap();

    let after = result.portfolio_state.total_balance();
    assert!(
        (before - after - 30_000.0).abs() < 1.0,
        "wealth must drop by the debit: before={before}, after={after}"
    );

    let taxpaid = result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter(|e| matches!(e, cashflow::CashflowEvent::TaxPaid { .. }))
        .count();
    assert_eq!(taxpaid, 1, "exactly one TaxPaid materialized into the log");
}

/// A premium paid from an RRSP or an IRA is a withdrawal from the plan, and
/// taxed as one (ITA s. 146(8); IRC §408(d)(1)): its owner is reported the
/// amount it paid out as the plan's distribution, as any withdrawal from it.
#[test]
fn a_premium_paid_from_a_plan_is_its_distribution() {
    for (kind, facet) in [
        (AccountType::Rrsp, cashflow::TaxFacet::RrspDistribution),
        (
            AccountType::TraditionalIra,
            cashflow::TaxFacet::TraditionalIraDistribution,
        ),
    ] {
        let account = AccountId::new();
        let member = MemberId::new();
        let mut prior = EventLog::in_memory();
        let opened = ts(2020, 1, 1);
        for event in [
            AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: kind,
                brokerage: None,
                opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
                currency: CurrencyFacet::Usd,
            },
            AccountEvent::Contributed {
                id: account,
                amount: Currency::<USD>::new(Decimal::from(200_000)),
                source: None,
            },
        ] {
            prior
                .append(build_account_event(
                    &event,
                    EventId::new(),
                    opened,
                    ingest_actor(),
                ))
                .unwrap();
        }
        let premium = Action::ExogenousDebit {
            per_account_attribution: BTreeMap::from([(
                account,
                Currency::<USD>::new(Decimal::from(5_000)),
            )]),
            kind: ExogenousDebitKind::InsurancePremium {
                coverage: Currency::<USD>::new(Decimal::from(1_000_000)),
            },
        };
        let strategy = MockStrategy::new(
            StrategyId("noop".into()),
            Action::Allocation(sim::action::AllocationDecision {
                stock_fraction: 0.0,
                per_account: BTreeMap::new(),
            }),
        );
        let runner = MCRunner::with_strategy_from_log(
            MockSampler::new(vec![]),
            strategy,
            vec![ts(2027, 6, 1)],
            &prior,
        )
        .unwrap();
        let mut rewriter = InjectDebitRewriter { debit: premium };
        let result = runner
            .run_path_with_rewriter(&prior, 0, &mut rewriter)
            .unwrap();
        let distributed: f64 = result
            .log
            .iter()
            .filter_map(|env| cashflow::codec::decode(env).ok())
            .filter_map(|event| match event {
                cashflow::CashflowEvent::IncomeObserved {
                    member: who,
                    amount,
                    facets,
                    ..
                } if facets.tax == facet && who == member => Some(amount.to_f64_lossy()),
                _ => None,
            })
            .sum();
        assert!(
            (distributed - 5_000.).abs() < 0.01,
            "{kind:?}: the premium's {distributed} reported as the plan's distribution"
        );
    }
}

/// A loss happens after the assessment's funding estimate; subsequent cash
/// arrives after assessment, demonstrating that payment is not a second return.
struct LossThenCash {
    inflation: bool,
}
impl sim::strategy::Strategy for LossThenCash {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("cash-stress".into())
    }
    fn init_path<V: sim::StrategyView>(&self, _: &V, _: u64) {}
    fn act<V: sim::StrategyView>(&self, _: &V, _: &(), _: Timestamp, _: u64) -> Vec<Action> {
        vec![]
    }
    fn fold_portfolio<V: sim::StrategyView>(
        &self,
        mut p: sim::PortfolioState,
        _: &(),
        _: &[Action],
        view: &V,
        t: Timestamp,
    ) -> sim::PortfolioState {
        if t.date().month() == 1 {
            // An explicit loss of half the cash, in each account's native
            // currency. This payment fixture does not exercise scalar strategy
            // reconciliation (whose aggregate input is USD).
            let loss = p
                .accounts()
                .map(|(id, account)| (*id, Currency::<USD>::from_f64(account.balance() * 0.5)))
                .collect();
            p.apply_exogenous_debit(&loss, false);
        }
        if self.inflation {
            let inflation = view.market().observed_inflation().unwrap();
            p.grow_with_nominal_contracts(0., 0., inflation, &BTreeMap::new());
        }
        p
    }
}
struct AssessOnce {
    account: AccountId,
}
impl ActionRewriter for AssessOnce {
    fn rewrite(
        &mut self,
        mut actions: Vec<Action>,
        _: &SimView<'_>,
        now: Timestamp,
    ) -> Vec<Action> {
        if now.date().month() == 1 {
            actions.push(Action::ExogenousDebit {
                // $80 looked affordable before the $50 loss.
                per_account_attribution: BTreeMap::from([(self.account, Currency::from_f64(80.))]),
                kind: ExogenousDebitKind::Tax {
                    payments: vec![
                        TaxObligation {
                            jurisdiction: TaxJurisdiction::Us,
                            year: TaxYear(2026),
                            amount: Currency::from_f64(60.),
                        },
                        TaxObligation {
                            jurisdiction: TaxJurisdiction::Ca,
                            year: TaxYear(2026),
                            amount: Currency::from_f64(20.),
                        },
                    ],
                },
            });
        } else {
            actions.push(Action::ExogenousCredit {
                per_account_attribution: BTreeMap::from([(self.account, Currency::from_f64(20.))]),
                kind: sim::action::ExogenousCreditKind::InsuranceProceeds,
            });
        }
        actions
    }
}
#[test]
fn post_return_shortage_remains_debt_and_is_paid_from_later_cash() {
    let id = AccountId::new();
    let prior = prior_log_cash(id, MemberId::new(), 100);
    for (months, cash, unpaid, paid) in [(1, 0., 30., 50.), (2, 0., 10., 70.), (3, 10., 0., 80.)] {
        let runner = MCRunner::with_strategy_from_log(
            MockSampler::new(vec![]),
            LossThenCash { inflation: false },
            (1..=months).map(|m| ts(2027, m, 1)).collect(),
            &prior,
        )
        .unwrap()
        .with_snapshot_months(0..months);
        let result = runner
            .run_path_with_rewriter(&prior, 0, &mut AssessOnce { account: id })
            .unwrap();
        let p = &result.portfolio_state;
        assert!((p.total_balance() - cash).abs() < 1e-8);
        assert!((p.unpaid_tax_usd() - unpaid).abs() < 1e-8);
        assert!(
            (p.net_worth_f64() - (cash - unpaid)).abs() < 1e-8,
            "unpaid tax must reduce the estate even with zero cash"
        );
        let receipts: Vec<_> = result
            .log
            .iter()
            .filter_map(|e| cashflow::codec::decode(e).ok())
            .filter_map(|e| match e {
                cashflow::CashflowEvent::TaxPaid { year, amount, .. } => {
                    assert_eq!(year, TaxYear(2026));
                    Some(amount.to_f64_lossy())
                }
                _ => None,
            })
            .collect();
        assert!((receipts.iter().sum::<f64>() - paid).abs() < 1e-8);
        assert!((paid + unpaid - 80.).abs() < 1e-8);
    }
}

#[test]
fn delayed_payments_and_estate_conserve_nominal_tax_through_inflation() {
    let id = AccountId::new();
    let prior = prior_log_cash(id, MemberId::new(), 100);
    for (months, cash, unpaid, nominal_paid) in
        [(1, 0., 30., 50.), (2, 0., 4., 75.), (3, 15., 0., 80.)]
    {
        let turns: Vec<_> = (1..=months).map(|m| ts(2027, m, 1)).collect();
        let emissions = turns
            .iter()
            .map(|t| {
                let inflation = match t.month() {
                    2 => Decimal::new(25, 2),
                    3 => Decimal::new(-2, 1),
                    _ => Decimal::ZERO,
                };
                market::codec::encode(
                    &market::MarketEvent::ReturnsObserved {
                        symbol: domain::symbol::Symbol::new(sim::inflation::US_CONTRACT),
                        return_: domain::rate::ReturnRate::new(inflation),
                    },
                    EventId::new(),
                    *t,
                    *t,
                    events::Actor::System(events::SystemActor::Sampler(events::SamplerId(
                        "arrears-inflation".into(),
                    ))),
                )
            })
            .collect();
        let chain = sim::ReplayChain::capture(MockSampler::new(emissions), &prior, &turns, &[42]);
        let book = MCRunner::with_strategy_from_log(
            MockSampler::new(vec![]),
            sim::NoStrategy,
            vec![],
            &prior,
        )
        .unwrap()
        .run_path(&prior, 42)
        .portfolio_state;
        let full = MCRunner::with_strategy_and_portfolio(
            chain.clone(),
            LossThenCash { inflation: true },
            turns.clone(),
            book.clone(),
        )
        .run_path_with_rewriter(&prior, 42, &mut AssessOnce { account: id })
        .unwrap();
        let replay = MCRunner::with_strategy_and_portfolio(
            chain.clone(),
            LossThenCash { inflation: true },
            turns,
            book,
        )
        .with_compact_trade_log()
        .run_path_with_rewriter(&prior, 42, &mut AssessOnce { account: id })
        .unwrap();
        let receipts = |result: &sim::runner::PathResult| {
            result
                .log
                .iter()
                .filter_map(|e| cashflow::codec::decode_with_valuation(e).ok())
                .filter_map(|e| match e {
                    (
                        cashflow::CashflowEvent::TaxPaid {
                            jurisdiction,
                            year,
                            amount,
                            paid_at,
                        },
                        valuation,
                    ) => Some((jurisdiction, year, amount, paid_at, valuation.unwrap())),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(receipts(&full), receipts(&replay));
        assert_eq!(full.portfolio_state, replay.portfolio_state);
        let p = &full.portfolio_state;
        assert!((p.total_balance() - cash).abs() < 1e-8);
        assert!((p.unpaid_tax_usd() - unpaid).abs() < 1e-8);
        assert!((p.net_worth_f64() - (cash - unpaid)).abs() < 1e-8);
        let paid: f64 = receipts(&full)
            .iter()
            .map(|(_, year, amount, date, valuation)| {
                assert_eq!(*year, TaxYear(2026));
                let level = valuation.usd_price_level().to_f64().unwrap();
                assert_eq!(level, if date.month() == 2 { 1.25 } else { 1. });
                amount.to_f64_lossy() * level
            })
            .sum();
        assert!((paid - nominal_paid).abs() < 1e-8);
        assert!((paid + unpaid * p.basis_price_level() - 80.).abs() < 1e-8);
    }
}

#[test]
fn tax_shortfall_cannot_raid_overlay_cash() {
    let mut book = sim::PortfolioState::new(0., 0.);
    let id = *book.account_ids().next().unwrap();
    let overlay = AccountId::new();
    book.credit_cad_cash_bucket(overlay, 100., CurrencyFacet::Usd);
    let runner = MCRunner::with_strategy_and_portfolio(
        MockSampler::new(vec![]),
        sim::NoStrategy,
        vec![ts(2027, 1, 1)],
        book,
    );
    let result = runner
        .run_path_with_rewriter(&EventLog::in_memory(), 42, &mut AssessOnce { account: id })
        .unwrap();
    assert_eq!(
        result.portfolio_state.account(&overlay).unwrap().balance(),
        100.
    );
    assert_eq!(result.portfolio_state.unpaid_tax_usd(), 80.);
    assert_eq!(result.portfolio_state.net_worth_f64(), 20.);
}

#[test]
fn cad_cash_payment_conserves_usd_liability_at_observed_fx() {
    struct ObservedFx;
    impl sim::strategy::Strategy for ObservedFx {
        type PathState = ();
        fn id(&self) -> StrategyId {
            StrategyId("fx-cash".into())
        }
        fn init_path<V: sim::StrategyView>(&self, _: &V, _: u64) {}
        fn act<V: sim::StrategyView>(&self, _: &V, _: &(), _: Timestamp, _: u64) -> Vec<Action> {
            vec![]
        }
        fn fold_portfolio<V: sim::StrategyView>(
            &self,
            mut p: sim::PortfolioState,
            _: &(),
            _: &[Action],
            _: &V,
            t: Timestamp,
        ) -> sim::PortfolioState {
            p.set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
                Decimal::new(5, 1),
                t,
            )));
            p
        }
    }
    let id = AccountId::new();
    let prior = prior_log_cash_currency(id, MemberId::new(), 100, CurrencyFacet::Cad);
    let runner = MCRunner::with_strategy_from_log(
        MockSampler::new(vec![]),
        ObservedFx,
        vec![ts(2027, 1, 1)],
        &prior,
    )
    .unwrap();
    let result = runner
        .run_path_with_rewriter(&prior, 42, &mut AssessOnce { account: id })
        .unwrap();
    let paid: f64 = result
        .log
        .iter()
        .filter_map(|e| cashflow::codec::decode(e).ok())
        .filter_map(|e| match e {
            cashflow::CashflowEvent::TaxPaid { amount, .. } => Some(amount.to_f64_lossy()),
            _ => None,
        })
        .sum();
    assert_eq!(paid, 50., "C$100 funds US$50 at observed FX");
    assert_eq!(result.portfolio_state.total_balance(), 0.);
    assert_eq!(result.portfolio_state.unpaid_tax_usd(), 30.);
    assert_eq!(result.portfolio_state.net_worth_f64(), -30.);
}

struct NominalAssessment {
    account: AccountId,
    refund: bool,
}
impl ActionRewriter for NominalAssessment {
    fn rewrite(
        &mut self,
        mut actions: Vec<Action>,
        _: &SimView<'_>,
        now: Timestamp,
    ) -> Vec<Action> {
        let action = if now.month() == 1 {
            if self.refund {
                Action::ExogenousCredit {
                    per_account_attribution: BTreeMap::from([(
                        self.account,
                        Currency::from_f64(100.),
                    )]),
                    kind: sim::action::ExogenousCreditKind::NominalTaxRefund {
                        year: TaxYear(2026),
                    },
                }
            } else {
                Action::ExogenousDebit {
                    per_account_attribution: BTreeMap::from([(
                        self.account,
                        Currency::from_f64(100.),
                    )]),
                    kind: ExogenousDebitKind::NominalTax {
                        payments: vec![sim::action::NominalTaxObligation {
                            jurisdiction: TaxJurisdiction::Us,
                            year: TaxYear(2026),
                            amount_nominal_usd: Currency::from_f64(100.),
                        }],
                    },
                }
            }
        } else {
            Action::ExogenousCredit {
                per_account_attribution: BTreeMap::from([(self.account, Currency::from_f64(20.))]),
                kind: sim::action::ExogenousCreditKind::TaxRefund {
                    year: TaxYear(2026),
                },
            }
        };
        let envelope =
            sim::action::codec::encode(&action, EventId::new(), now, now, ingest_actor());
        assert_eq!(envelope.schema_version, 12);
        let decoded = sim::action::codec::decode(&envelope).unwrap();
        assert_eq!(decoded, action);
        actions.push(decoded);
        actions
    }
}

#[test]
fn nominal_assessment_survives_same_month_inflation_and_partial_payment() {
    let id = AccountId::new();
    let prior = prior_log_cash(id, MemberId::new(), 100);
    for (months, expected_cash, expected_debt, nominal_paid) in
        [(1, 0., 30., 62.5), (2, 0., 17.5, 82.5), (3, 2.5, 0., 100.)]
    {
        let (full, replay) = nominal_path(&prior, id, months, false, false);
        for result in [full, replay] {
            assert!((result.portfolio_state.total_balance() - expected_cash).abs() < 1e-8);
            assert!((result.portfolio_state.unpaid_tax_usd() - expected_debt).abs() < 1e-8);
            let paid: f64 = result
                .log
                .iter()
                .filter_map(|e| cashflow::codec::decode_with_valuation(e).ok())
                .filter_map(|(event, valuation)| match event {
                    cashflow::CashflowEvent::TaxPaid { amount, .. } => Some(
                        amount.to_f64_lossy()
                            * valuation.unwrap().usd_price_level().to_f64().unwrap(),
                    ),
                    _ => None,
                })
                .sum();
            assert!((paid - nominal_paid).abs() < 1e-8);
            assert!(
                (paid
                    + result.portfolio_state.unpaid_tax_usd()
                        * result.portfolio_state.basis_price_level()
                    - 100.)
                    .abs()
                    < 1e-8
            );
        }
    }
}

#[test]
fn nominal_refund_uses_payment_price_and_actual_receiving_account_currency() {
    for (currency, fx, expected) in [
        (CurrencyFacet::Usd, false, 130.),
        (CurrencyFacet::Cad, true, 105.),
    ] {
        let id = AccountId::new();
        let prior = prior_log_cash_currency(id, MemberId::new(), 100, currency);
        let (full, replay) = nominal_path(&prior, id, 1, true, fx);
        for result in [full, replay] {
            assert!(
                (result.portfolio_state.total_balance() - expected).abs() < 1e-8,
                "refund must add real USD80 at P1.25: currency={currency:?}, actual={}, expected={expected}, native={} fx={:?}",
                result.portfolio_state.total_balance(),
                result.portfolio_state.account(&id).unwrap().balance(),
                result.portfolio_state.cad_to_usd()
            );
            let receipts: Vec<_> = result
                .log
                .iter()
                .filter(|e| e.variant == "CashflowEvent::TaxRefunded")
                .collect();
            assert_eq!(receipts.len(), 1);
            let (cashflow::CashflowEvent::TaxRefunded { amount, .. }, Some(value)) =
                cashflow::codec::decode_with_valuation(receipts[0]).unwrap()
            else {
                panic!("missing priced refund")
            };
            assert_eq!(amount.amount(), Decimal::from(80));
            assert_eq!(
                amount.amount() * value.usd_price_level(),
                Decimal::from(100)
            );
            assert_eq!(result.portfolio_state.unpaid_tax_usd(), 0.);
        }
    }
}

fn nominal_path(
    prior: &EventLog,
    account: AccountId,
    months: u32,
    refund: bool,
    fx: bool,
) -> (sim::runner::PathResult, sim::runner::PathResult) {
    let turns: Vec<_> = (1..=months).map(|m| ts(2027, m, 1)).collect();
    let emissions: Vec<_> = turns
        .iter()
        .flat_map(|t| {
            let mut entries = vec![(
                sim::inflation::US_CONTRACT,
                match t.month() {
                    1 => Decimal::new(25, 2),
                    2 => Decimal::new(-2, 1),
                    _ => Decimal::ZERO,
                },
            )];
            if fx {
                entries.push(("SYNTH_CADUSD", Decimal::from(2)));
            }
            entries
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
                        ingest_actor(),
                    )
                })
                .collect::<Vec<_>>()
        })
        .collect();
    let book =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), sim::NoStrategy, vec![], prior)
            .unwrap()
            .run_path(prior, 73)
            .portfolio_state;
    // Each month opens at its CAD/USD level; its inflation is drawn after
    // it is decided.
    let (opening, emissions): (Vec<_>, Vec<_>) = emissions.into_iter().partition(|e| {
        market::codec::decode(e).is_ok_and(
            |market::MarketEvent::ReturnsObserved { symbol, .. }| symbol.as_str() == "SYNTH_CADUSD",
        )
    });
    let by_turn = |events: &[events::EventEnvelope]| -> Vec<Vec<events::EventEnvelope>> {
        turns
            .iter()
            .map(|t| {
                events
                    .iter()
                    .filter(|e| e.occurred_at == *t)
                    .cloned()
                    .collect()
            })
            .collect()
    };
    let driver = sim::FrozenDriver {
        seed: 73,
        openings: by_turn(&opening),
        turn_timestamps: turns.clone(),
        emissions: by_turn(&emissions),
    };
    let full = MCRunner::with_strategy_and_portfolio(
        MockSampler::new(emissions).with_opening(opening),
        LossThenCash { inflation: true },
        turns.clone(),
        book.clone(),
    )
    .run_path_with_rewriter(prior, 73, &mut NominalAssessment { account, refund })
    .unwrap();
    // Refunds and nominal tax are base accounting, not optional overlays.
    let replay = MCRunner::with_strategy_and_portfolio(
        sim::ReplayChain::new([driver]),
        LossThenCash { inflation: true },
        turns,
        book,
    )
    .with_compact_trade_log()
    .run_path_with_rewriter(prior, 73, &mut NominalAssessment { account, refund })
    .unwrap();
    (full, replay)
}
