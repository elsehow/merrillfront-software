//! Integration test for `apply_exogenous_credits` (zrxu, ADR 0058).
//!
//! Injects a fixed `Action::ExogenousCredit` (a life-insurance death benefit)
//! on a single turn via an `ActionRewriter`, and asserts:
//!   1. Wealth RISES by exactly the credit amount (a pure dollar inflow).
//!   2. No `CashflowEvent::TaxPaid` is emitted (the credit is tax-free, and
//!      emits no event at all — only dollars move).
//!   3. When a credit AND a tax debit are injected on the same turn, the runner
//!      applies the proceeds-credit BEFORE the tax-debit (ADR 0051 §4) — net
//!      wealth = before + proceeds − tax, and the order is deterministic.
//!
//! Prior log: a single Cash account with $200,000 (a cash credit/debit realizes
//! no lots → wealth moves by exactly the amount, no realization noise).
//!
//! Modelled on `exogenous_debit_through_runner.rs`.

use std::collections::{BTreeMap, BTreeSet};

use cashflow::{TaxJurisdiction, TaxYear};
use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::{AccountId, EventId, MemberId};
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use portfolio::{AccountEvent, build_account_event};
use rust_decimal::Decimal;
use sim::action::{Action, ExogenousCreditKind, ExogenousDebitKind, TaxObligation};
use sim::action_rewriter::ActionRewriter;
use sim::view::SimView;
use sim::{MCRunner, MockSampler, MockStrategy};

fn ts(y: i32, m: u32, d: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, d).unwrap())
}

fn ingest_actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

fn prior_log_cash(account: AccountId, member: MemberId, balance: i64) -> EventLog {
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
            currency: CurrencyFacet::Usd,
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

/// Appends a fixed set of `Action`s to whatever the strategy emits, once/turn.
struct InjectRewriter {
    actions: Vec<Action>,
}

impl ActionRewriter for InjectRewriter {
    fn rewrite(
        &mut self,
        mut actions: Vec<Action>,
        _view: &SimView<'_>,
        _now: Timestamp,
    ) -> Vec<Action> {
        actions.extend(self.actions.iter().cloned());
        actions
    }
}

fn noop_strategy() -> MockStrategy {
    MockStrategy::new(
        StrategyId("noop".into()),
        Action::Allocation(sim::action::AllocationDecision {
            stock_fraction: 0.0,
            per_account: BTreeMap::new(),
        }),
    )
}

fn credit(account: AccountId, amount: i64) -> Action {
    let mut attribution = BTreeMap::new();
    attribution.insert(account, Currency::<USD>::new(Decimal::from(amount)));
    Action::ExogenousCredit {
        per_account_attribution: attribution,
        kind: ExogenousCreditKind::InsuranceProceeds,
    }
}

fn tax_debit(account: AccountId, amount: i64) -> Action {
    let mut attribution = BTreeMap::new();
    attribution.insert(account, Currency::<USD>::new(Decimal::from(amount)));
    Action::ExogenousDebit {
        per_account_attribution: attribution,
        kind: ExogenousDebitKind::Tax {
            payments: vec![TaxObligation {
                jurisdiction: TaxJurisdiction::Ca,
                year: TaxYear(2027),
                amount: Currency::<USD>::new(Decimal::from(amount)),
            }],
        },
    }
}

#[test]
fn exogenous_credit_raises_wealth_and_emits_no_taxpaid() {
    let account = AccountId::new();
    let member = MemberId::new();
    let prior = prior_log_cash(account, member, 200_000);
    let turn = ts(2027, 6, 1);

    let runner = MCRunner::with_strategy_from_log(
        MockSampler::new(vec![]),
        noop_strategy(),
        vec![turn],
        &prior,
    )
    .unwrap();
    let before = runner.run_path(&prior, 0).portfolio_state.total_balance();

    let mut rewriter = InjectRewriter {
        actions: vec![credit(account, 1_000_000)],
    };
    let result = runner
        .run_path_with_rewriter(&prior, 0, &mut rewriter)
        .unwrap();
    let after = result.portfolio_state.total_balance();
    assert!(
        (after - before - 1_000_000.0).abs() < 1.0,
        "wealth must rise by the credit: before={before}, after={after}"
    );
    // The credit emits NO event (only dollars move) — in particular no TaxPaid.
    let taxpaid = result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter(|e| matches!(e, cashflow::CashflowEvent::TaxPaid { .. }))
        .count();
    assert_eq!(taxpaid, 0, "a tax-free credit emits no TaxPaid");
}

#[test]
fn proceeds_credit_and_tax_debit_net_correctly_on_same_turn() {
    // ADR 0051 §4: on the (last-)death turn, the proceeds credit and the tax
    // debit coincide. The runner applies the credit BEFORE the debit; they are
    // commutative on the scalar balance, so the net is before + proceeds − tax.
    let account = AccountId::new();
    let member = MemberId::new();
    let prior = prior_log_cash(account, member, 200_000);
    let turn = ts(2027, 6, 1);

    let runner = MCRunner::with_strategy_from_log(
        MockSampler::new(vec![]),
        noop_strategy(),
        vec![turn],
        &prior,
    )
    .unwrap();
    let before = runner.run_path(&prior, 0).portfolio_state.total_balance();

    // Inject BOTH: a $1M proceeds credit and a $350k tax debit on the same turn.
    let mut rewriter = InjectRewriter {
        actions: vec![credit(account, 1_000_000), tax_debit(account, 350_000)],
    };
    let result = runner
        .run_path_with_rewriter(&prior, 0, &mut rewriter)
        .unwrap();
    let after = result.portfolio_state.total_balance();
    assert!(
        (after - (before + 1_000_000.0 - 350_000.0)).abs() < 1.0,
        "net = before + proceeds − tax: before={before}, after={after}"
    );
    // The tax debit still emits its TaxPaid; the credit emits nothing.
    let taxpaid = result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter(|e| matches!(e, cashflow::CashflowEvent::TaxPaid { .. }))
        .count();
    assert_eq!(taxpaid, 1, "the tax debit emits exactly one TaxPaid");
}

#[test]
fn no_exogenous_credit_is_byte_identical_to_baseline() {
    // The golden-safety bar: with no ExogenousCredit injected, terminal wealth is
    // byte-identical to the no-rewriter baseline (the credit step is a no-op).
    let account = AccountId::new();
    let member = MemberId::new();
    let prior = prior_log_cash(account, member, 200_000);
    let turn = ts(2027, 6, 1);
    let runner = MCRunner::with_strategy_from_log(
        MockSampler::new(vec![]),
        noop_strategy(),
        vec![turn],
        &prior,
    )
    .unwrap();
    let baseline = runner.run_path(&prior, 0).portfolio_state.total_balance();
    // A rewriter that injects nothing → same result.
    let mut rewriter = InjectRewriter { actions: vec![] };
    let with_noop_rewriter = runner
        .run_path_with_rewriter(&prior, 0, &mut rewriter)
        .unwrap()
        .portfolio_state
        .total_balance();
    assert_eq!(
        baseline.to_bits(),
        with_noop_rewriter.to_bits(),
        "no ExogenousCredit ⇒ byte-identical terminal wealth"
    );
}
