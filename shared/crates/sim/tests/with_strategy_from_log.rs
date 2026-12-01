//! Integration test: `MCRunner::with_strategy_from_log` projects the
//! initial `PortfolioState` from a prior `EventLog` via
//! `portfolio::HoldingsProjection`.
//!
//! Validates the v2.0.0-target sim-start path (merrillfront-3tw task 13):
//! a small in-memory log with one `AccountEvent::Opened` + one
//! `AccountEvent::Contributed` produces a runner whose initial
//! `PortfolioState` contains exactly one account with the expected cash
//! balance and zero lots.

use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet};
use domain::id::{AccountId, EventId, MemberId};
use domain::tax_attribution::TaxAttribution;
use domain::time::Date;
use events::{Actor, EventLog, StrategyId, SystemActor};
use portfolio::{AccountEvent, build_account_event};
use rust_decimal::Decimal;
use sim::{Action, MCRunner, MockSampler, MockStrategy, WithdrawalDecision};
use std::collections::BTreeSet;

use test_support::ts;
fn no_op_withdrawal() -> Action {
    Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
    ))
}

#[test]
fn with_strategy_from_log_projects_initial_state_from_bootstrap_events() {
    // Build a minimal prior log with one Opened + one Contributed seeding
    // a $100k cash balance.
    let mut prior = EventLog::in_memory();
    let acct_id = AccountId::new();
    let member_id = MemberId::new();
    let occurred = ts(2026, 1);
    let opened = AccountEvent::Opened {
        id: acct_id,
        legal_owners: BTreeSet::from([member_id]),
        tax_attribution: TaxAttribution::SoleOwner(member_id),
        account_type: AccountType::Taxable,
        brokerage: None,
        opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
        currency: CurrencyFacet::Usd,
    };
    prior
        .append(build_account_event(
            &opened,
            EventId::new(),
            occurred,
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .expect("append Opened");

    let contributed = AccountEvent::Contributed {
        id: acct_id,
        amount: Currency::new(Decimal::new(100_000, 0)),
        source: None,
    };
    prior
        .append(build_account_event(
            &contributed,
            EventId::new(),
            occurred,
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .expect("append Contributed");

    // Trivial 1-turn runner; sampler emits nothing, strategy emits a
    // zero-amount withdrawal that doesn't move balances.
    let sampler = MockSampler::new(vec![]);
    let strategy = MockStrategy::new(StrategyId("from-log-test".into()), no_op_withdrawal());
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, vec![ts(2026, 2)], &prior)
        .expect("HoldingsProjection succeeds on bootstrap log");

    // Run one turn and inspect the resulting portfolio state. Opened +
    // Contributed yield exactly one account with balance = $100k cash and
    // no lots (lots represent securities, which only appear when real
    // trades occur later in the sim).
    let result = runner.run_path(&prior, 0);
    let accounts: Vec<_> = result.portfolio_state.accounts().collect();
    assert_eq!(accounts.len(), 1, "exactly one account from bootstrap log");
    assert_eq!(accounts[0].0, &acct_id, "AccountId round-trips");
    let acct = accounts[0].1;
    assert_eq!(
        acct.lots_iter().count(),
        0,
        "no lots: bootstrap seeds cash only"
    );
    assert_eq!(
        result.portfolio_state.total_balance(),
        100_000.0,
        "total_balance reflects the Contributed cash seed"
    );
}
