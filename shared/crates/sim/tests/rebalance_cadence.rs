//! Runner-level rebalance CADENCE + tolerance-band test (ADR 0043 §6;
//! Task 4.1).
//!
//! Phase 3 realizes net-flow rebalance turnover EVERY turn (monthly) on any
//! drift (band 0). §6 requires the realization to be gated by (a) a tolerance
//! band and (b) an annual cadence (at most once per 12 months), so simulated
//! turnover respects the declared rebalancing policy.
//!
//! Harness mirrors `rebalance_realization.rs`: a Taxable account holding a
//! single LOW-basis (zero-cost) equity lot (100% equity) and a MockStrategy
//! that emits a de-risking `Allocation` (sf 1.0 → 0.5) EVERY turn. With ~zero
//! returns the seeded sleeve persists, so a monthly-cadence band-0 runner would
//! realize a rebalance Sell every single turn. Under annual cadence + a 5% band
//! the realization must fire at most once per 12 turns:
//!   number of rebalance `TradeEvent::Sell`s <= ceil(N / 12).

use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use sim::action::{Action, AllocationDecision};
use sim::{MCRunner, MockSampler, MockStrategy};
use std::collections::{BTreeMap, BTreeSet};

use test_support::monthly_turns;
fn ts(y: i32, m: u32, d: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, d).unwrap())
}

fn ingest_actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Prior log: open a Taxable account (SoleOwner = `member`), contribute
/// `balance` cash, then Buy `shares` at $0 basis (low-basis equity lot).
fn prior_log_low_basis_equity(
    account: AccountId,
    member: MemberId,
    lot_id: LotId,
    balance: i64,
    shares: i64,
    acquired: (i32, u32, u32),
) -> EventLog {
    let mut log = EventLog::in_memory();
    let opened = ts(acquired.0, acquired.1, acquired.2);
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: account,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: Date::from_ymd(acquired.0, acquired.1, acquired.2).unwrap(),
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
            amount: Currency::new(Decimal::from(balance)),
            source: None,
        },
        EventId::new(),
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account,
            symbol: Symbol::new("STOCKS"),
            lot_id,
            quantity: Quantity::new(Decimal::from(shares)),
            unit_cost: Currency::new(Decimal::ZERO),
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        opened,
        ingest_actor(),
    ))
    .unwrap();
    log
}

/// MockStrategy emitting a de-risking Allocation EVERY turn.
fn allocation_strategy(target_sf: f32) -> MockStrategy {
    MockStrategy::new(
        StrategyId("derisk".into()),
        Action::Allocation(AllocationDecision {
            stock_fraction: target_sf,
            per_account: BTreeMap::new(),
        }),
    )
}

fn count_sells(log: &EventLog) -> usize {
    log.iter()
        .filter(|e| e.variant == "TradeEvent::Sell")
        .count()
}

#[test]
fn annual_cadence_caps_rebalance_sells_at_one_per_twelve_turns() {
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    let prior = prior_log_low_basis_equity(account, member, lot_id, 100_000, 100, (2020, 1, 1));

    let n_turns: usize = 25;
    let strategy = allocation_strategy(0.5);
    let turns = monthly_turns((2027, 1), n_turns);
    // Annual cadence (12) + 5% band. Default constructor is monthly/band-0
    // (Phase-3); `with_rebalance_policy` opts into the §6 calibration.
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap()
            .with_rebalance_policy(0.05, 12);
    let result = runner.run_path(&prior, 0);

    let sells = count_sells(&result.log);
    let cap = n_turns.div_ceil(12); // ceil(25/12) = 3
    assert!(
        sells <= cap,
        "annual cadence must cap rebalance Sells at ceil(N/12)={cap}; got {sells} over {n_turns} turns"
    );
    // And it must actually fire (the account drifts each turn), so this isn't
    // a vacuous pass from never rebalancing.
    assert!(
        sells >= 1,
        "expected at least one rebalance over {n_turns} turns; got {sells}"
    );
}

#[test]
fn within_band_no_realization() {
    // Seed an account already AT the target (sf 0.5) and emit an Allocation to
    // sf 0.5 with a 5% band: drift is zero, so no rebalance Sell fires even
    // under monthly cadence.
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    let prior = prior_log_low_basis_equity(account, member, lot_id, 100_000, 100, (2020, 1, 1));

    // Strategy targets sf 1.0 (== the seeded 100%-equity allocation), so drift
    // is zero within the band → no realization.
    let strategy = allocation_strategy(1.0);
    let turns = monthly_turns((2027, 1), 6);
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap()
            .with_rebalance_policy(0.05, 1);
    let result = runner.run_path(&prior, 0);

    assert_eq!(
        count_sells(&result.log),
        0,
        "within-band (zero drift) must not realize any rebalance Sell"
    );
}
