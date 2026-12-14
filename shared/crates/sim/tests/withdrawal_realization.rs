//! Runner-level realization tests (merrillfront-meh).
//!
//! Drive an `MCRunner` over a prior log that opens a Taxable account with a
//! lot, force a withdrawal via `MockStrategy`, and assert the runner emits
//! `TradeEvent::Sell` + `CashflowEvent::IncomeObserved { LTCG }` and drains
//! the live lot quantity.

use cashflow::{CashflowEvent, TaxFacet};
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
use sim::action::{Action, WithdrawalDecision};
use sim::{MCRunner, MockSampler, MockStrategy};
use std::collections::BTreeSet;

fn ts(y: i32, m: u32, d: u32) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(y, m, d).unwrap())
}

fn ingest_actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Prior log: open a Taxable account (SoleOwner = `member`), contribute
/// `balance` cash, then Buy `shares` @ $0 basis acquired at `acquired`.
/// Net: account balance == `balance` (zero-cost buy), one lot, basis 0.
fn prior_log_taxable(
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

/// MockStrategy emitting a single-account withdrawal of `amount` from
/// `account` (explicit per-account attribution).
fn withdrawal_strategy(account: AccountId, amount: i64) -> MockStrategy {
    let mut attribution = std::collections::BTreeMap::new();
    attribution.insert(account, Currency::new(Decimal::from(amount)));
    let wd = WithdrawalDecision::new(
        Currency::new(Decimal::from(amount)),
        Currency::zero(),
        Currency::zero(),
        attribution,
    );
    MockStrategy::new(StrategyId("wd".into()), Action::Withdrawal(wd))
}

fn decode_sells(log: &EventLog) -> Vec<TradeEvent> {
    log.iter()
        .filter(|e| e.variant == "TradeEvent::Sell")
        .map(|e| portfolio::codec::trade::decode(e).unwrap())
        .collect()
}

fn decode_incomes(log: &EventLog) -> Vec<CashflowEvent> {
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .map(|e| cashflow::codec::decode(e).unwrap())
        .collect()
}

#[test]
fn taxable_withdrawal_emits_sell_and_ltcg_income() {
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    // balance $30,000, 100 sh, basis $0, acquired 2020 (long-term).
    let prior = prior_log_taxable(account, member, lot_id, 30_000, 100, (2020, 1, 1));

    // Withdraw $9,000 in 2027 → f = 0.30 → 30 sh sold @ $300; LTCG = $9,000.
    let strategy = withdrawal_strategy(account, 9_000);
    let turns = vec![ts(2027, 6, 1)];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();
    let result = runner.run_path(&prior, 0);

    let sells = decode_sells(&result.log);
    assert_eq!(sells.len(), 1, "expected one Sell; got {sells:?}");
    if let TradeEvent::Sell {
        account: a,
        lot_id: l,
        quantity,
        unit_proceeds,
    } = &sells[0]
    {
        assert_eq!(*a, account);
        assert_eq!(*l, lot_id);
        assert_eq!(quantity.amount(), Decimal::from(30));
        assert_eq!(unit_proceeds.amount(), Decimal::from(300));
    } else {
        panic!("not a Sell");
    }

    let incomes = decode_incomes(&result.log);
    assert_eq!(
        incomes.len(),
        2,
        "expected US and CAD IncomeObserved; got {incomes:?}"
    );
    if let CashflowEvent::IncomeObserved {
        member: m,
        amount,
        facets,
        ..
    } = &incomes[0]
    {
        assert_eq!(*m, member, "gain attributed to the account owner");
        assert_eq!(facets.tax, TaxFacet::RealizedLTCGUS);
        assert_eq!(amount.amount(), Decimal::from(9_000));
    } else {
        panic!("not IncomeObserved");
    }
}

#[test]
fn taxable_withdrawal_drains_live_lot_quantity() {
    // Live-state consistency: after a $9,000 realization on a $30,000 / 100sh
    // account (f = 0.30), the remaining lot quantity is Q·(1−f) = 70 shares.
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    let prior = prior_log_taxable(account, member, lot_id, 30_000, 100, (2020, 1, 1));

    let strategy = withdrawal_strategy(account, 9_000);
    let turns = vec![ts(2027, 6, 1)];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();
    let result = runner.run_path(&prior, 0);

    let acct = result
        .portfolio_state
        .account(&account)
        .expect("account present");
    let remaining: f64 = acct.lots_iter().map(|l| l.quantity).sum();
    assert!(
        (remaining - 70.0).abs() < 1e-6,
        "expected 70 shares remaining after f=0.30 drain; got {remaining}"
    );
}

#[test]
fn rrsp_withdrawal_emits_distribution_not_sell() {
    // An RRSP account: full-amount IncomeObserved with RrspDistribution facet;
    // no TradeEvent::Sell (no lot realization).
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();

    // Build a prior log with an Rrsp account (mirrors prior_log_taxable but
    // with account_type Rrsp).
    let mut prior = EventLog::in_memory();
    let opened = ts(2020, 1, 1);
    prior
        .append(build_account_event(
            &AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: AccountType::Rrsp,
                brokerage: None,
                opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            opened,
            ingest_actor(),
        ))
        .unwrap();
    prior
        .append(build_account_event(
            &AccountEvent::Contributed {
                id: account,
                amount: Currency::new(Decimal::from(30_000)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest_actor(),
        ))
        .unwrap();
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account,
                symbol: Symbol::new("STOCKS"),
                lot_id,
                quantity: Quantity::new(Decimal::from(100)),
                unit_cost: Currency::new(Decimal::ZERO),
                ca_cost: Currency::zero(),
            },
            EventId::new(),
            opened,
            ingest_actor(),
        ))
        .unwrap();

    let strategy = withdrawal_strategy(account, 9_000);
    let turns = vec![ts(2027, 6, 1)];
    let runner =
        MCRunner::with_strategy_from_log(MockSampler::new(vec![]), strategy, turns, &prior)
            .unwrap();
    let result = runner.run_path(&prior, 0);

    assert!(
        decode_sells(&result.log).is_empty(),
        "RRSP should emit no Sell"
    );
    let incomes = decode_incomes(&result.log);
    assert_eq!(incomes.len(), 1);
    if let CashflowEvent::IncomeObserved { amount, facets, .. } = &incomes[0] {
        assert_eq!(facets.tax, TaxFacet::RrspDistribution);
        assert_eq!(amount.amount(), Decimal::from(9_000));
    } else {
        panic!("not IncomeObserved");
    }
}

/// Withdraw `amount` from a fresh account of `account_type` (one zero-cost
/// lot) and return the `IncomeObserved` events emitted. A `TradeEvent::Sell`
/// is expected exactly when some country taxes the account's gains as they
/// arise (`tax::treatment`): not for an account both countries shelter.
fn withdraw_from_account(account_type: AccountType, amount: i64) -> Vec<CashflowEvent> {
    let account = AccountId::new();
    let member = MemberId::new();
    let lot_id = LotId::new();
    let mut prior = EventLog::in_memory();
    let opened = ts(2020, 1, 1);
    prior
        .append(build_account_event(
            &AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type,
                brokerage: None,
                opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            opened,
            ingest_actor(),
        ))
        .unwrap();
    prior
        .append(build_account_event(
            &AccountEvent::Contributed {
                id: account,
                amount: Currency::new(Decimal::from(30_000)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest_actor(),
        ))
        .unwrap();
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account,
                symbol: Symbol::new("STOCKS"),
                lot_id,
                quantity: Quantity::new(Decimal::from(100)),
                unit_cost: Currency::new(Decimal::ZERO),
                ca_cost: Currency::zero(),
            },
            EventId::new(),
            opened,
            ingest_actor(),
        ))
        .unwrap();

    let strategy = withdrawal_strategy(account, amount);
    let runner = MCRunner::with_strategy_from_log(
        MockSampler::new(vec![]),
        strategy,
        vec![ts(2027, 6, 1)],
        &prior,
    )
    .unwrap();
    let result = runner.run_path(&prior, 0);
    let sheltered = tax::treatment::BOTH
        .iter()
        .all(|treatment| treatment.shelters(account_type));
    assert_eq!(
        decode_sells(&result.log).is_empty(),
        sheltered,
        "{account_type:?}: a Sell exactly where a country taxes the gain"
    );
    decode_incomes(&result.log)
}

/// 9zk.57: a Traditional IRA distribution is a full-amount ordinary
/// `IncomeObserved` with the `TraditionalIraDistribution` facet.
#[test]
fn traditional_ira_withdrawal_emits_ordinary_distribution() {
    let incomes = withdraw_from_account(AccountType::TraditionalIra, 9_000);
    assert_eq!(incomes.len(), 1);
    if let CashflowEvent::IncomeObserved { amount, facets, .. } = &incomes[0] {
        assert_eq!(facets.tax, TaxFacet::TraditionalIraDistribution);
        assert_eq!(amount.amount(), Decimal::from(9_000));
    } else {
        panic!("not IncomeObserved");
    }
}

/// 9zk.57: a 401(k) distribution is a full-amount ordinary `IncomeObserved`
/// with the `Plan401kDistribution` facet.
#[test]
fn plan401k_withdrawal_emits_ordinary_distribution() {
    let incomes = withdraw_from_account(AccountType::Plan401k, 9_000);
    assert_eq!(incomes.len(), 1);
    if let CashflowEvent::IncomeObserved { amount, facets, .. } = &incomes[0] {
        assert_eq!(facets.tax, TaxFacet::Plan401kDistribution);
        assert_eq!(amount.amount(), Decimal::from(9_000));
    } else {
        panic!("not IncomeObserved");
    }
}

/// 9zk.57: a qualified HSA distribution is a non-event for the tax engine
/// (tax-free, like Roth/TFSA), so the withdrawal itself emits no income.
/// The dollar debit still happens in `fold_accounts`. The non-qualified +
/// 20% penalty path is deferred. The shares sold to pay it realize their
/// gain, which Canada, not sheltering an HSA, taxes as it arises
/// (`shared/spec/Merrillfront/Law/Taxed.lean`): $9,000 of shares bought at no
/// cost, C$9,000 / 0.73 at the reference rate. The US, which shelters it,
/// is told nothing.
#[test]
fn hsa_withdrawal_emits_no_income() {
    let incomes = withdraw_from_account(AccountType::Hsa, 9_000);
    assert_eq!(incomes.len(), 1, "{incomes:?}");
    if let CashflowEvent::IncomeObserved { amount, facets, .. } = &incomes[0] {
        assert_eq!(facets.tax, TaxFacet::RealizedGainCA);
        assert!(
            (amount.to_f64_lossy() - 9_000. / 0.73).abs() < 0.01,
            "{amount:?}"
        );
    } else {
        panic!("not IncomeObserved");
    }
}

/// merrillfront-7iky Task 1: a whole-life-insurance cash-value withdrawal is
/// tax-free in this spike (like Roth/TFSA/HSA), so it emits no `IncomeObserved`
/// and no `TradeEvent::Sell`. The dollar debit still happens in
/// `fold_accounts`.
#[test]
fn insurance_cash_value_withdrawal_emits_no_income() {
    let incomes = withdraw_from_account(AccountType::InsuranceCashValue, 9_000);
    assert!(
        incomes.is_empty(),
        "cash-value draw must emit no income; got {incomes:?}"
    );
}
