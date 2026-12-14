//! Acceptance gate for `HoldingsProjection`.
//!
//! Mirrors `worked_example_account.rs`: builds a sequence of `AccountEvent`
//! and `TradeEvent`s, appends to a tempdir-backed `EventLog`, projects,
//! asserts. Then reopens + reprojects and asserts identical state
//! (durability check).

use domain::account_type::AccountType;
use domain::currency::CurrencyFacet;
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SystemActor};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use std::collections::BTreeSet;
use tempfile::TempDir;

use test_support::{usd, ymd};
fn ts(date: Date) -> Timestamp {
    Timestamp::from_date(date)
}

fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

fn cad(amount: &str) -> domain::currency::Currency<domain::currency::CAD> {
    domain::currency::Currency::new(amount.parse().expect("an amount"))
}

fn shares(n: i64) -> Quantity<domain::quantity::Share> {
    Quantity::new(Decimal::new(n, 0))
}

#[test]
fn worked_example_holdings_lifecycle() {
    let dir = TempDir::new().expect("tempdir");
    let log_path = dir.path().join("events.jsonl");

    let acct1 = AccountId::new();
    let acct2 = AccountId::new();
    let owner = MemberId::new();
    let lot_a = LotId::new();
    let lot_b = LotId::new();

    {
        let mut log = EventLog::open(&log_path).expect("open empty log");

        // 1. Open acct1 (Taxable).
        log.append(build_account_event(
            &AccountEvent::Opened {
                id: acct1,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: ymd(2026, 1, 1),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            ts(ymd(2026, 1, 1)),
            actor(),
        ))
        .expect("append acct1.Opened");

        // 2. Contribute $10,000 → balance $10,000.
        log.append(build_account_event(
            &AccountEvent::Contributed {
                id: acct1,
                amount: usd(10_000),
                source: None,
            },
            EventId::new(),
            ts(ymd(2026, 1, 2)),
            actor(),
        ))
        .expect("append acct1.Contributed $10k");

        // 3. Buy 50 VTI @ $200 = $10,000 → balance $0, lot_a (50 @ $200).
        log.append(build_trade_event(
            &TradeEvent::Buy {
                account: acct1,
                symbol: Symbol::new("VTI"),
                lot_id: lot_a,
                quantity: shares(50),
                unit_cost: usd(200),
                // $10,000 at the reference rate, rounded to a cent.
                ca_cost: cad("13698.63"),
            },
            EventId::new(),
            ts(ymd(2026, 1, 3)),
            actor(),
        ))
        .expect("append Buy lot_a");

        // 4. Contribute $5,250 → balance $5,250.
        log.append(build_account_event(
            &AccountEvent::Contributed {
                id: acct1,
                amount: usd(5_250),
                source: None,
            },
            EventId::new(),
            ts(ymd(2026, 2, 1)),
            actor(),
        ))
        .expect("append acct1.Contributed $5,250");

        // 5. Buy 25 VTI @ $210 = $5,250 → balance $0, lot_b (25 @ $210).
        log.append(build_trade_event(
            &TradeEvent::Buy {
                account: acct1,
                symbol: Symbol::new("VTI"),
                lot_id: lot_b,
                quantity: shares(25),
                unit_cost: usd(210),
                // $5,250 at the reference rate, rounded to a cent.
                ca_cost: cad("7191.78"),
            },
            EventId::new(),
            ts(ymd(2026, 2, 2)),
            actor(),
        ))
        .expect("append Buy lot_b");

        // 6. Sell 30 from lot_a @ $230 = $6,900 → balance $6,900,
        //    lot_a (20 @ $200), lot_b (25 @ $210).
        log.append(build_trade_event(
            &TradeEvent::Sell {
                account: acct1,
                lot_id: lot_a,
                quantity: shares(30),
                unit_proceeds: usd(230),
            },
            EventId::new(),
            ts(ymd(2026, 3, 1)),
            actor(),
        ))
        .expect("append Sell lot_a");

        // 7. Open acct2 (RothIra).
        log.append(build_account_event(
            &AccountEvent::Opened {
                id: acct2,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::RothIra,
                brokerage: None,
                opened_at: ymd(2026, 4, 1),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            ts(ymd(2026, 4, 1)),
            actor(),
        ))
        .expect("append acct2.Opened");

        // 8. Transfer $1,000 from acct1 to acct2.
        log.append(build_account_event(
            &AccountEvent::Transferred {
                from: acct1,
                to: acct2,
                amount: usd(1_000),
            },
            EventId::new(),
            ts(ymd(2026, 4, 2)),
            actor(),
        ))
        .expect("append Transferred");
    } // log dropped, flushed to disk

    // Reopen + project.
    let log = EventLog::open(&log_path).expect("reopen log");
    let state = portfolio::project_holdings(&log).expect("project");

    assert_eq!(state.per_account.len(), 2, "two accounts in holdings");

    // acct1 final balance: 10_000 - 10_000 + 5_250 - 5_250 + 6_900 - 1_000 = 5_900.
    let acct1_holdings = state.per_account.get(&acct1).expect("acct1 in holdings");
    assert_eq!(acct1_holdings.cash, usd(5_900), "acct1 balance");
    assert_eq!(acct1_holdings.lots.len(), 2, "acct1 has two lots");
    assert_eq!(acct1_holdings.lots[0].id, lot_a);
    assert_eq!(acct1_holdings.lots[0].symbol, Symbol::new("VTI"));
    assert_eq!(acct1_holdings.lots[0].quantity, shares(20));
    // Selling 30 of 50 leaves 20 at the basis they were bought for. In
    // Canada both lots are one pool of 75 shares at C$20,890.41 (ITA
    // s. 47(1)): the sale takes 30 of them at the average, rounded down to a
    // cent, C$8,356.16, and the pool keeps C$12,534.25 for 45. Each lot's
    // Canadian cost is its shares' part of that, the rounding carried from
    // the first lot to the second: C$5,570.77 for 20 and C$6,963.48 for 25.
    assert_eq!(acct1_holdings.lots[0].us_basis, usd(4_000));
    assert_eq!(acct1_holdings.lots[0].ca_cost, cad("5570.77"));
    assert_eq!(acct1_holdings.lots[0].acquired_at, ymd(2026, 1, 3));
    assert_eq!(acct1_holdings.lots[1].id, lot_b);
    assert_eq!(acct1_holdings.lots[1].symbol, Symbol::new("VTI"));
    assert_eq!(acct1_holdings.lots[1].quantity, shares(25));
    assert_eq!(acct1_holdings.lots[1].us_basis, usd(5_250));
    assert_eq!(acct1_holdings.lots[1].ca_cost, cad("6963.48"));
    assert_eq!(acct1_holdings.lots[1].acquired_at, ymd(2026, 2, 2));

    let acct2_holdings = state.per_account.get(&acct2).expect("acct2 in holdings");
    assert_eq!(acct2_holdings.cash, usd(1_000), "acct2 balance");
    assert!(acct2_holdings.lots.is_empty(), "acct2 has no lots");

    // Durability: reproject from disk yields identical state.
    let reopened = EventLog::open(&log_path).expect("reopen from disk");
    let state2 = portfolio::project_holdings(&reopened).expect("reproject");
    assert_eq!(state, state2, "holdings state must survive disk round-trip");
}

#[test]
fn buy_before_open_is_error() {
    let dir = TempDir::new().expect("tempdir");
    let log_path = dir.path().join("events.jsonl");

    let acct = AccountId::new();

    {
        let mut log = EventLog::open(&log_path).expect("open empty log");
        log.append(build_trade_event(
            &TradeEvent::Buy {
                account: acct,
                symbol: Symbol::new("VTI"),
                lot_id: LotId::new(),
                quantity: shares(10),
                unit_cost: usd(100),
                ca_cost: cad("1369.86"),
            },
            EventId::new(),
            ts(ymd(2026, 1, 1)),
            actor(),
        ))
        .expect("append");
    }

    let log = EventLog::open(&log_path).expect("reopen log");
    let res = portfolio::project_holdings(&log);
    assert!(res.is_err(), "expected MissingPrerequisite, got {res:?}");
}

#[test]
fn sell_unknown_lot_is_error() {
    let dir = TempDir::new().expect("tempdir");
    let log_path = dir.path().join("events.jsonl");

    let acct = AccountId::new();
    let owner = MemberId::new();
    let unknown_lot = LotId::new();

    {
        let mut log = EventLog::open(&log_path).expect("open empty log");

        log.append(build_account_event(
            &AccountEvent::Opened {
                id: acct,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: ymd(2026, 1, 1),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            ts(ymd(2026, 1, 1)),
            actor(),
        ))
        .expect("append Opened");

        log.append(build_trade_event(
            &TradeEvent::Sell {
                account: acct,
                lot_id: unknown_lot,
                quantity: shares(5),
                unit_proceeds: usd(220),
            },
            EventId::new(),
            ts(ymd(2026, 1, 2)),
            actor(),
        ))
        .expect("append Sell");
    }

    let log = EventLog::open(&log_path).expect("reopen log");
    let res = portfolio::project_holdings(&log);
    assert!(res.is_err(), "expected MissingPrerequisite, got {res:?}");
}
