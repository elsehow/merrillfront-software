//! Acceptance gate for `AccountProjection`.
//!
//! Mirrors `crates/plan/tests/worked_example.rs`: build a sequence of
//! `AccountEvent`s, append to a tempdir-backed `EventLog`, project, assert.
//! Then reopen + reproject and assert identical state (durability check).

use domain::account_type::AccountType;
use domain::currency::CurrencyFacet;
use domain::id::{AccountId, EventId, MemberId};
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SystemActor, project};
use portfolio::{AccountEvent, AccountProjection, build_account_event};
use std::collections::BTreeSet;
use tempfile::TempDir;

use test_support::ymd;
fn ts(date: Date) -> Timestamp {
    Timestamp::from_date(date)
}

fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

#[test]
fn worked_example_account_lifecycle() {
    let dir = TempDir::new().expect("tempdir");
    let log_path = dir.path().join("events.jsonl");

    let acct_a = AccountId::new();
    let acct_b = AccountId::new();
    let owner = MemberId::new();

    {
        let mut log = EventLog::open(&log_path).expect("open empty log");

        log.append(build_account_event(
            &AccountEvent::Opened {
                id: acct_a,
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
        .expect("append A.Opened");

        log.append(build_account_event(
            &AccountEvent::Opened {
                id: acct_b,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::RothIra,
                brokerage: None,
                opened_at: ymd(2026, 2, 1),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            ts(ymd(2026, 2, 1)),
            actor(),
        ))
        .expect("append B.Opened");

        log.append(build_account_event(
            &AccountEvent::Closed {
                id: acct_a,
                closed_at: ymd(2027, 6, 15),
            },
            EventId::new(),
            ts(ymd(2027, 6, 15)),
            actor(),
        ))
        .expect("append A.Closed");
    } // log dropped, flushed to disk

    // Reopen + project
    let log = EventLog::open(&log_path).expect("reopen log");
    let state = project(&log, &AccountProjection, None).expect("project");

    assert_eq!(state.len(), 2);
    assert_eq!(state[&acct_a].account_type, AccountType::Taxable);
    assert_eq!(state[&acct_a].closed_at, Some(ymd(2027, 6, 15)));
    assert_eq!(state[&acct_b].account_type, AccountType::RothIra);
    assert!(state[&acct_b].closed_at.is_none());

    // Durability: reproject from disk yields identical state.
    let reopened = EventLog::open(&log_path).expect("reopen from disk");
    let state2 = project(&reopened, &AccountProjection, None).expect("reproject");
    assert_eq!(state, state2, "account state must survive disk round-trip");
}

#[test]
fn closed_before_opened_is_error() {
    let dir = TempDir::new().expect("tempdir");
    let log_path = dir.path().join("events.jsonl");

    let acct = AccountId::new();

    {
        let mut log = EventLog::open(&log_path).expect("open empty log");
        log.append(build_account_event(
            &AccountEvent::Closed {
                id: acct,
                closed_at: ymd(2026, 6, 1),
            },
            EventId::new(),
            ts(ymd(2026, 6, 1)),
            actor(),
        ))
        .expect("append");
    }

    let log = EventLog::open(&log_path).expect("reopen log");
    let res = project(&log, &AccountProjection, None);
    assert!(res.is_err(), "expected MissingPrerequisite, got {res:?}");
}
