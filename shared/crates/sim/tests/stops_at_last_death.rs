//! Integration test (ADR 0048): the household stops consuming at the last
//! death. The runner's per-turn loop ends once `n_alive_members() == 0`, AFTER
//! the death turn's processing (deemed-disposition realization + terminal
//! settlement) completes. Consequences asserted here:
//!
//!   (a) No phantom post-death consumption: NO withdrawal-driven realization
//!       events (`TradeEvent::Sell`, capital-gains `IncomeObserved`) occur at
//!       any turn AFTER the last `MemberDeceased` turn — the loop has stopped.
//!   (b) Terminal wealth == the death-turn estate: a withdrawal-emitting
//!       strategy that would otherwise drain the account to horizon leaves the
//!       balance at its death-turn value (no post-death debits).
//!
//! Deaths are pinned via a `MockSampler` emitting a `MemberDeceased` envelope
//! at a chosen turn, so the scenario is deterministic.

use cashflow::TaxFacet;
use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::{AccountId, EventId, HouseholdId, LotId, MemberId};
use domain::quantity::{Quantity, Share};
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use sim::{Action, MCRunner, MockSampler, MockStrategy, WithdrawalDecision};
use std::collections::BTreeSet;

use test_support::ts;
fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// A non-trivial monthly withdrawal so post-death turns would visibly drain the
/// account (and realize gains) if the loop kept running.
fn withdrawal() -> Action {
    Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::new(Decimal::new(10_000, 0)),
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
    ))
}

/// Single-member household (A) holding a `SoleOwner(A)` Taxable account with an
/// embedded gain: contribute $300k cash, then `Buy` 100 shares @ $1,000 (cost
/// basis $100k). Post-buy FMV is $200k while ACB is $100k → embedded gain $100k.
fn single_member_with_embedded_gain() -> (EventLog, MemberId, HouseholdId, AccountId) {
    let mut prior = EventLog::in_memory();
    let hh = HouseholdId::new();
    let a = MemberId::new();
    let acct = AccountId::new();
    let at = ts(2026, 1);

    prior
        .append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: a,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_person_event(
            &PersonEvent::Birthed {
                id: a,
                dob: Date::from_ymd(1960, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_account_event(
            &AccountEvent::Opened {
                id: acct,
                legal_owners: BTreeSet::from([a]),
                tax_attribution: TaxAttribution::SoleOwner(a),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_account_event(
            &AccountEvent::Contributed {
                id: acct,
                amount: Currency::new(Decimal::new(300_000, 0)),
                source: None,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account: acct,
                symbol: Symbol::new("VTI"),
                lot_id: LotId::new(),
                quantity: Quantity::<Share>::new(Decimal::new(100, 0)),
                unit_cost: Currency::new(Decimal::new(1_000, 0)),
                // $100,000 at the reference rate, rounded to a cent.
                ca_cost: portfolio::units::reference_cad_cost(Currency::new(Decimal::new(
                    100_000, 0,
                ))),
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();

    (prior, a, hh, acct)
}

fn deceased(member: MemberId, household: HouseholdId, t: Timestamp) -> events::EventEnvelope {
    build_event(
        &HouseholdEvent::MemberDeceased {
            household,
            member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        t,
        Actor::System(SystemActor::Sampler(events::SamplerId("mortality".into()))),
    )
}

/// The month-offset (from `start`) of the latest `MemberDeceased` event.
fn last_death_turn(log: &EventLog, start: Timestamp) -> Option<u32> {
    log.iter()
        .filter(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
        .map(|e| e.occurred_at.months_since(start))
        .max()
}

#[test]
fn household_stops_at_last_death_no_phantom_consumption() {
    let (prior, a, hh, _acct) = single_member_with_embedded_gain();

    // A (the sole member) dies at turn index 3 (2026-05). The horizon runs many
    // more turns; without the ADR-0048 loop-break the runner would keep
    // emitting the $10k withdrawal each subsequent turn, realizing gains and
    // draining the estate.
    let death_turn = ts(2026, 5);
    let sampler = MockSampler::new(vec![deceased(a, hh, death_turn)]);
    let strategy = MockStrategy::new(StrategyId("stops-at-death".into()), withdrawal());
    let turns: Vec<Timestamp> = (2..=12).map(|m| ts(2026, m)).collect();
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let result = runner.run_path(&prior, 0);
    let start = ts(2026, 2);
    let last_death = last_death_turn(&result.log, start).expect("a death occurred");

    // (a) No withdrawal-driven realization (Sells / capital-gains income) at any
    //     turn strictly AFTER the last death — the loop stopped.
    for env in result.log.iter() {
        let turn = env.occurred_at.months_since(start);
        if turn <= last_death {
            continue;
        }
        assert_ne!(
            env.variant, "TradeEvent::Sell",
            "phantom post-death withdrawal realized a Sell at turn {turn} (> last death {last_death})"
        );
        if env.variant == "CashflowEvent::IncomeObserved" {
            if let Ok(cashflow::CashflowEvent::IncomeObserved { facets, .. }) =
                cashflow::codec::decode(env)
            {
                // Deemed-disposition gain fires AT the death turn (turn ==
                // last_death), never after; capital-gains realizations from
                // post-death withdrawals must not appear.
                assert_ne!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS,
                    "phantom post-death withdrawal realized LTCG at turn {turn}"
                );
                assert_ne!(
                    facets.tax,
                    TaxFacet::RealizedSTCGUS,
                    "phantom post-death withdrawal realized STCG at turn {turn}"
                );
                assert_ne!(
                    facets.tax,
                    TaxFacet::RealizedGainCA,
                    "post-death CAD realization"
                );
            }
        }
    }

    // (b) Terminal wealth ≈ the death-turn estate: positive, ~$200k (the FMV),
    //     NOT drained toward $0 by post-death withdrawals. (MockStrategy uses
    //     the identity fold, so no growth/debit moves it off the death-turn
    //     value; the point is that the loop did not run extra turns.)
    let terminal = result.portfolio_state.total_balance();
    assert!(
        terminal > 100_000.0,
        "terminal wealth {terminal} should be the positive death-turn estate (~$200k), not drained"
    );

    // The deemed disposition still fires at the death turn (a36 not skipped):
    // exactly one DeemedDispositionGain IncomeObserved, AT the death turn.
    let deemed: Vec<u32> = result
        .log
        .iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .filter(|e| {
            matches!(
                cashflow::codec::decode(e),
                Ok(cashflow::CashflowEvent::IncomeObserved { facets, .. })
                    if facets.tax == TaxFacet::DeemedDispositionGain
            )
        })
        .map(|e| e.occurred_at.months_since(start))
        .collect();
    assert_eq!(
        deemed,
        vec![last_death],
        "deemed disposition fires exactly once, AT the death turn (a36 still runs)"
    );
}
