//! Integration test: spousal rollover at a non-last death (a36 Task 2).
//!
//! When `HouseholdEvent::MemberDeceased { member: A }` is folded at a turn
//! where A's spouse B is still alive (a NON-last death), the runner emits an
//! `AccountEvent::Retitled` for every account whose `tax_attribution` is
//! `SoleOwner(A)`, transferring ownership to B at ACB (ITA 70(6)). Balances
//! and lots are UNCHANGED — the rollover is balance-neutral. At the LAST death
//! (no surviving spouse) the runner emits NO retitle here; a later task handles
//! last-death realization.
//!
//! The deaths are pinned deterministically via a `MockSampler` that emits the
//! pre-built `MemberDeceased` envelopes at chosen turns (rather than the
//! RNG-driven `MortalitySampler`), so the assertions are reproducible.

use cashflow::{CashflowEvent, TaxFacet};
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
use portfolio::{
    AccountEvent, AccountProjection, TradeEvent, build_account_event, build_trade_event,
};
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

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Build a prior log for a married 2-adult household: A (founder) + B (spouse),
/// married, A holds a `SoleOwner(A)` Taxable account seeded with $100k cash.
/// Returns the log + the three ids.
fn married_household_with_a_taxable_account() -> (EventLog, MemberId, MemberId, AccountId) {
    let mut prior = EventLog::in_memory();
    let hh = HouseholdId::new();
    let a = MemberId::new();
    let b = MemberId::new();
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
        .append(build_event(
            &HouseholdEvent::MemberAdded {
                household: hh,
                member: b,
                role: domain::household::HouseholdRole::Partner,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_person_event(
            &PersonEvent::Birthed {
                id: b,
                dob: Date::from_ymd(1962, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_event(
            &HouseholdEvent::MarriageRecorded {
                household: hh,
                members: (a, b),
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
                amount: Currency::new(Decimal::new(100_000, 0)),
                source: None,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();

    (prior, a, b, acct)
}

/// Build a `MemberDeceased` envelope for `member` at turn `t`.
fn deceased(hh_member: MemberId, household: HouseholdId, t: Timestamp) -> events::EventEnvelope {
    build_event(
        &HouseholdEvent::MemberDeceased {
            household,
            member: hh_member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        t,
        Actor::System(SystemActor::Sampler(events::SamplerId("mortality".into()))),
    )
}

/// Recover the household id from the prior log (it's on `Founded`).
fn household_id_of(log: &EventLog) -> HouseholdId {
    for env in log.iter() {
        if env.variant == "HouseholdEvent::Founded" {
            if let HouseholdEvent::Founded { id, .. } = plan::codec::household::decode(env).unwrap()
            {
                return id;
            }
        }
    }
    panic!("no Founded event in log");
}

/// Read the final account attribution for `acct` from the completed path log
/// by reprojecting the `AccountProjection`.
fn final_attribution(log: &EventLog, acct: AccountId) -> TaxAttribution {
    let accounts = events::project(log, &AccountProjection, None).expect("AccountProjection");
    accounts
        .get(&acct)
        .expect("account exists in projection")
        .tax_attribution
        .clone()
}

#[test]
fn non_last_death_retitles_sole_owner_account_to_surviving_spouse() {
    let (prior, a, b, acct) = married_household_with_a_taxable_account();
    let hh = household_id_of(&prior);

    // A dies at turn 2 (B survives). B never dies in this fixture.
    let death_turn = ts(2026, 3);
    let sampler = MockSampler::new(vec![deceased(a, hh, death_turn)]);
    let strategy = MockStrategy::new(StrategyId("rollover-test".into()), no_op_withdrawal());
    let turns = vec![ts(2026, 2), ts(2026, 3), ts(2026, 4)];
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let result = runner.run_path(&prior, 0);

    // (1) After A's death, A's taxable account is now SoleOwner(B).
    assert_eq!(
        final_attribution(&result.log, acct),
        TaxAttribution::SoleOwner(b),
        "non-last death rolls A's SoleOwner account to surviving spouse B"
    );

    // Exactly one Retitled event was emitted.
    let n_retitled = result
        .log
        .iter()
        .filter(|e| e.variant == "AccountEvent::Retitled")
        .count();
    assert_eq!(n_retitled, 1, "exactly one Retitled at the non-last death");

    // (3) Household-total balance unchanged across the retitle (no realization).
    assert_eq!(
        result.portfolio_state.total_balance(),
        100_000.0,
        "rollover is balance-neutral"
    );
}

#[test]
fn last_death_emits_no_retitle() {
    let (prior, a, b, _acct) = married_household_with_a_taxable_account();
    let hh = household_id_of(&prior);

    // A dies at turn 2 (B survives → retitle), then B dies at turn 4 (LAST
    // death, no surviving spouse → no retitle for B).
    let sampler = MockSampler::new(vec![
        deceased(a, hh, ts(2026, 3)),
        deceased(b, hh, ts(2026, 5)),
    ]);
    let strategy = MockStrategy::new(StrategyId("rollover-test".into()), no_op_withdrawal());
    let turns = vec![
        ts(2026, 2),
        ts(2026, 3),
        ts(2026, 4),
        ts(2026, 5),
        ts(2026, 6),
    ];
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let result = runner.run_path(&prior, 0);

    // Only ONE Retitled total: A→B at the first (non-last) death. B's death is
    // the last death and emits no retitle here.
    let n_retitled = result
        .log
        .iter()
        .filter(|e| e.variant == "AccountEvent::Retitled")
        .count();
    assert_eq!(
        n_retitled, 1,
        "only the non-last death retitles; last death does nothing here"
    );
}

// --- a36 Task 5: deemed-disposition LTCG at the LAST death (ITA 70(5)) -------

/// Like [`married_household_with_a_taxable_account`] but A's `SoleOwner`
/// Taxable account carries an *embedded gain*: contribute $300k cash, then
/// `Buy` 100 shares @ $1,000 (cost basis $100k). After the buy `h.balance` is
/// $200k (the authoritative FMV) while the lot cost basis is $100k, so the
/// deemed-disposition gain (FMV − ACB) is $100k.
fn married_household_with_embedded_gain() -> (EventLog, MemberId, MemberId, AccountId) {
    let (mut prior, a, b, acct) = married_household_with_a_taxable_account();
    let at = ts(2026, 1);
    // Top up so contributed cash exceeds 2× the buy cost (gain = contributed
    // − 2·buy_cost = 300k − 200k = 100k).
    prior
        .append(build_account_event(
            &AccountEvent::Contributed {
                id: acct,
                amount: Currency::new(Decimal::new(200_000, 0)),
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
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    (prior, a, b, acct)
}

/// Sum the deemed-disposition `IncomeObserved` amounts attributed to `member`.
/// a36 Task 8: the last-death gain carries `TaxFacet::DeemedDispositionGain`
/// (CA capital gain, US stepped-up per IRC §1014) — NOT plain `LTCG`.
fn ltcg_sum_for(log: &EventLog, member: MemberId) -> f64 {
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|e| cashflow::codec::decode(e).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved {
                member: m,
                amount,
                facets,
                ..
            } if m == member && facets.tax == TaxFacet::DeemedDispositionGain => {
                Some(amount.amount().to_string().parse::<f64>().unwrap_or(0.0))
            }
            _ => None,
        })
        .sum()
}

/// Count deemed-disposition `IncomeObserved` events in the log.
fn n_ltcg_events(log: &EventLog) -> usize {
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|e| cashflow::codec::decode(e).ok())
        .filter(|ev| {
            matches!(ev, CashflowEvent::IncomeObserved { facets, .. } if facets.tax == TaxFacet::DeemedDispositionGain)
        })
        .count()
}

#[test]
fn last_death_realizes_deemed_disposition_ltcg() {
    let (prior, a, b, _acct) = married_household_with_embedded_gain();
    let hh = household_id_of(&prior);

    // A dies first (turn 2 → rollover A→B at ACB, no realization), then B dies
    // LAST (turn 4) holding the embedded-gain Taxable account → deemed
    // disposition realizes the $100k gain attributed to B.
    let sampler = MockSampler::new(vec![
        deceased(a, hh, ts(2026, 3)),
        deceased(b, hh, ts(2026, 5)),
    ]);
    let strategy = MockStrategy::new(StrategyId("deemed-test".into()), no_op_withdrawal());
    let turns = vec![
        ts(2026, 2),
        ts(2026, 3),
        ts(2026, 4),
        ts(2026, 5),
        ts(2026, 6),
    ];
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let result = runner.run_path(&prior, 0);

    // The account rolled A→B, so at B's last death the deemed-disposition LTCG
    // is attributed to B.
    let owner_gain = ltcg_sum_for(&result.log, b);
    assert!(
        (owner_gain - 100_000.0 / 0.73).abs() < 1.0,
        "last death realizes deemed-disposition LTCG = embedded gain $100k, got {owner_gain}"
    );
    assert!(
        n_ltcg_events(&result.log) >= 1,
        "at least one LTCG IncomeObserved at the last death"
    );
    // A predeceased and rolled over (no realization in A's name).
    assert_eq!(
        ltcg_sum_for(&result.log, a),
        0.0,
        "predeceasing spouse A realizes no deemed-disposition LTCG (rollover at ACB)"
    );
}

#[test]
fn non_last_death_realizes_no_ltcg() {
    let (prior, a, _b, _acct) = married_household_with_embedded_gain();
    let hh = household_id_of(&prior);

    // A dies at turn 2 (B survives) → NON-last death: a Retitled, NO LTCG.
    let death_turn = ts(2026, 3);
    let sampler = MockSampler::new(vec![deceased(a, hh, death_turn)]);
    let strategy = MockStrategy::new(StrategyId("deemed-test".into()), no_op_withdrawal());
    let turns = vec![ts(2026, 2), ts(2026, 3), ts(2026, 4)];
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let result = runner.run_path(&prior, 0);

    assert_eq!(
        n_ltcg_events(&result.log),
        0,
        "non-last death rolls over at ACB; realizes no deemed-disposition LTCG"
    );
    let n_retitled = result
        .log
        .iter()
        .filter(|e| e.variant == "AccountEvent::Retitled")
        .count();
    assert_eq!(n_retitled, 1, "non-last death emits exactly one Retitled");
}

#[test]
fn horizon_survival_realizes_nothing() {
    let (prior, _a, _b, _acct) = married_household_with_embedded_gain();

    // Nobody dies within the horizon (empty sampler) → no deemed LTCG at all.
    let sampler = MockSampler::new(vec![]);
    let strategy = MockStrategy::new(StrategyId("deemed-test".into()), no_op_withdrawal());
    let turns = vec![ts(2026, 2), ts(2026, 3), ts(2026, 4)];
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let result = runner.run_path(&prior, 0);

    assert_eq!(
        n_ltcg_events(&result.log),
        0,
        "no deaths within horizon → no deemed-disposition LTCG"
    );
}

// --- 9zk.67: survivor-phase realizations must follow the LIVE owner ----------

/// Sum regular (non-deemed) realized capital gains — `LTCG` + `STCG` —
/// attributed to `member`. A withdrawal on a recently-bought lot (the fixture
/// buys in 2026-01) realizes STCG, so both variants are counted.
fn regular_cap_gain_sum_for(log: &EventLog, member: MemberId) -> f64 {
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|e| cashflow::codec::decode(e).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved {
                member: m,
                amount,
                facets,
                ..
            } if m == member
                && matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                Some(amount.amount().to_string().parse::<f64>().unwrap_or(0.0))
            }
            _ => None,
        })
        .sum()
}

// --- 9zk.70: the death-month consumption must not double-count against the
//     deemed disposition ------------------------------------------------------

/// Sum regular (non-deemed) realized capital gains — `LTCG` + `STCG` — whose
/// `IncomeObserved` is *dated on* `t`. The deemed-disposition gain carries
/// `DeemedDispositionGain` (excluded here), so this isolates a same-turn
/// consumption/rebalance realization from the deemed disposition itself.
fn regular_cap_gain_dated_on(log: &EventLog, t: Timestamp) -> f64 {
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|e| cashflow::codec::decode(e).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved {
                amount, at, facets, ..
            } if at == t.date()
                && matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                Some(amount.amount().to_string().parse::<f64>().unwrap_or(0.0))
            }
            _ => None,
        })
        .sum()
}

/// At the LAST death the deemed disposition realizes the WHOLE taxable account
/// at FMV (ITA 70(5)). The death-month consumption withdrawal must NOT also
/// realize a slice of those same un-drained lots: the runner's settlement
/// rewriter settles the in-path debit BEFORE `realize_net_flow` runs, so a
/// same-turn slice is invisible to the debit but is folded by
/// `path_tax_totals`, taxing the consumed-slice gain twice in the report
/// (9zk.70). The fix suppresses `realize_net_flow` on the last-death turn.
#[test]
fn last_death_turn_realizes_no_consumption_slice() {
    let (prior, a, b, _acct) = married_household_with_embedded_gain();
    let hh = household_id_of(&prior);

    // A predeceases (2026-03 → rollover A→B at ACB), then B dies LAST at
    // 2026-05 holding the embedded-gain Taxable account. The strategy withdraws
    // $20k every turn from the (single) Taxable account.
    let death_turn = ts(2026, 5);
    let sampler = MockSampler::new(vec![
        deceased(a, hh, ts(2026, 3)),
        deceased(b, hh, death_turn),
    ]);
    let withdraw = Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::new(Decimal::new(20_000, 0)),
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
    ));
    let strategy = MockStrategy::new(StrategyId("death-consume".into()), withdraw);
    let turns = vec![
        ts(2026, 2),
        ts(2026, 3),
        ts(2026, 4),
        death_turn,
        ts(2026, 6),
    ];
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let result = runner.run_path(&prior, 0);

    // Sanity: a PRE-death withdrawal turn (2026-04, B alive) DOES realize a
    // regular slice — proving the harness is actually selling the taxable lot.
    assert!(
        regular_cap_gain_dated_on(&result.log, ts(2026, 4)) > 0.0,
        "pre-death withdrawal must realize a regular cap-gain slice (proves the harness sells)"
    );

    // The fix: on the LAST-death turn, the consumption withdrawal realizes NO
    // regular cap-gain slice (only the deemed disposition realizes that turn).
    let slice_on_death_turn = regular_cap_gain_dated_on(&result.log, death_turn);
    assert_eq!(
        slice_on_death_turn, 0.0,
        "last-death turn must realize NO consumption slice beyond the deemed disposition \
         (else path_tax_totals double-counts it — 9zk.70); got {slice_on_death_turn}"
    );

    // The deemed disposition itself still fires on the last-death turn.
    assert!(
        n_ltcg_events(&result.log) >= 1,
        "deemed disposition still realizes the whole account at the last death"
    );
}

/// After a non-last death rolls A's taxable account to the surviving spouse B,
/// a SURVIVOR-PHASE realization (here a withdrawal) on that account must be
/// attributed to B — not the deceased A. Before the fix the runner stamped
/// realized gains from a frozen `account_owners` map built at path
/// construction and never updated on `Retitled`, so B's survivor-phase gains
/// leaked onto dead A's return (and A's loss bank) — inverting the death-order
/// asymmetry (ADR 0046).
#[test]
fn survivor_phase_realization_attributed_to_surviving_spouse() {
    let (prior, a, b, _acct) = married_household_with_embedded_gain();
    let hh = household_id_of(&prior);

    // A dies turn 2 (rollover A→B). B survives the rest of the horizon — no
    // last death, so no deemed disposition; the only realizations are the
    // survivor-phase withdrawals.
    let sampler = MockSampler::new(vec![deceased(a, hh, ts(2026, 3))]);
    // $20k withdrawal every turn → realizes a cap gain on the taxable account.
    let withdraw = Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::new(Decimal::new(20_000, 0)),
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
    ));
    let strategy = MockStrategy::new(StrategyId("survivor-realize".into()), withdraw);
    let turns = vec![ts(2026, 2), ts(2026, 3), ts(2026, 4), ts(2026, 5)];
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let result = runner.run_path(&prior, 0);

    // Post-rollover (turns 3-5) the taxable account is B's, so its realized
    // gains must be attributed to B — not the deceased A.
    let b_gain = regular_cap_gain_sum_for(&result.log, b);
    assert!(
        b_gain > 0.0,
        "survivor-phase realized cap gain must be attributed to surviving spouse B (b_gain={b_gain})"
    );
}
