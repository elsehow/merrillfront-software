//! Parity: incremental [`sim::income_seam::LiveSalaryIndex`] vs the original
//! whole-log-walk `live_salary_read` (9q74).
//!
//! The index moved the per-call whole-log re-walk (72.7% of tax-aware score
//! CPU — called per turn per member by the disability/unemployment samplers)
//! to a per-path cursor. The decode/filter/route prefix is state-independent,
//! so hoisting it out of the per-read fold must be byte-identical. This test
//! pins that: `spec_live_salary_read` below is the pre-9q74 implementation
//! VERBATIM, and randomized event histories (restarts, benefit-stream hijack
//! attempts, future-dated `at`s, foreign/non-earned streams, stops) assert
//! `live_salary_read == spec` at every read point, on both routes:
//!
//! 1. ephemeral (no runner index — the scoring/test path), and
//! 2. incremental (one `RefCell<LiveSalaryIndex>` advanced as the log grows
//!    turn by turn — the runner path).
//!
//! Mirrors the cache-parity convention of `tax_optimize::sequencer_cache_parity`
//! / `settlement_cache_parity` (q49a.2).

use cashflow::RecurringChange;
use cashflow::event::{CashflowEvent, Period, StopReason};
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::time::{Date, TimeRange, Timestamp};
use events::{Actor, EventLog, SystemActor};
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use proptest::prelude::*;
use rust_decimal::Decimal;
use sim::income_seam::{LiveSalaryIndex, LiveSalaryRead, live_salary_read};
use sim::view::SimView;
use sim::{HouseholdSnapshot, PortfolioState, TaxState};
use std::cell::RefCell;

/// The pre-9q74 `live_salary_read`, verbatim — the behavioral spec.
fn spec_live_salary_read(view: &SimView, member: MemberId, now: Date) -> Option<LiveSalaryRead> {
    let mut member_ids: std::collections::BTreeSet<RecurringId> = std::collections::BTreeSet::new();
    let mut read: Option<LiveSalaryRead> = None;
    for env in view.log().iter() {
        match env.variant.as_str() {
            "CashflowEvent::RecurringIncomeStarted" => {
                let Ok(CashflowEvent::RecurringIncomeStarted {
                    id,
                    category,
                    member: m,
                    amount_per_period,
                    facets,
                    ..
                }) = cashflow::codec::decode(env)
                else {
                    continue;
                };
                let is_earned = matches!(
                    facets.tax,
                    TaxFacet::EmploymentSalary | TaxFacet::SelfEmploymentNet
                );
                if m != member || !is_earned {
                    continue;
                }
                if env.occurred_at.date() > now {
                    continue;
                }
                let joins_lineage = read.is_none() || category == "salary";
                if !joins_lineage {
                    continue;
                }
                member_ids.insert(id);
                let (loss, since) = read
                    .map(|r| (r.in_force_loss, r.in_force_since))
                    .unwrap_or((None, None));
                let unimpaired = match loss {
                    Some(l) if l < 1.0 => {
                        let factor = Decimal::try_from(1.0 - l).unwrap_or(Decimal::ONE);
                        if factor.is_zero() {
                            amount_per_period
                        } else {
                            Currency::<USD>::new(amount_per_period.amount() / factor)
                        }
                    }
                    _ => amount_per_period,
                };
                read = Some(LiveSalaryRead {
                    latest_id: id,
                    live: true,
                    current_amount: amount_per_period,
                    unimpaired_amount: unimpaired,
                    in_force_loss: loss,
                    in_force_since: since,
                });
            }
            "CashflowEvent::RecurringIncomeModified" => {
                let Ok(CashflowEvent::RecurringIncomeModified { id, change, at }) =
                    cashflow::codec::decode(env)
                else {
                    continue;
                };
                if !member_ids.contains(&id) || at > now {
                    continue;
                }
                let Some(r) = read.as_mut() else { continue };
                let targets_latest = id == r.latest_id;
                match change {
                    RecurringChange::PercentIncrease(p) if p < 0.0 => {
                        if targets_latest {
                            r.unimpaired_amount = r.current_amount;
                            r.current_amount = cashflow::apply_change(r.current_amount, &change);
                        }
                        r.in_force_loss = Some(-p);
                        r.in_force_since = Some(at);
                    }
                    RecurringChange::AmountSet(a) => {
                        if targets_latest {
                            r.current_amount = a;
                            r.unimpaired_amount = a;
                        }
                        r.in_force_loss = None;
                        r.in_force_since = None;
                    }
                    other => {
                        if targets_latest {
                            r.current_amount = cashflow::apply_change(r.current_amount, &other);
                            r.unimpaired_amount =
                                cashflow::apply_change(r.unimpaired_amount, &other);
                        }
                    }
                }
            }
            "CashflowEvent::RecurringIncomeStopped" => {
                let Ok(CashflowEvent::RecurringIncomeStopped { id, at, .. }) =
                    cashflow::codec::decode(env)
                else {
                    continue;
                };
                if at > now {
                    continue;
                }
                if let Some(r) = read.as_mut() {
                    if id == r.latest_id {
                        r.live = false;
                    }
                }
            }
            _ => {}
        }
    }
    read
}

// ---------------------------------------------------------------------------
// Randomized event-history model
// ---------------------------------------------------------------------------

const BASE_YEAR: i32 = 2026;

fn month_date(offset: u32) -> Date {
    Date::from_ymd(BASE_YEAR + (offset / 12) as i32, 1 + offset % 12, 1).unwrap()
}

fn month_ts(offset: u32) -> Timestamp {
    Timestamp::from_date(month_date(offset))
}

/// One log operation at `month` (emission time). `target` indexes the minted
/// stream-id list (mod len) so Modified/Stopped can hit ANY prior stream —
/// lineage, benefit, non-earned, or another member's. `at_delta` shifts the
/// semantic `at` relative to emission, INCLUDING into the future (the
/// ordering-sensitive case the index must preserve).
#[derive(Debug, Clone)]
enum Op {
    Start {
        member: usize,
        category: &'static str,
        tax: TaxFacet,
        amount: i64,
    },
    Modify {
        target: usize,
        change_kind: u8,
        magnitude: i64,
        at_delta: i32,
    },
    Stop {
        target: usize,
        at_delta: i32,
    },
}

fn op_strategy() -> impl Strategy<Value = Op> {
    prop_oneof![
        (
            0usize..2,
            prop_oneof![
                Just(("salary", TaxFacet::EmploymentSalary)),
                Just(("salary", TaxFacet::SelfEmploymentNet)),
                Just(("ei_regular_benefit", TaxFacet::EmploymentSalary)),
                Just(("cpp_disability", TaxFacet::EmploymentSalary)),
                Just(("rent", TaxFacet::TaxFree)),
            ],
            1_000i64..20_000
        )
            .prop_map(|(member, (category, tax), amount)| Op::Start {
                member,
                category,
                tax,
                amount,
            }),
        (0usize..6, 0u8..4, 1i64..15_000, -2i32..15).prop_map(
            |(target, change_kind, magnitude, at_delta)| Op::Modify {
                target,
                change_kind,
                magnitude,
                at_delta,
            }
        ),
        (0usize..6, -2i32..15).prop_map(|(target, at_delta)| Op::Stop { target, at_delta }),
    ]
}

/// Materialize ops into envelopes (chronological emission order, like the
/// runner). Returns the envelopes paired with their emission month.
fn build_envelopes(
    ops: &[(u32, Op)],
    members: &[MemberId; 2],
) -> Vec<(u32, events::EventEnvelope)> {
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let mut minted: Vec<RecurringId> = Vec::new();
    let mut out = Vec::new();
    let mut sorted: Vec<&(u32, Op)> = ops.iter().collect();
    sorted.sort_by_key(|(m, _)| *m); // stable: same-month ops keep op order
    for (month, op) in sorted {
        let occurred = month_ts(*month);
        let at_of = |delta: i32| {
            let off = (*month as i32 + delta).max(0) as u32;
            month_date(off)
        };
        let ev = match op {
            Op::Start {
                member,
                category,
                tax,
                amount,
            } => {
                let id = RecurringId::new();
                minted.push(id);
                CashflowEvent::RecurringIncomeStarted {
                    id,
                    category: (*category).into(),
                    member: members[*member],
                    amount_per_period: Currency::<USD>::new(Decimal::new(*amount, 0)),
                    period: Period::Monthly,
                    start: month_date(*month),
                    end: None,
                    facets: FacetBag {
                        category: CategoryFacet::Income,
                        path_dependence: PathDependenceFacet::Independent,
                        tax: *tax,
                        social_insurance: SocialInsuranceFacet::None,
                        currency: cashflow::CurrencyFacet::Usd,
                    },
                }
            }
            Op::Modify {
                target,
                change_kind,
                magnitude,
                at_delta,
            } => {
                if minted.is_empty() {
                    continue;
                }
                let id = minted[target % minted.len()];
                let change = match change_kind {
                    0 => RecurringChange::PercentIncrease(-(*magnitude as f64) / 20_000.0),
                    1 => RecurringChange::PercentIncrease(*magnitude as f64 / 20_000.0),
                    2 => RecurringChange::AmountSet(Currency::<USD>::new(Decimal::new(
                        *magnitude, 0,
                    ))),
                    _ => RecurringChange::AmountIncrease(Currency::<USD>::new(Decimal::new(
                        *magnitude, 0,
                    ))),
                };
                CashflowEvent::RecurringIncomeModified {
                    id,
                    change,
                    at: at_of(*at_delta),
                }
            }
            Op::Stop { target, at_delta } => {
                if minted.is_empty() {
                    continue;
                }
                CashflowEvent::RecurringIncomeStopped {
                    id: minted[target % minted.len()],
                    at: at_of(*at_delta),
                    reason: StopReason::UserDirected,
                }
            }
        };
        out.push((
            *month,
            cashflow::codec::encode(&ev, EventId::new(), occurred, occurred, actor.clone()),
        ));
    }
    out
}

/// Founded + Birthed scaffold so `HouseholdSnapshot::from_log` succeeds.
fn household_scaffold(log: &mut EventLog, founding_member: MemberId) {
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let founding_ts = month_ts(0);
    log.append(build_event(
        &HouseholdEvent::Founded {
            id: HouseholdId::new(),
            founding_member,
        },
        EventId::new(),
        founding_ts,
        actor.clone(),
    ))
    .unwrap();
    log.append(build_person_event(
        &PersonEvent::Birthed {
            id: founding_member,
            dob: Date::from_ymd(1986, 1, 1).unwrap(),
            citizenship: vec![],
            sex: Sex::Male,
        },
        EventId::new(),
        founding_ts,
        actor,
    ))
    .unwrap();
}

fn assert_reads_eq(a: Option<LiveSalaryRead>, b: Option<LiveSalaryRead>, ctx: &str) {
    match (a, b) {
        (None, None) => {}
        (Some(s), Some(n)) => {
            assert_eq!(s.latest_id, n.latest_id, "latest_id {ctx}");
            assert_eq!(s.live, n.live, "live {ctx}");
            assert_eq!(s.current_amount, n.current_amount, "current_amount {ctx}");
            assert_eq!(
                s.unimpaired_amount, n.unimpaired_amount,
                "unimpaired_amount {ctx}"
            );
            assert_eq!(s.in_force_loss, n.in_force_loss, "in_force_loss {ctx}");
            assert_eq!(s.in_force_since, n.in_force_since, "in_force_since {ctx}");
        }
        (s, n) => panic!("spec={s:?} vs new={n:?} {ctx}"),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// Both routes (ephemeral + incremental cursor) equal the verbatim
    /// pre-9q74 walk at every month, for both members, over randomized
    /// histories.
    #[test]
    fn index_matches_spec_walk(
        ops in proptest::collection::vec((0u32..48, op_strategy()), 0..24)
    ) {
        let members = [MemberId::new(), MemberId::new()];
        let envelopes = build_envelopes(&ops, &members);

        // Shared per-path index, advanced as the log grows (runner usage).
        let index = RefCell::new(LiveSalaryIndex::default());
        let mut log = EventLog::in_memory();
        household_scaffold(&mut log, members[0]);

        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow_state = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(month_ts(0), 360);

        let mut cursor = 0usize;
        for now_month in 0u32..50 {
            // Append this month's emissions (chronological, like the runner).
            while cursor < envelopes.len() && envelopes[cursor].0 <= now_month {
                log.append(envelopes[cursor].1.clone()).unwrap();
                cursor += 1;
            }
            let household = HouseholdSnapshot::from_log(&log).unwrap();
            let now = month_date(now_month);
            for member in members {
                let spec = {
                    let view = SimView::new(
                        &log, &portfolio, &market, &cashflow_state, &pref, &household, &tax,
                        &horizon,
                    );
                    spec_live_salary_read(&view, member, now)
                };
                // Route 1: ephemeral index (no runner threading).
                let ephemeral = {
                    let view = SimView::new(
                        &log, &portfolio, &market, &cashflow_state, &pref, &household, &tax,
                        &horizon,
                    );
                    live_salary_read(&view, member, now)
                };
                assert_reads_eq(spec, ephemeral, &format!("ephemeral m={now_month}"));
                // Route 2: incremental runner-threaded index.
                let incremental = {
                    let view = SimView::new(
                        &log, &portfolio, &market, &cashflow_state, &pref, &household, &tax,
                        &horizon,
                    )
                    .with_live_salary_index(&index);
                    live_salary_read(&view, member, now)
                };
                assert_reads_eq(spec, incremental, &format!("incremental m={now_month}"));
            }
        }
    }
}
