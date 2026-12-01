//! Shared income-discovery seam for the income-side hazard samplers.
//!
//! Both the [`crate::disability::DisabilitySampler`] (bead `34ie`) and the
//! [`crate::unemployment::UnemploymentSampler`] (bead `nvf`) need to find a
//! member's earned-income stream at `init_path` so they can reduce / suspend /
//! restart it. This module owns the **single copy** of that discovery —
//! [`member_salary_streams`] + the [`SalaryStream`] record — so the two
//! samplers share one implementation rather than each re-deriving it.
//!
//! It was originally written inside `disability.rs` (a code review confirmed
//! it was hazard-agnostic — it filters on `TaxFacet::EmploymentSalary |
//! SelfEmploymentNet` and carries the `social_insurance` facet purely so a
//! caller can branch on T4 vs self-employed). The relocation here keeps the
//! behavior byte-identical and lets both samplers `use
//! crate::income_seam::{member_salary_streams, SalaryStream}`.

use crate::view::SimView;
use cashflow::event::CashflowEvent;
use cashflow::facet::{SocialInsuranceFacet, TaxFacet};
use domain::currency::{Currency, USD};
use domain::id::{MemberId, RecurringId};
use domain::time::Date;
use std::collections::BTreeMap;

/// A member's primary salary stream — its `RecurringId`, the started monthly
/// amount, and its social-insurance facet — captured at `init_path` from the
/// prior log.
///
/// The `social_insurance` facet is the seam that lets a consumer distinguish a
/// T4 employee ([`SocialInsuranceFacet::CaCppEiEmployee`]) from a
/// self-employed earner: the unemployment sampler reads it to decide EI
/// eligibility (a self-employed member draws no regular EI on a gap).
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SalaryStream {
    pub id: RecurringId,
    pub amount_per_month: Currency<USD>,
    /// The stream's social-insurance facet (T4 vs self-employed) — recorded so
    /// a restored / offset / re-started stream can preserve it, and so the
    /// unemployment sampler can gate EI eligibility on it.
    pub social_insurance: SocialInsuranceFacet,
    /// The stream's earned-income TAX character — `EmploymentSalary` (T4) or
    /// `SelfEmploymentNet` (self-employed). Recorded (bead oyrz) so a
    /// re-started stream after an unemployment spell preserves the member's
    /// pre-separation tax character instead of flattening every restart to
    /// `EmploymentSalary` (which would wrongly route a self-employed earner's
    /// restarted income onto the T4 line + CPP-employee base). EI eligibility
    /// is independent — it rides on the occupation class, not this facet.
    pub tax: TaxFacet,
    /// The stream's `start` date (the plan's `start_year`). Recorded so an
    /// income-side sampler only treats the member as EMPLOYED (separable) while
    /// the salary is actually active. Without this, a member whose salary starts
    /// in the future (e.g. a child's materialized adult-phase income) is marked
    /// employed from month 0, and a pre-start "separation" restarts the stream
    /// EARLY — pulling decades of income forward before its real start.
    pub start: Date,
    /// The stream's original `end` date (the plan's `end_year`, or `None` for an
    /// open-ended stream). Recorded so a re-started salary after an unemployment
    /// spell terminates at the SAME calendar end as the original — NOT
    /// open-ended to the horizon. Without this, a single separation+re-employment
    /// converts a finite-career salary (e.g. retires at `end_year`) into one that
    /// pays to the simulation horizon, injecting decades of spurious
    /// post-retirement income.
    pub end: Option<Date>,
    /// The stream's denomination currency (`facets.currency`). Recorded (pjhu) so
    /// a consumer sizing a derived flow off this stream's NATIVE magnitude
    /// (`amount_per_month`) — e.g. the DI overlay sizing its benefit/premium off
    /// the gross — can TAG that derived flow with the income's currency. The
    /// read-time CAD→USD conversion (`CashflowView`, ADR 0054) then re-prices it
    /// per path; without this tag a CAD salary's derived flow is mislabeled USD,
    /// over-scaling it by the FX factor and importing phantom FX risk.
    pub currency: domain::currency::CurrencyFacet,
}

/// Walk a prior log and collect each member's primary salary stream — the
/// FIRST `RecurringIncomeStarted` carrying an `EmploymentSalary` /
/// `SelfEmploymentNet` tax facet for that member. Returns the stream's
/// `RecurringId` + the started monthly amount + its social-insurance facet.
///
/// This is the income-modification seam shared by the disability sampler and
/// the unemployment sampler `nvf`: both need to find a member's earned-income
/// stream to reduce / suspend / restart it. It is intentionally free of any
/// disability- or unemployment-specific logic so either sampler can call it at
/// `init_path`.
///
/// "Primary" = first matching stream in log order. The current plans carry one
/// salary stream per earning member; if a member ever has multiple
/// earned-income streams, this picks the earliest-started one (a documented
/// limitation, not a silent surprise — both income-side samplers share it).
///
/// NOTE for consumers that capture a wage for a later restart (e.g. the
/// unemployment scar): the `amount_per_month` here is the **init_path**
/// snapshot. If a member's salary was modified between `init_path` and the
/// event time (e.g. an intervening raise), capture the LIVE wage at event time
/// rather than this snapshot to avoid clobbering the raise. This record is the
/// stream identity (`id`, `social_insurance`) plus a starting amount — the
/// identity is stable, the amount may be stale.
pub fn member_salary_streams(view: &SimView) -> BTreeMap<MemberId, SalaryStream> {
    member_salary_streams_from_log(view.log())
}

/// Log-taking core of [`member_salary_streams`] (kernel v2d): the kernel's
/// `KernelView` carries the synthesized path log rather than a `SimView`, so
/// the discovery walk is exposed on the log directly. Byte-identical — the
/// view wrapper above delegates here.
pub fn member_salary_streams_from_log(log: &events::EventLog) -> BTreeMap<MemberId, SalaryStream> {
    let mut out: BTreeMap<MemberId, SalaryStream> = BTreeMap::new();
    for env in log.iter() {
        if env.variant != "CashflowEvent::RecurringIncomeStarted" {
            continue;
        }
        let Ok(CashflowEvent::RecurringIncomeStarted {
            id,
            member,
            amount_per_period,
            facets,
            start,
            end,
            ..
        }) = cashflow::codec::decode(env)
        else {
            continue;
        };
        let is_earned = matches!(
            facets.tax,
            TaxFacet::EmploymentSalary | TaxFacet::SelfEmploymentNet
        );
        if !is_earned {
            continue;
        }
        // First earned stream per member wins (don't overwrite).
        out.entry(member).or_insert(SalaryStream {
            id,
            amount_per_month: amount_per_period,
            social_insurance: facets.social_insurance,
            // Preserve the discovered tax character (oyrz) — `is_earned`
            // already restricted this to EmploymentSalary | SelfEmploymentNet.
            tax: facets.tax,
            // Preserve the original active window so a sampler gates separation
            // on the salary actually being active, and a restart terminates at
            // the original end (not open-ended to the horizon).
            start,
            end,
            // Carry the income's denomination (pjhu) so a derived flow (e.g. the
            // DI benefit/premium) inherits it — the magnitude is already native.
            currency: facets.currency,
        });
    }
    out
}

/// The member's LIVE salary, projected from the path log (prv4) — the single
/// source of truth both income-side hazard samplers (disability,
/// unemployment) and the DI policy read at decision points, so they can
/// never desync on salary-stream identity or magnitude:
///
/// - `latest_id` — the member's most recent earned-income stream id. Moves
///   when unemployment restarts the salary under a fresh id; a disability
///   onset/recovery emitted on this id (not a pinned init-path id) lands on
///   the stream that is actually paying.
/// - `live` — false while the stream is stopped (an unemployment spell).
/// - `current_amount` — the stream's current monthly amount (every
///   `RecurringIncomeModified` applied via [`cashflow::apply_change`], the
///   SAME algebra as the cashflow projection — one algebra, two folds).
/// - `unimpaired_amount` — what the stream would pay absent the in-force
///   disability reduction (the scarred/raised wage). The unemployment scar
///   multiplies THIS (a permanent trajectory effect must not compound a
///   temporary disability cut), and a disability recovery restores to THIS
///   (restoring to the init-path snapshot would erase a wage scar).
/// - `in_force_loss` / `in_force_since` — the latest disability reduction
///   (a negative `PercentIncrease` on any of the member's salary ids) not
///   yet cleared by a recovery `AmountSet`. Member-level, id-independent:
///   a reduction stays in force across an unemployment stop/restart, so the
///   restart re-applies it instead of silently erasing it.
#[derive(Debug, Clone, Copy)]
pub struct LiveSalaryRead {
    pub latest_id: RecurringId,
    pub live: bool,
    pub current_amount: Currency<USD>,
    pub unimpaired_amount: Currency<USD>,
    pub in_force_loss: Option<f64>,
    pub in_force_since: Option<Date>,
}

/// One decoded salary-relevant log event, pre-filtered and routed to its
/// member by [`LiveSalaryIndex::advance`]. Holds exactly the fields the
/// [`live_salary_read`] fold consumes — the variant match, codec decode,
/// earned-facet filter and member routing are all state-INDEPENDENT, so they
/// run once per envelope at index time; everything state-DEPENDENT (lineage,
/// `member_ids`, the `now` cutoffs) stays in the per-read fold, in log order,
/// byte-identical to the original whole-log walk (9q74).
#[derive(Debug, Clone)]
enum SalaryLogRecord {
    /// An earned (`EmploymentSalary` | `SelfEmploymentNet`) Started for this
    /// member. `is_salary_category` caches `category == "salary"` — the
    /// lineage-join test (post-prv4 audit).
    Started {
        id: RecurringId,
        is_salary_category: bool,
        amount_per_period: Currency<USD>,
        /// Emission date (`env.occurred_at.date()`) — the Started cutoff.
        occurred: Date,
    },
    /// A Modified on one of this member's earned stream ids.
    Modified {
        id: RecurringId,
        change: cashflow::RecurringChange,
        at: Date,
    },
    /// A Stopped on one of this member's earned stream ids. (The original
    /// walk examined Stopped on ANY id, but only `id == latest_id` has an
    /// effect, and `latest_id` is always one of the member's earned ids — so
    /// routing by owner drops only no-op events.)
    Stopped { id: RecurringId, at: Date },
}

/// Incremental per-member index of salary-relevant log events (9q74).
///
/// [`live_salary_read`] was a whole-log walk per call; called per turn per
/// member from the disability/unemployment samplers it was O(turns ×
/// log-length) per path — 72.7% of tax-aware score CPU. This index is the
/// cursor pattern of `tax_optimize::SequencerProjectionCache` /
/// `SettlementProjectionCache` (q49a.2) applied to the income seam:
/// [`Self::advance`] consumes only envelopes appended since the previous
/// call, so each envelope pays the variant match + decode ONCE per path, and
/// each read folds the member's handful of salary records instead of the
/// whole log.
///
/// The runner owns one per path (in a `RefCell`, threaded through
/// [`SimView::with_live_salary_index`]); a view without one falls back to an
/// ephemeral single-use index — same records, same fold, byte-identical.
#[derive(Debug, Default)]
pub struct LiveSalaryIndex {
    /// Envelopes `[0, cursor)` have been consumed. Append-only log ⇒ a plain
    /// index is a stable cursor.
    cursor: usize,
    by_member: BTreeMap<MemberId, Vec<SalaryLogRecord>>,
    /// Owner of every EARNED stream id seen (lineage or not) — routes
    /// Modified/Stopped records to the member whose fold must consider them.
    id_owner: BTreeMap<RecurringId, MemberId>,
}

impl LiveSalaryIndex {
    /// Consume envelopes appended since the last `advance`. Decode + filter
    /// here is exactly the state-independent prefix of the original walk's
    /// match arms; events that the original walk could never act on (wrong
    /// variant, failed decode, non-earned Started, Modified/Stopped on an id
    /// no earned Started ever minted) are dropped.
    pub fn advance(&mut self, log: &events::EventLog) {
        for env in log.iter().skip(self.cursor) {
            match env.variant.as_str() {
                "CashflowEvent::RecurringIncomeStarted" => {
                    let Ok(CashflowEvent::RecurringIncomeStarted {
                        id,
                        category,
                        member,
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
                    if !is_earned {
                        continue;
                    }
                    self.id_owner.insert(id, member);
                    self.by_member
                        .entry(member)
                        .or_default()
                        .push(SalaryLogRecord::Started {
                            id,
                            is_salary_category: category == "salary",
                            amount_per_period,
                            occurred: env.occurred_at.date(),
                        });
                }
                "CashflowEvent::RecurringIncomeModified" => {
                    let Ok(CashflowEvent::RecurringIncomeModified { id, change, at }) =
                        cashflow::codec::decode(env)
                    else {
                        continue;
                    };
                    let Some(member) = self.id_owner.get(&id).copied() else {
                        continue; // not an earned id — original walk skips it too
                    };
                    self.by_member
                        .entry(member)
                        .or_default()
                        .push(SalaryLogRecord::Modified { id, change, at });
                }
                "CashflowEvent::RecurringIncomeStopped" => {
                    let Ok(CashflowEvent::RecurringIncomeStopped { id, at, .. }) =
                        cashflow::codec::decode(env)
                    else {
                        continue;
                    };
                    let Some(member) = self.id_owner.get(&id).copied() else {
                        continue; // can only no-op: latest_id is always earned
                    };
                    self.by_member
                        .entry(member)
                        .or_default()
                        .push(SalaryLogRecord::Stopped { id, at });
                }
                _ => {}
            }
        }
        self.cursor = log.len();
    }

    /// Fold `member`'s records as of `now` — the state-dependent body of the
    /// original walk, verbatim, over the pre-filtered record sequence (which
    /// preserves log order). Cutoffs are applied here, NOT at index time, so
    /// a non-monotonic `now` (test fixtures pre-injecting an episode history)
    /// reads the state AS OF `now` exactly like the original.
    pub fn read(&self, member: MemberId, now: Date) -> Option<LiveSalaryRead> {
        use cashflow::RecurringChange;
        let records = self
            .by_member
            .get(&member)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let mut member_ids: std::collections::BTreeSet<RecurringId> =
            std::collections::BTreeSet::new();
        let mut read: Option<LiveSalaryRead> = None;
        for rec in records {
            match rec {
                SalaryLogRecord::Started {
                    id,
                    is_salary_category,
                    amount_per_period,
                    occurred,
                } => {
                    let (id, amount_per_period) = (*id, *amount_per_period);
                    if *occurred > now {
                        continue; // not yet emitted as of the read point
                    }
                    // SALARY LINEAGE, not just facet (post-prv4 audit): EI and
                    // CPP-D benefit streams carry TaxFacet::EmploymentSalary too
                    // (taxed like salary), so a facet-only filter let a benefit
                    // stream hijack `latest_id` — a severe-episode recovery then
                    // restored the CPP-D stream instead of the salary (permanent
                    // phantom income LOSS), and a separation stopped the EI
                    // stream instead of the salary (double income after
                    // restart). Lineage rule: the FIRST earned stream seeds the
                    // lineage (the plan's primary salary, mirroring
                    // `member_salary_streams`); later Starteds join ONLY via the
                    // unemployment restart convention (category "salary" — the
                    // sole sampler that re-mints a member's salary id). Benefit
                    // categories ("ei_regular_benefit", "cpp_disability") never
                    // match.
                    let joins_lineage = read.is_none() || *is_salary_category;
                    if !joins_lineage {
                        continue;
                    }
                    member_ids.insert(id);
                    let (loss, since) = read
                        .map(|r| (r.in_force_loss, r.in_force_since))
                        .unwrap_or((None, None));
                    let unimpaired = match loss {
                        // Restart during an in-force reduction: the Started
                        // carries the reduced amount; reconstruct the unimpaired
                        // wage (sub-cent Decimal-division error accepted).
                        Some(l) if l < 1.0 => {
                            let factor = rust_decimal::Decimal::try_from(1.0 - l)
                                .unwrap_or(rust_decimal::Decimal::ONE);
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
                SalaryLogRecord::Modified { id, change, at } => {
                    let (id, at) = (*id, *at);
                    if !member_ids.contains(&id) || at > now {
                        continue;
                    }
                    let Some(r) = read.as_mut() else { continue };
                    let targets_latest = id == r.latest_id;
                    match change {
                        RecurringChange::PercentIncrease(p) if *p < 0.0 => {
                            // Disability onset: record the prior amount as the
                            // unimpaired wage; member-level loss in force.
                            if targets_latest {
                                r.unimpaired_amount = r.current_amount;
                                r.current_amount = cashflow::apply_change(r.current_amount, change);
                            }
                            r.in_force_loss = Some(-*p);
                            r.in_force_since = Some(at);
                        }
                        RecurringChange::AmountSet(a) => {
                            // Disability recovery (or an absolute reset): the
                            // member-level loss clears.
                            if targets_latest {
                                r.current_amount = *a;
                                r.unimpaired_amount = *a;
                            }
                            r.in_force_loss = None;
                            r.in_force_since = None;
                        }
                        other => {
                            // A raise etc.: applies to both views of the wage.
                            if targets_latest {
                                r.current_amount = cashflow::apply_change(r.current_amount, other);
                                r.unimpaired_amount =
                                    cashflow::apply_change(r.unimpaired_amount, other);
                            }
                        }
                    }
                }
                SalaryLogRecord::Stopped { id, at } => {
                    if *at > now {
                        continue;
                    }
                    if let Some(r) = read.as_mut() {
                        if *id == r.latest_id {
                            r.live = false;
                        }
                    }
                }
            }
        }
        read
    }
}

/// Project [`LiveSalaryRead`] for `member` from the log behind `view`.
/// Returns `None` when the member has no earned-income stream at all.
///
/// One forward fold in log order: `Started` (earned, member's) moves
/// `latest_id` and resets the amounts — a restart Started during an in-force
/// reduction carries the REDUCED amount, so `unimpaired` is reconstructed as
/// `current / (1 - loss)` (one Decimal division; sub-cent reconstruction
/// error, documented). `Modified` on ANY of the member's salary ids applies
/// [`cashflow::apply_change`] to the amounts when it targets `latest_id`,
/// and flips the member-level loss state: negative `PercentIncrease` sets
/// it (recording the prior amount as `unimpaired`); `AmountSet` clears it
/// (a disability recovery). `Stopped` on `latest_id` marks the stream dead.
/// `now` cuts off events dated AFTER the read point: emission-time
/// (`occurred_at`) for `Started`, the semantic `at` for `Modified`/`Stopped`.
/// In a live path the log only contains past turns, so the filter is a
/// no-op; test fixtures that pre-inject a whole episode history (and any
/// future replay) read the state AS OF `now` rather than the log's end.
///
/// Cost (9q74): with a runner-threaded [`LiveSalaryIndex`]
/// ([`SimView::with_live_salary_index`]) this is an O(new envelopes)
/// amortized cursor advance + a fold over the member's handful of salary
/// records. Without one (scoring / completed-path / test views) it builds an
/// ephemeral index — one whole-log walk, the pre-9q74 per-call cost.
pub fn live_salary_read(view: &SimView, member: MemberId, now: Date) -> Option<LiveSalaryRead> {
    if let Some(cell) = view.live_salary_index() {
        let mut idx = cell.borrow_mut();
        idx.advance(view.log());
        return idx.read(member, now);
    }
    let mut idx = LiveSalaryIndex::default();
    idx.advance(view.log());
    idx.read(member, now)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::household_state::HouseholdSnapshot;
    use crate::portfolio_state::PortfolioState;
    use crate::tax_state::TaxState;
    use cashflow::event::Period;
    use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet};
    use domain::id::{EventId, HouseholdId};
    use domain::sex::Sex;
    use domain::time::{Date, TimeRange};
    use events::{Actor, EventLog, SystemActor};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
    use rust_decimal::Decimal;
    use test_support::ts;

    /// Single-member household with one salary stream tagged `tax` /
    /// `social_insurance`. Returns the log + ids.
    fn household_with_salary(
        salary_mo: i64,
        tax: TaxFacet,
        social_insurance: SocialInsuranceFacet,
    ) -> (EventLog, MemberId, RecurringId) {
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let founding_ts = ts(2026, 1);
        let hh = HouseholdId::new();
        let member = MemberId::new();
        let salary_id = RecurringId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: member,
            },
            EventId::new(),
            founding_ts,
            actor.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: member,
                dob: Date::from_ymd(1986, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            founding_ts,
            actor.clone(),
        ))
        .unwrap();
        let ev = CashflowEvent::RecurringIncomeStarted {
            id: salary_id,
            category: "salary".into(),
            member,
            amount_per_period: Currency::<USD>::new(Decimal::new(salary_mo, 0)),
            period: Period::Monthly,
            start: Date::from_ymd(2026, 1, 1).unwrap(),
            end: Some(Date::from_ymd(2055, 1, 1).unwrap()),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax,
                social_insurance,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };
        log.append(cashflow::codec::encode(
            &ev,
            EventId::new(),
            founding_ts,
            founding_ts,
            actor,
        ))
        .unwrap();
        (log, member, salary_id)
    }

    #[test]
    fn salary_discovery_finds_earned_stream_and_carries_social_insurance() {
        let (log, member, salary_id) = household_with_salary(
            10_000,
            TaxFacet::EmploymentSalary,
            SocialInsuranceFacet::CaCppEiEmployee,
        );
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 360);
        let view = SimView::new(
            &log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );
        let streams = member_salary_streams(&view);
        assert_eq!(streams.len(), 1);
        let s = streams.get(&member).expect("member salary");
        assert_eq!(s.id, salary_id);
        assert_eq!(s.amount_per_month.amount(), Decimal::new(10_000, 0));
        // The social-insurance facet is carried through — the seam the
        // unemployment sampler reads for EI eligibility.
        assert_eq!(s.social_insurance, SocialInsuranceFacet::CaCppEiEmployee);
    }

    #[test]
    fn salary_discovery_carries_self_employed_facet() {
        // A self-employed (SelfEmploymentNet) stream is discovered too, and
        // its None social-insurance facet rides through — this is how the
        // unemployment sampler learns a member is self-employed (no EI).
        let (log, member, _) = household_with_salary(
            12_000,
            TaxFacet::SelfEmploymentNet,
            SocialInsuranceFacet::None,
        );
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 360);
        let view = SimView::new(
            &log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );
        let s = member_salary_streams(&view)
            .get(&member)
            .copied()
            .expect("self-employed stream discovered");
        assert_eq!(s.social_insurance, SocialInsuranceFacet::None);
    }

    #[test]
    fn non_earned_streams_are_ignored() {
        // A TaxFree benefit stream must NOT be discovered as a salary.
        let (log, member, _) =
            household_with_salary(5_000, TaxFacet::TaxFree, SocialInsuranceFacet::None);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 360);
        let view = SimView::new(
            &log, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
        );
        assert!(!member_salary_streams(&view).contains_key(&member));
    }
    /// prv4: the live-salary fold follows the unemployment restart chain —
    /// stop on the original id, restart under a NEW id at a scarred wage —
    /// so `latest_id` is the RESTARTED stream, not the init-path pin.
    #[test]
    fn scheduled_pay_change_preserves_disability_in_both_salary_amounts() {
        let (mut log, member, salary_id) = household_with_salary(
            10000,
            TaxFacet::EmploymentSalary,
            SocialInsuranceFacet::CaCppEiEmployee,
        );
        for (year, change) in [
            (2027, cashflow::RecurringChange::PercentIncrease(-0.4)),
            (2028, cashflow::RecurringChange::ScheduledScale(0.8)),
        ] {
            let at = ts(year, 1);
            log.append(cashflow::codec::encode(
                &CashflowEvent::RecurringIncomeModified {
                    id: salary_id,
                    change,
                    at: at.date(),
                },
                EventId::new(),
                at,
                at,
                Actor::System(SystemActor::InitialPlanIngest),
            ))
            .unwrap();
        }
        let mut index = LiveSalaryIndex::default();
        index.advance(&log);
        let read = index
            .read(member, Date::from_ymd(2028, 2, 1).unwrap())
            .unwrap();
        assert_eq!(read.in_force_loss, Some(0.4));
        assert_eq!(read.unimpaired_amount.amount(), Decimal::from(8000));
        assert_eq!(read.current_amount.amount(), Decimal::from(4800));
        let state = cashflow::CashflowState::from_log(&log);
        let view = cashflow::CashflowView::new(&state);
        let actual: Decimal = view
            .schedule()
            .flows_at(domain::YearMonth::new(2028, 2).unwrap())
            .iter()
            .filter(|flow| flow.is_income_not_savings())
            .map(|flow| flow.amount.amount())
            .sum();
        assert_eq!(actual, Decimal::from(4800));
    }

    #[test]
    fn live_salary_read_follows_restart_chain() {
        let (mut log, member, salary_id) = household_with_salary(
            10_000,
            TaxFacet::EmploymentSalary,
            SocialInsuranceFacet::CaCppEiEmployee,
        );
        let actor = Actor::System(SystemActor::Sampler(events::SamplerId("u".into())));
        // Separation: stop the original stream.
        let stop = CashflowEvent::RecurringIncomeStopped {
            id: salary_id,
            at: Date::from_ymd(2030, 3, 1).unwrap(),
            reason: cashflow::StopReason::EmploymentEnded,
        };
        log.append(cashflow::codec::encode(
            &stop,
            EventId::new(),
            ts(2030, 3),
            ts(2030, 3),
            actor.clone(),
        ))
        .unwrap();
        // Mid-spell read: latest id is the stopped original; not live.
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow_st = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        {
            let view = SimView::new(
                &log,
                &portfolio,
                &market,
                &cashflow_st,
                &pref,
                &household,
                &tax,
                &horizon,
            );
            let r =
                live_salary_read(&view, member, Date::from_ymd(2099, 1, 1).unwrap()).expect("read");
            assert_eq!(r.latest_id, salary_id);
            assert!(!r.live, "stopped mid-spell");
        }
        // Restart at a scarred wage under a NEW id.
        let new_id = RecurringId::new();
        let restart = CashflowEvent::RecurringIncomeStarted {
            id: new_id,
            category: "salary".into(),
            member,
            amount_per_period: Currency::<USD>::new(Decimal::new(9_000, 0)),
            period: Period::Monthly,
            start: Date::from_ymd(2030, 9, 1).unwrap(),
            end: Some(Date::from_ymd(2055, 1, 1).unwrap()),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };
        log.append(cashflow::codec::encode(
            &restart,
            EventId::new(),
            ts(2030, 9),
            ts(2030, 9),
            actor,
        ))
        .unwrap();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow_st,
            &pref,
            &household,
            &tax,
            &horizon,
        );
        let r = live_salary_read(&view, member, Date::from_ymd(2099, 1, 1).unwrap()).expect("read");
        assert_eq!(r.latest_id, new_id, "live id moved to the restarted stream");
        assert!(r.live);
        assert_eq!(r.current_amount.amount(), Decimal::new(9_000, 0));
        assert_eq!(
            r.unimpaired_amount.amount(),
            Decimal::new(9_000, 0),
            "no disability in force: unimpaired == current (the scarred wage)"
        );
        assert_eq!(r.in_force_loss, None);
    }

    /// prv4: a disability reduction stays IN FORCE across a stop/restart —
    /// the member-level loss is id-independent — and the unimpaired wage
    /// tracks the prior amount so a recovery can restore without erasing a
    /// scar.
    #[test]
    fn live_salary_read_tracks_in_force_loss_across_restart() {
        let (mut log, member, salary_id) = household_with_salary(
            10_000,
            TaxFacet::EmploymentSalary,
            SocialInsuranceFacet::CaCppEiEmployee,
        );
        let actor = Actor::System(SystemActor::Sampler(events::SamplerId("d".into())));
        let append_cf = |log: &mut EventLog, ev: &CashflowEvent, y: i32, m: u32| {
            log.append(cashflow::codec::encode(
                ev,
                EventId::new(),
                ts(y, m),
                ts(y, m),
                Actor::System(SystemActor::Sampler(events::SamplerId("d".into()))),
            ))
            .unwrap();
        };
        let _ = &actor;
        // Disability onset: -40% on the original stream.
        append_cf(
            &mut log,
            &CashflowEvent::RecurringIncomeModified {
                id: salary_id,
                change: cashflow::RecurringChange::PercentIncrease(-0.4),
                at: Date::from_ymd(2029, 1, 1).unwrap(),
            },
            2029,
            1,
        );
        // Separation mid-disability; restart at a scarred wage that the
        // emitter computed as scarred_unimpaired(9000) x (1 - 0.4) = 5400.
        append_cf(
            &mut log,
            &CashflowEvent::RecurringIncomeStopped {
                id: salary_id,
                at: Date::from_ymd(2029, 6, 1).unwrap(),
                reason: cashflow::StopReason::EmploymentEnded,
            },
            2029,
            6,
        );
        let new_id = RecurringId::new();
        append_cf(
            &mut log,
            &CashflowEvent::RecurringIncomeStarted {
                id: new_id,
                category: "salary".into(),
                member,
                amount_per_period: Currency::<USD>::new(Decimal::new(5_400, 0)),
                period: Period::Monthly,
                start: Date::from_ymd(2030, 1, 1).unwrap(),
                end: Some(Date::from_ymd(2055, 1, 1).unwrap()),
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::EmploymentSalary,
                    social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            },
            2030,
            1,
        );
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow_st = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        {
            let view = SimView::new(
                &log,
                &portfolio,
                &market,
                &cashflow_st,
                &pref,
                &household,
                &tax,
                &horizon,
            );
            let r =
                live_salary_read(&view, member, Date::from_ymd(2099, 1, 1).unwrap()).expect("read");
            assert_eq!(r.latest_id, new_id);
            assert_eq!(
                r.in_force_loss,
                Some(0.4),
                "loss survives the stop/restart (member-level, id-independent)"
            );
            assert_eq!(r.current_amount.amount(), Decimal::new(5_400, 0));
            assert_eq!(
                r.unimpaired_amount.amount(),
                Decimal::new(9_000, 0),
                "unimpaired reconstructed as current / (1 - loss)"
            );
        }
        // Recovery on the LIVE (restarted) id clears the loss.
        append_cf(
            &mut log,
            &CashflowEvent::RecurringIncomeModified {
                id: new_id,
                change: cashflow::RecurringChange::AmountSet(Currency::<USD>::new(Decimal::new(
                    9_000, 0,
                ))),
                at: Date::from_ymd(2031, 1, 1).unwrap(),
            },
            2031,
            1,
        );
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow_st,
            &pref,
            &household,
            &tax,
            &horizon,
        );
        let r = live_salary_read(&view, member, Date::from_ymd(2099, 1, 1).unwrap()).expect("read");
        assert_eq!(r.in_force_loss, None, "recovery clears the loss");
        assert_eq!(r.current_amount.amount(), Decimal::new(9_000, 0));
    }
    /// Post-prv4 audit (P1): EI / CPP-D benefit streams carry
    /// `TaxFacet::EmploymentSalary` but must NOT join the salary lineage —
    /// a facet-only filter let them hijack `latest_id`, mis-routing the
    /// disability recovery (onto CPP-D: salary cut never reversed) and the
    /// unemployment separation stop (onto EI: double income after restart).
    #[test]
    fn benefit_streams_do_not_hijack_salary_lineage() {
        let (mut log, member, salary_id) = household_with_salary(
            10_000,
            TaxFacet::EmploymentSalary,
            SocialInsuranceFacet::CaCppEiEmployee,
        );
        let actor = Actor::System(SystemActor::Sampler(events::SamplerId("d".into())));
        // A CPP-D benefit stream: member-tagged, EmploymentSalary facet,
        // category "cpp_disability" — exactly what the disability sampler
        // emits on a severe episode.
        let cpp_id = RecurringId::new();
        log.append(cashflow::codec::encode(
            &CashflowEvent::RecurringIncomeStarted {
                id: cpp_id,
                category: "cpp_disability".into(),
                member,
                amount_per_period: Currency::<USD>::new(Decimal::new(1_741, 0)),
                period: Period::Monthly,
                start: Date::from_ymd(2027, 2, 1).unwrap(),
                end: Some(Date::from_ymd(2030, 1, 1).unwrap()),
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::EmploymentSalary,
                    social_insurance: SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Cad,
                },
            },
            EventId::new(),
            ts(2027, 2),
            ts(2027, 2),
            actor.clone(),
        ))
        .unwrap();
        // An unemployment RESTART (category "salary") joins the lineage.
        let restart_id = RecurringId::new();
        log.append(cashflow::codec::encode(
            &CashflowEvent::RecurringIncomeStopped {
                id: salary_id,
                at: Date::from_ymd(2027, 6, 1).unwrap(),
                reason: cashflow::StopReason::EmploymentEnded,
            },
            EventId::new(),
            ts(2027, 6),
            ts(2027, 6),
            actor.clone(),
        ))
        .unwrap();
        log.append(cashflow::codec::encode(
            &CashflowEvent::RecurringIncomeStarted {
                id: restart_id,
                category: "salary".into(),
                member,
                amount_per_period: Currency::<USD>::new(Decimal::new(9_000, 0)),
                period: Period::Monthly,
                start: Date::from_ymd(2027, 9, 1).unwrap(),
                end: None,
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::EmploymentSalary,
                    social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            },
            EventId::new(),
            ts(2027, 9),
            ts(2027, 9),
            actor,
        ))
        .unwrap();

        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(1_000_000.0, 0.6);
        let market = market::MarketState::empty();
        let cashflow_st = cashflow::CashflowState::empty();
        let pref = preference::PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 600);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow_st,
            &pref,
            &household,
            &tax,
            &horizon,
        );
        // Mid-2027 (CPP-D started, salary still live): lineage stays on the
        // SALARY, not the benefit.
        let r = live_salary_read(&view, member, Date::from_ymd(2027, 3, 1).unwrap()).expect("read");
        assert_eq!(
            r.latest_id, salary_id,
            "a CPP-D benefit stream must not hijack the salary lineage"
        );
        // After the restart: lineage moves to the restarted salary.
        let r = live_salary_read(&view, member, Date::from_ymd(2099, 1, 1).unwrap()).expect("read");
        assert_eq!(
            r.latest_id, restart_id,
            "the unemployment restart (category \"salary\") joins the lineage"
        );
        assert_eq!(r.current_amount.amount(), Decimal::new(9_000, 0));
    }
}
