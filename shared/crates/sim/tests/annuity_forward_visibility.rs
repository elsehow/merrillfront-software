//! Integration test for merrillfront-ia0j Task 3: the annuity's full-life
//! NOMINAL stream must be registered ONCE, eagerly, at the purchase turn — so
//! the planning consumer (TPAW) sees the WHOLE lifetime stream the moment it is
//! bought, instead of the rolling 12-month window the lazy per-anniversary
//! emitter exposed.
//!
//! The defect this guards is VISIBILITY AT THE PURCHASE TURN. We run a full
//! path with an annuity bought at `t* = month 12`, `payout_months = 300`, then
//! filter the result log to the `RecurringIncomeStarted` segments that were
//! LOGGED AT the purchase turn (envelope `occurred_at == t*`) and carry the
//! `annuity_payout` nominal marker. At least one such purchase-turn-logged
//! segment must cover a FAR month deep in the stream (`t* + 250`).
//!
//!   - PRE-FIX (lazy emitter): at the purchase turn only YEAR 0 is logged
//!     (`[t*+1, t*+12]`); later years are logged at THEIR anniversaries → no
//!     purchase-turn segment reaches `t*+250` → the assertion FAILS (RED).
//!   - POST-FIX (eager full-life registration): the entire stream is logged at
//!     the purchase turn → a segment covers `t*+250` → PASS (GREEN).
//!
//! The `sim` crate cannot depend on `strategy::annuity::WithAnnuity` (higher
//! crate), so — exactly as `pre_fold_trade_site.rs` emits `Action::Trade` from a
//! test-double — we emit the annuity via a test-double strategy that returns an
//! `Action::RegisterCashflowStream` at the purchase turn.

use cashflow::{CashflowEvent, Condition, TaxFacet};
use domain::YearMonth;
use domain::currency::{Currency, USD};
use domain::id::{EventId, MemberId};
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use market::MarketObservation;
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use rust_decimal::Decimal;
use sim::StrategyView;
use sim::action::{
    Action, ActionKind, AllocationDecision, CashflowDirection, CashflowStreamRegistration,
};
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;
use sim::{BlockBootstrapSampler, MCRunner};
use std::collections::BTreeMap;

use test_support::{monthly_turns, ts};
const HORIZON: u32 = 330; // ≥ 320, comfortably past t*+250.
const PURCHASE_TURN: u32 = 12; // t*
const PAYOUT_MONTHS: u32 = 300;
const FAR_OFFSET: u32 = 250; // assert coverage at month t*+250 (≈ month 262).
const START: (i32, u32) = (2026, 1);

/// The calendar `Date` at month-offset `offset` from the sim start.
fn date_at_offset(offset: u32) -> Date {
    monthly_turns(START, (offset + 1) as usize)[offset as usize].date()
}

/// FLAT positive equity return + steady positive inflation every month. The
/// block-bootstrap (block size 1) resamples months, so a heterogeneous series
/// would realize an unpredictable per-turn order; a flat series makes every
/// drawn month identical. Inflation is positive so the realized price level
/// rises — but this test asserts SCHEDULE VISIBILITY (the registered segments'
/// windows), not deflated magnitudes, so the exact rate is immaterial.
const FLAT_EQUITY_RETURN: f64 = 0.03;
const FLAT_MONTHLY_INFLATION: f64 = 0.002;
fn series() -> Vec<MarketObservation> {
    (1..=12)
        .map(|m| {
            MarketObservation::test_fixture(
                YearMonth::new(START.0, m).unwrap(),
                FLAT_EQUITY_RETURN,
                0.001,
                0.0,
                FLAT_MONTHLY_INFLATION,
            )
        })
        .collect()
}

/// Test-double strategy. Every turn it emits a 100%-stocks Allocation (so the
/// fold is well-formed); at `PURCHASE_TURN` it ALSO emits a path-realized
/// annuity registration (`In`, `payout_months > 1` ⇒ `is_path_realized_annuity`).
/// Mirrors `PremiumStrategy` in `pre_fold_trade_site.rs`, swapping the
/// `Action::Trade` for an `Action::RegisterCashflowStream`.
struct AnnuityStrategy {
    annuitant: MemberId,
    start_at: Timestamp,
    emits: Vec<ActionKind>,
}

impl AnnuityStrategy {
    fn new(annuitant: MemberId) -> Self {
        Self {
            annuitant,
            start_at: ts(START.0, START.1),
            emits: vec![ActionKind::Allocation, ActionKind::RegisterCashflowStream],
        }
    }
}

impl Strategy for AnnuityStrategy {
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("annuity-visibility-test-double".into())
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &(),
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        let m = t.months_since(self.start_at);
        let mut actions = vec![Action::Allocation(AllocationDecision {
            stock_fraction: 1.0,
            per_account: BTreeMap::new(),
        })];
        if m == PURCHASE_TURN {
            // A nominal SPIA: positive nominal, no escalator, single-life on the
            // annuitant. `payout_months = 300 > 1` + `In` satisfies
            // `is_path_realized_annuity`, routing it through the eager registration.
            actions.push(Action::RegisterCashflowStream(CashflowStreamRegistration {
                direction: CashflowDirection::In,
                essential: false,
                member: self.annuitant,
                condition: Condition::MemberAlive(self.annuitant),
                purchase_month: t.date(),
                nominal_at_purchase: Currency::<USD>::new(Decimal::new(2_500, 0)),
                escalator_annual: 0.0,
                expected_inflation_annual: 0.02,
                payout_months: PAYOUT_MONTHS,
                category: "annuity_payout_nominal".to_string(),
                investment_in_contract: Currency::<USD>::new(Decimal::new(400_000, 0)),
                exclusion_fraction: 0.6,
                currency: domain::currency::CurrencyFacet::Usd,
                stream_id: None,
            }));
        }
        actions
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &(),
        _actions: &[Action],
        _view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        // No portfolio holdings in this fixture — the test only inspects the
        // cashflow log, so the fold is a pass-through.
        prior
    }
}

/// Prior log founding a household with the single annuitant member (alive), so
/// the runner's `HouseholdSnapshot::from_log` resolves `living_tag` to that
/// member — otherwise the eager registration tags no one and emits nothing.
fn prior_log_with_member(member: MemberId) -> EventLog {
    use domain::country::CountryCode;
    use domain::time::Date as D;
    let mut log = EventLog::in_memory();
    let actor = Actor::System(SystemActor::Sampler(SamplerId("fixture".into())));
    let hh = domain::id::HouseholdId::new();
    log.append(build_event(
        &HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        ts(START.0, START.1),
        actor.clone(),
    ))
    .unwrap();
    log.append(build_person_event(
        &PersonEvent::Birthed {
            id: member,
            dob: D::from_ymd(1960, 6, 15).unwrap(),
            citizenship: vec![CountryCode::CA],
            sex: domain::sex::Sex::Male,
        },
        EventId::new(),
        ts(START.0, START.1),
        actor,
    ))
    .unwrap();
    log
}

fn run() -> sim::runner::PathResult {
    let annuitant = MemberId::new();
    let prior = prior_log_with_member(annuitant);
    let strategy = AnnuityStrategy::new(annuitant);
    let sampler = BlockBootstrapSampler::new(
        series(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(START.0, START.1),
        SamplerId("annuity-visibility-test".into()),
    );
    let turns = monthly_turns(START, HORIZON as usize);
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior).unwrap();
    runner.run_path(&prior, 42)
}

#[test]
fn annuity_income_is_visible_for_full_life_at_purchase() {
    let result = run();

    let purchase_ts = monthly_turns(START, (PURCHASE_TURN + 1) as usize)[PURCHASE_TURN as usize];
    let far_date = date_at_offset(PURCHASE_TURN + FAR_OFFSET);

    // Segments LOGGED at the purchase turn (envelope `occurred_at == t*`) that
    // carry the annuity nominal marker, with their [start, end] windows.
    let purchase_turn_segments: Vec<(Date, Date)> = result
        .log
        .iter()
        .filter(|e| e.occurred_at == purchase_ts)
        .filter(|e| e.variant == "CashflowEvent::RecurringIncomeStarted")
        .filter_map(|e| match cashflow::codec::decode(e) {
            Ok(CashflowEvent::RecurringIncomeStarted {
                category,
                start,
                end,
                ..
            }) if category.starts_with("annuity_payout") => Some((start, end.unwrap_or(start))),
            _ => None,
        })
        .collect();

    eprintln!(
        "[fwd-vis] purchase_turn={PURCHASE_TURN} far_date={far_date:?} \
         segments_logged_at_purchase={} windows={:?}",
        purchase_turn_segments.len(),
        purchase_turn_segments,
    );

    let covers_far = purchase_turn_segments
        .iter()
        .any(|(start, end)| *start <= far_date && far_date <= *end);

    assert!(
        covers_far,
        "the full-life annuity stream must be registered at the purchase turn: \
         expected a segment LOGGED at t*={PURCHASE_TURN} whose window covers month \
         t*+{FAR_OFFSET} ({far_date:?}); pre-fix only year 0 ([t*+1, t*+12]) is logged \
         at purchase. Segments logged at purchase: {purchase_turn_segments:?}"
    );
}

/// merrillfront-ia0j Task 7: the EAGER nominal registration must REAPPLY the
/// n4fo exclusion-ratio tax split (ADR 0062) so the tax engine sees the taxable
/// portion — while the planner (which ignores `TaxFacet`) still sums both
/// segments = the full real income.
///
/// The Task-3 eager loop originally folded a PLAIN (all-`TaxFree`) stream, so
/// real annuity runs were silently UNTAXED. Task 7 threads each yearly segment
/// through `emit_split_annuity_segment`, splitting it into a `TaxFree`
/// return-of-basis half and a `NonQualifiedAnnuityPayout` taxable half (both
/// keeping the `Nominal` path-dependence tag so the view still deflates them).
///
/// The test-double SPIA is `$2,500/mo`, `exclusion_fraction = 0.6`,
/// `investment_in_contract = $400,000` — so an early year's tax-free dollars
/// (`$1,500 × 12 = $18,000`) sit far below the basis cap (it exhausts only after
/// ~22 years), making the EARLY years genuinely two-segment: $1,500 TaxFree +
/// $1,000 taxable, summing to the full $2,500.
///
///   - PRE-FIX (plain fold): every annuity segment is `TaxFree` → the
///     `NonQualifiedAnnuityPayout` assertion FAILS (RED).
///   - POST-FIX (split reapplied): both facets present in the early years; for
///     any month they sum to the full nominal payout → PASS (GREEN).
#[test]
fn annuity_registration_emits_exclusion_ratio_tax_split() {
    use rust_decimal::Decimal;

    let result = run();
    let purchase_ts = monthly_turns(START, (PURCHASE_TURN + 1) as usize)[PURCHASE_TURN as usize];

    // Annuity segments LOGGED at the purchase turn, decoded with their window +
    // tax facet + monthly amount. (Both split halves share the same [start, end]
    // window; the splitter only forks the amount + tax facet + RecurringId.)
    let segments: Vec<(Date, Date, TaxFacet, Decimal)> = result
        .log
        .iter()
        .filter(|e| e.occurred_at == purchase_ts)
        .filter(|e| e.variant == "CashflowEvent::RecurringIncomeStarted")
        .filter_map(|e| match cashflow::codec::decode(e) {
            Ok(CashflowEvent::RecurringIncomeStarted {
                category,
                start,
                end,
                amount_per_period,
                facets,
                ..
            }) if category.starts_with("annuity_payout") => Some((
                start,
                end.unwrap_or(start),
                facets.tax,
                amount_per_period.amount(),
            )),
            _ => None,
        })
        .collect();

    // Restrict to EARLY years (windows starting within the first 5 payout years),
    // where the basis cap does not bind so the split is genuinely two-segment.
    let early_cutoff = date_at_offset(PURCHASE_TURN + 60);
    let early: Vec<_> = segments
        .iter()
        .filter(|(s, ..)| *s <= early_cutoff)
        .collect();

    let has_taxfree = early.iter().any(|(.., tax, _)| *tax == TaxFacet::TaxFree);
    let has_taxable = early
        .iter()
        .any(|(.., tax, _)| *tax == TaxFacet::NonQualifiedAnnuityPayout);

    eprintln!(
        "[tax-split] early_segments={} taxfree_present={has_taxfree} \
         taxable_present={has_taxable} sample={:?}",
        early.len(),
        early.iter().take(4).collect::<Vec<_>>(),
    );

    assert!(
        has_taxfree,
        "early-year annuity segments must include a TaxFree return-of-basis half \
         (n4fo split); got: {early:?}"
    );
    assert!(
        has_taxable,
        "early-year annuity segments must include a NonQualifiedAnnuityPayout \
         taxable half — the eager registration must REAPPLY the exclusion-ratio \
         split (pre-fix the stream is all TaxFree, silently untaxed); got: {early:?}"
    );

    // For the FIRST payout year's window, the TaxFree + taxable amounts must sum
    // to the full nominal payout ($2,500/mo) — the split conserves the cash, only
    // the tax facet differs.
    let first_window = early
        .iter()
        .map(|(s, e, ..)| (*s, *e))
        .min()
        .expect("at least one early annuity segment");
    let window_total: Decimal = early
        .iter()
        .filter(|(s, e, ..)| (*s, *e) == first_window)
        .map(|(.., amt)| *amt)
        .sum();
    assert_eq!(
        window_total,
        Decimal::new(2_500, 0),
        "the split's TaxFree + taxable halves must sum to the full nominal \
         payout for the month (planner sees the full income); window={first_window:?} \
         total={window_total}"
    );
    // And that first window is genuinely a TWO-segment split (both facets), not a
    // degenerate single segment.
    let first_facets: Vec<TaxFacet> = early
        .iter()
        .filter(|(s, e, ..)| (*s, *e) == first_window)
        .map(|(.., tax, _)| *tax)
        .collect();
    assert!(
        first_facets.contains(&TaxFacet::TaxFree)
            && first_facets.contains(&TaxFacet::NonQualifiedAnnuityPayout),
        "the first payout year must split into BOTH facets: {first_facets:?}"
    );
}
