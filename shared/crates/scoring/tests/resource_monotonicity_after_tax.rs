//! Layer-2 (tax) resource-monotonicity characterization test — ADR 0086, tk 4m0he6.
//!
//! ## The invariant
//!
//! > Weakly more **after-tax** resources ⇒ weakly more goal achievement.
//!
//! This is the layer-2 analog of the layer-1 (tax-free funding-rule) test
//! `crates/strategy/src/tpaw/single_month.rs::
//! resource_monotonicity_holds_under_risk_wealth_but_the_dial_breaks_it_tax_free`.
//! Where the layer-1 test asserts the property on pure `single_month` math with
//! no tax engine, this asserts it **through the tax-aware sequencer + the
//! December tax settlement** — the canonical tax-aware scoring path — where the
//! avoidable-realization artifact (`rtc6sq`) once *manufactured* a violation:
//! the settlement drained an empty cash tier and sold appreciated lots to pay
//! the bill, so a richer household could fund a goal LESS. The ADR 0087 cash
//! buffer removed that channel; this test locks that the tax layer never again
//! manufactures a resource-monotonicity violation.
//!
//! ## Why this construction isolates layer 2
//!
//! Two synthetic single-member households are IDENTICAL except the *enriched*
//! one holds an extra **tax-free** (Roth) endowment available from t0 — i.e.
//! strictly more after-tax resources, delivered before the goal's horizon. The
//! enriched household therefore cannot owe more tax *on the endowment itself*
//! (Roth withdrawals are tax-free), so any failure of `enriched >= base` would
//! be the mechanism inverting monotonicity, not honest tax economics.
//!
//! - **Income is zeroed in both arms** (pure decumulation). The layer-1 funding
//!   rule dilutes the flex draw by human-capital NPV (puzzle B); zeroing income
//!   removes that term entirely, so the only thing that varies between the two
//!   arms is *financial wealth* — isolating the layer-2 (tax) question from the
//!   layer-1 dilution.
//! - **The flexible goal is BINDING** (large demand neither arm fully funds), so
//!   `FractionOfCostFunded` lands strictly inside `(0, 1)` and *scales with
//!   wealth*. A goal both arms peg at 1.0 would make the assertion vacuous, so
//!   the test guards `base < 1` and `mean(enriched) > mean(base)` explicitly.
//! - **The taxable sleeve is a single $0-basis lot**, so every flex draw sells
//!   all-LTCG and the December settlement realizes a real, growing tax bill —
//!   the channel that used to invert monotonicity is live (guarded: base path
//!   realizes > 0 capital gain).

use cashflow::CurrencyFacet;
use cashflow::event::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::account_type::AccountType;
use domain::currency::{Currency, USD};
use domain::id::{AccountId, EventId, HouseholdId, LotId, MemberId, RecurringId};
use domain::quantity::Quantity;
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use plan_loader::schema::{GoalBinding, GoalSpec, GoalUnitYaml};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::runner::CompletedPathScratch;
use sim::{BlockBootstrapSampler, MCRunner};
use std::collections::{BTreeMap, BTreeSet};
use strategy::tpaw::strategy::TpawStrategy;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::sequencing::TaxAwareSequencer;
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

use test_support::{monthly_turns, ts};
const START: (i32, u32) = (2026, 1);
const HORIZON: usize = 60; // 5 years → crosses five December settlements
const FLEX_MONTHLY: i64 = 40_000; // $40k/mo discretionary demand — binds (> portfolio / horizon)
const BASE_TAXABLE: i64 = 1_500_000; // $1.5M taxable, single $0-basis 2020 lot
const EXTRA_ROTH: i64 = 750_000; // enriched: +$750k tax-free (Roth) endowment at t0
/// Fixed MC seeds. The V7 block-bootstrap sampler gives each a distinct market
/// path, so the per-seed assertion samples a genuine spread of sequences.
const SEEDS: [u64; 8] = [1, 7, 42, 123, 2_024, 31_337, 99_991, 524_287];

fn actor() -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId("monotonicity-probe".into())))
}

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// Build a single-member household log. Shared domain ids (member / household /
/// taxable account / lot) are passed in so the BASE and ENRICHED logs differ in
/// EXACTLY one thing: whether the extra tax-free Roth account is appended. (Event
/// ids are per-append and irrelevant; the member id being shared keeps any
/// mortality draw identical across the two arms for a given seed.)
///
/// The taxable sleeve is $1.5M in a single 2020 $0-basis STOCKS lot (every draw
/// realizes all-LTCG). A $40k/mo DISCRETIONARY ("travel") expense is the only
/// cashflow — no income, no essential — so the run is pure decumulation funding
/// a binding flexible goal.
fn household_log(
    member: MemberId,
    hh: HouseholdId,
    taxable: AccountId,
    lot_id: LotId,
    roth: Option<(AccountId, i64)>,
) -> EventLog {
    let mut log = EventLog::in_memory();
    let at = ts(START.0, START.1);
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());

    log.append(build_event(
        &HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        at,
        actor(),
    ))
    .unwrap();
    log.append(build_person_event(
        &PersonEvent::Birthed {
            id: member,
            // Age 41 at t0 → mortality over the 5-year horizon is negligible and,
            // because the member id is shared, identical across the two arms.
            dob: Date::from_ymd(1985, 1, 1).unwrap(),
            citizenship: vec![],
            sex: Sex::Male,
        },
        EventId::new(),
        at,
        actor(),
    ))
    .unwrap();

    // Taxable account: $1.5M into a single $0-basis 2020 STOCKS lot → all-LTCG.
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: taxable,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
            currency: CurrencyFacet::Usd,
        },
        EventId::new(),
        opened,
        ingest(),
    ))
    .unwrap();
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: taxable,
            amount: Currency::<USD>::new(Decimal::from(BASE_TAXABLE)),
            source: None,
        },
        EventId::new(),
        opened,
        ingest(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account: taxable,
            symbol: Symbol::new("STOCKS"),
            lot_id,
            quantity: Quantity::new(Decimal::from(BASE_TAXABLE)),
            unit_cost: Currency::new(Decimal::ZERO),
        },
        EventId::new(),
        opened,
        ingest(),
    ))
    .unwrap();

    // ENRICHED only: an extra tax-free Roth endowment, contributed as cash at t0
    // (no lot ⇒ Roth withdrawals realize no taxable gain — a pure after-tax
    // resource increment).
    if let Some((roth_id, amount)) = roth {
        log.append(build_account_event(
            &AccountEvent::Opened {
                id: roth_id,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: AccountType::RothIra,
                brokerage: None,
                opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            opened,
            ingest(),
        ))
        .unwrap();
        log.append(build_account_event(
            &AccountEvent::Contributed {
                id: roth_id,
                amount: Currency::<USD>::new(Decimal::from(amount)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest(),
        ))
        .unwrap();
    }

    // $40k/mo DISCRETIONARY "travel" expense — the binding flexible goal's line.
    // (Tax-free facet: the EXPENSE itself carries no tax; the tax bite comes from
    // SELLING the $0-basis taxable lot to fund the draw, settled each December.)
    let flex = CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "travel".into(),
        payer: member,
        amount_per_period: Currency::<USD>::new(Decimal::from(FLEX_MONTHLY)),
        period: cashflow::Period::Monthly,
        start: Date::from_ymd(START.0, START.1, 1).unwrap(),
        end: None,
        condition: cashflow::Condition::MemberAlive(member),
        facets: FacetBag {
            category: CategoryFacet::Discretionary,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: CurrencyFacet::Usd,
        },
    };
    log.append(cashflow::codec::encode(
        &flex,
        EventId::new(),
        at,
        at,
        actor(),
    ))
    .unwrap();

    log
}

/// Real V7-historical block-bootstrap sampler anchored at the path start —
/// mirrors `finplan score`'s market half (block 60, same symbol set). Distinct
/// seeds give distinct market paths, so the per-seed comparison samples a
/// genuine spread of sequences.
fn market_sampler() -> BlockBootstrapSampler {
    BlockBootstrapSampler::new(
        market::V7_OBSERVATIONS.clone(),
        60,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("SYNTH_REAL_RATE"),
        Symbol::new("SYNTH_INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(START.0, START.1),
        SamplerId("monotonicity-market".into()),
    )
}

/// A pure-decumulation TPAW: zero income (layer-2 isolation), a large flexible
/// demand with NO discretionary ceiling (so the dial funds discretionary up to
/// what wealth affords — the wealth-responsive channel under test), zero
/// essential.
fn tpaw_decumulation(id: &str) -> TpawStrategy {
    use strategy::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
    use strategy::tpaw::single_month::TpawRunParams;
    TpawStrategy::new(
        StrategyId(id.into()),
        HORIZON,
        ts(START.0, START.1),
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None, // funded up to what wealth affords
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: 0.04,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: 3.0,
            legacy_target: 0.0,
        },
        TpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            expected_annual_stocks: 0.05,
            expected_annual_bonds: 0.02,
        },
        vec![0.0; HORIZON],                 // income — ZERO (pure decumulation)
        vec![0.0; HORIZON],                 // essential — none
        vec![FLEX_MONTHLY as f64; HORIZON], // flexible demand — binds
        vec![3.0_f32; HORIZON],             // consumption gamma
    )
}

/// The single "travel" flexible goal, scored `FractionOfCostFunded` (continuous /
/// divisible — funding scales smoothly with wealth, the right unit for a
/// monotonicity probe).
fn travel_goal_plans() -> Vec<scoring::GoalPlan> {
    let spec = GoalSpec {
        grade_own: None,
        rent_grade: None,
        natural_unit: None,
        id: "travel".into(),
        priority: 1,
        jnd: 0.03,
        unit: GoalUnitYaml::FractionOfCostFunded,
        binds: vec![GoalBinding {
            claimant: None,
            lines: vec!["travel".into()],
            ..Default::default()
        }],
        group: None,
        label: None,
        description: None,
    };
    scoring::goal_plans_from_specs(&[spec])
}

struct PathOutcome {
    goal_score: f64,
    realized_capital_gain: f64,
}

/// Run one household log on one seed through the canonical TAX-AWARE path
/// (`SequencerRewriter(TaxAwareSequencer)` + `TaxSettlementRewriter`), then score
/// the travel goal. Returns the goal score plus the total realized capital gain
/// (the tax-channel liveness signal).
fn run_and_score(log: &EventLog, seed: u64) -> PathOutcome {
    let accounts = events::project(log, &portfolio::AccountProjection, None)
        .expect("accounts project from the seeded log");
    let account_types: BTreeMap<AccountId, AccountType> = accounts
        .iter()
        .map(|(id, acct)| (*id, acct.account_type))
        .collect();

    let runner = MCRunner::with_strategy_from_log(
        market_sampler(),
        tpaw_decumulation("monotonicity-tpaw"),
        monthly_turns(START, HORIZON),
        log,
    )
    .expect("portfolio projects from the seeded log");

    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(
            TaxAwareSequencer::new(account_types.clone()),
            account_types.clone(),
        ),
        TaxSettlementRewriter::new(
            account_types,
            BTreeMap::new(),
            UsCapitalLossCarryover::zero(),
        ),
    );
    let result = runner.run_path_with_rewriter(log, seed, &mut rewriter);

    let realized_capital_gain: f64 = result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                amount.amount().to_f64()
            }
            _ => None,
        })
        .sum();

    let mut scratch = CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    let cap = scoring::lived_months(&view);
    let goal_score = scoring::goal_scores_for_path(&view, &travel_goal_plans(), cap)[0];

    PathOutcome {
        goal_score,
        realized_capital_gain,
    }
}

/// Run every seed for both arms once; reused by all three assertions.
fn run_all() -> Vec<(u64, PathOutcome, PathOutcome)> {
    let member = MemberId::new();
    let hh = HouseholdId::new();
    let taxable = AccountId::new();
    let lot_id = LotId::new();
    let roth = AccountId::new();

    let base_log = household_log(member, hh, taxable, lot_id, None);
    let enriched_log = household_log(member, hh, taxable, lot_id, Some((roth, EXTRA_ROTH)));

    SEEDS
        .iter()
        .map(|&seed| {
            let base = run_and_score(&base_log, seed);
            let enriched = run_and_score(&enriched_log, seed);
            (seed, base, enriched)
        })
        .collect()
}

/// THE INVARIANT (layer 2): through the tax-aware sequencer + settlement, the
/// enriched household (strictly more tax-free wealth) funds the flexible goal at
/// least as much as the base household, on EVERY seed — up to a small leximin
/// tie band. A failure is the tax layer manufacturing a resource-monotonicity
/// violation (the `rtc6sq` artifact).
#[test]
fn more_tax_free_wealth_funds_the_flexible_goal_at_least_as_much_through_tax_aware_sequencer() {
    let outcomes = run_all();
    // Tie band: one JND (0.03) on the [0,1] FractionOfCostFunded scale — the
    // smallest difference the objective treats as real (ADR 0076). Comfortably
    // above f64 noise; below the per-seed gaps the run actually exhibits.
    const TIE_BAND: f64 = 0.03;
    for (seed, base, enriched) in &outcomes {
        assert!(
            enriched.goal_score >= base.goal_score - TIE_BAND,
            "seed {seed}: enriched goal score ({:.6}) must be >= base ({:.6}) - tie band {TIE_BAND}; \
             the tax layer manufactured a resource-monotonicity violation",
            enriched.goal_score,
            base.goal_score,
        );
    }
}

/// NON-VACUITY: the goal is genuinely under-funded (so funding has room to scale
/// with wealth) AND the enriched arm funds STRICTLY more in aggregate — proving
/// the monotonicity test above exercises wealth-responsiveness rather than two
/// arms degenerately pegged at the same level.
#[test]
fn the_flexible_goal_is_binding_and_extra_wealth_strictly_funds_more() {
    let outcomes = run_all();
    let n = outcomes.len() as f64;
    let mean_base: f64 = outcomes.iter().map(|(_, b, _)| b.goal_score).sum::<f64>() / n;
    let mean_enriched: f64 = outcomes.iter().map(|(_, _, e)| e.goal_score).sum::<f64>() / n;

    // Binding: the base goal is not pegged at 1.0 on at least the representative
    // seed (else the assertion would be vacuous).
    let (_, base0, _) = &outcomes[0];
    assert!(
        base0.goal_score < 0.999,
        "the flexible goal must be BINDING (base score {:.6} < 1.0) so funding can \
         scale with wealth; raise FLEX_MONTHLY if this trips",
        base0.goal_score,
    );

    // Wealth-responsive: strictly more after-tax wealth funds strictly more goal.
    assert!(
        mean_enriched > mean_base + 1e-3,
        "extra tax-free wealth must fund STRICTLY more goal in aggregate: \
         mean_enriched={mean_enriched:.6} vs mean_base={mean_base:.6}",
    );
}

/// TAX-CHANNEL LIVENESS: the base path realizes a positive capital gain, so the
/// settlement-driven realization channel that once inverted monotonicity is
/// actually exercised (the test is not silently bypassing tax).
#[test]
fn the_tax_aware_settlement_channel_actually_bites() {
    let outcomes = run_all();
    let total_base_gain: f64 = outcomes
        .iter()
        .map(|(_, b, _)| b.realized_capital_gain)
        .sum();
    assert!(
        total_base_gain > 0.0,
        "the base household must realize > 0 capital gain across seeds (funding the \
         flex draw sells the $0-basis lot, settled each December); got {total_base_gain:.2} — \
         the tax channel is not live, so the monotonicity test would be hollow",
    );
}
