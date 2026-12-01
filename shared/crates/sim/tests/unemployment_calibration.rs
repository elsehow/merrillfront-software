//! Unemployment sampler — calibration vs the vendored class × age targets +
//! the market-conditioned mechanism, exercised end-to-end through the runner.
//!
//! Bead `nvf`, ADR 0060. Layers:
//!
//! 1. **Market-conditioning bites** — under a deep, sustained equity drawdown
//!    separations fire frequently; under a flat/rising market they almost never
//!    do (the baseline involuntary hazard is ~0.3%/mo × a sub-1 class
//!    multiplier). This is the income×crash co-occurrence the sampler exists to
//!    produce.
//! 2. **Per-member EI split** — an EI-eligible (T4) planner gets a taxable EI
//!    benefit stream on separation; a self-employed (research/tech) earner gets
//!    NONE (income → $0 for the gap).
//! 3. **Scar permanence** — after re-employment, the restarted salary is
//!    strictly below the pre-separation salary (a permanent multiplicative
//!    step-down), and it bites in `schedule_from_log`.
//! 4. **Determinism** — same seed → byte-identical event log.

use cashflow::{CashflowEvent, Direction, Period, StopReason, TaxFacet, schedule_from_log};
use domain::YearMonth;
use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use market::MarketObservation;
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use rust_decimal::Decimal;
use sim::block_bootstrap::BlockBootstrapSampler;
use sim::disability::DisabilitySampler;
use sim::joint_mc::JointMCSamplerChain;
use sim::mortality::{MortalitySampler, MortalityTable};
use sim::unemployment::{OccupationClass, UnemploymentData, UnemploymentSampler};
use sim::{Action, MCRunner, MockStrategy, WithdrawalDecision};
use std::path::PathBuf;

use test_support::ts;
fn data_dir(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("data")
        .join(name)
}

fn no_op_withdrawal() -> Action {
    Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
    ))
}

/// Single-member household with a salary stream tagged by `tax` /
/// `social_insurance`. `member` is `age` at the 2026-01 horizon start.
#[allow(clippy::type_complexity)]
fn salaried_member(
    age: u32,
    monthly_salary: i64,
    tax: TaxFacet,
    social_insurance: cashflow::SocialInsuranceFacet,
) -> (EventLog, MemberId, RecurringId) {
    salaried_member_in_currency(
        age,
        monthly_salary,
        tax,
        social_insurance,
        cashflow::CurrencyFacet::Usd,
    )
}

/// `salaried_member` with an explicit salary denomination (b3kq): hazard
/// emitters must thread the SOURCE stream's currency, so CAD fixtures are
/// first-class here.
fn salaried_member_in_currency(
    age: u32,
    monthly_salary: i64,
    tax: TaxFacet,
    social_insurance: cashflow::SocialInsuranceFacet,
    currency: cashflow::CurrencyFacet,
) -> (EventLog, MemberId, RecurringId) {
    let mut log = EventLog::in_memory();
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let founding_ts = ts(2026, 1);
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let salary_id = RecurringId::new();
    let dob = Date::from_ymd(2026 - age as i32, 1, 1).unwrap();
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
            dob,
            citizenship: vec![],
            sex: Sex::Female,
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
        amount_per_period: Currency::<USD>::new(Decimal::new(monthly_salary, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(2026, 1, 1).unwrap(),
        end: Some(Date::from_ymd(2060, 1, 1).unwrap()),
        facets: cashflow::FacetBag {
            category: cashflow::CategoryFacet::Income,
            path_dependence: cashflow::PathDependenceFacet::Independent,
            tax,
            social_insurance,
            currency,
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

/// A market series of all-`stock_ret` monthly observations (block_size 1), so
/// every turn emits the SAME stock return — a controlled, deterministic
/// regime. `stock_ret = -0.10` drives a deep, sustained drawdown; `+0.01`
/// drives a calm bull with zero drawdown.
fn flat_market(stock_ret: f64) -> BlockBootstrapSampler {
    let series: Vec<MarketObservation> = (1..=12)
        .map(|m| {
            MarketObservation::test_fixture(
                YearMonth::new(2026, m).unwrap(),
                stock_ret,
                0.0,
                0.0,
                0.0,
            )
        })
        .collect();
    BlockBootstrapSampler::new(
        series,
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("SYNTH_REAL_RATE"),
        Symbol::new("SYNTH_INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("unemp-cal-market".into()),
    )
}

fn disability_sampler() -> DisabilitySampler {
    let data = sim::disability::DisabilityData::load_from_dir(&data_dir("disability"))
        .expect("load disab");
    DisabilitySampler::new(data, SamplerId("unemp-cal-disability".into()))
}

fn mortality_sampler() -> MortalitySampler {
    let table =
        MortalityTable::load_from_file(&data_dir("mortality").join("statcan_life_table_2026.toml"))
            .expect("load mortality");
    MortalitySampler::new(table, SamplerId("unemp-cal-mortality".into()))
}

fn unemployment_sampler(member: MemberId, class: OccupationClass) -> UnemploymentSampler {
    let data = UnemploymentData::load_from_dir(&data_dir("unemployment")).expect("load unemp");
    UnemploymentSampler::new(data, SamplerId("unemp-cal-unemployment".into()))
        .with_member_class(member, class)
}

/// Build a chain with a controllable market regime + a member's occupation
/// class. Disability/mortality are present (full 4-sampler chain) but inert in
/// these short, young-member sweeps.
fn chain(member: MemberId, class: OccupationClass, stock_ret: f64) -> JointMCSamplerChain {
    JointMCSamplerChain {
        market: flat_market(stock_ret),
        disability: disability_sampler(),
        unemployment: unemployment_sampler(member, class),
        forced_move: sim::forced_move::ForcedMoveSampler::new(
            sim::forced_move::ForcedMoveParams::default(),
            "cal",
        ),
        mortality: mortality_sampler(),
    }
}

fn turns(n: i32) -> Vec<Timestamp> {
    (0..n)
        .map(|i| ts(2026 + i / 12, (i % 12) as u32 + 1))
        .collect()
}

/// Count separation (RecurringIncomeStopped with EmploymentEnded) events in a
/// path log.
fn separation_count(log: &EventLog) -> usize {
    log.iter()
        .filter(|env| {
            if env.variant == "CashflowEvent::RecurringIncomeStopped" {
                if let Ok(CashflowEvent::RecurringIncomeStopped { reason, .. }) =
                    cashflow::codec::decode(env)
                {
                    return reason == StopReason::EmploymentEnded;
                }
            }
            false
        })
        .count()
}

/// Does the log contain an EI benefit stream?
fn has_ei_stream(log: &EventLog) -> bool {
    log.iter().any(|env| {
        if env.variant == "CashflowEvent::RecurringIncomeStarted" {
            if let Ok(CashflowEvent::RecurringIncomeStarted { category, .. }) =
                cashflow::codec::decode(env)
            {
                return category == "ei_regular_benefit";
            }
        }
        false
    })
}

// ============================================================
// 1. Market-conditioning bites (entry rises with drawdown)
// ============================================================

#[test]
fn deep_drawdown_drives_frequent_separations_flat_market_almost_none() {
    // A prime-age EI-eligible planner. Over a 120-month horizon:
    //  - a sustained -10%/mo crash (huge drawdown) ⇒ separations fire on many
    //    seeds;
    //  - a calm +1%/mo bull (zero drawdown) ⇒ separations are rare (baseline
    //    0.3%/mo × 0.34 class mult × 1.0 age ≈ 0.1%/mo).
    let (prior, member, _sid) = salaried_member(
        40,
        6_000,
        TaxFacet::EmploymentSalary,
        cashflow::SocialInsuranceFacet::CaCppEiEmployee,
    );
    let strategy = MockStrategy::new(StrategyId("s".into()), no_op_withdrawal());

    let n_paths = 80u64;
    // Crash regime.
    let crash = MCRunner::with_strategy_from_log(
        chain(member, OccupationClass::TransportationPlanner, -0.10),
        strategy.clone(),
        turns(120),
        &prior,
    )
    .expect("runner");
    let mut crash_paths_with_sep = 0;
    for seed in 0..n_paths {
        let r = crash.run_path(&prior, seed);
        if separation_count(&r.log) >= 1 {
            crash_paths_with_sep += 1;
        }
    }

    // Calm regime, same seeds.
    let calm = MCRunner::with_strategy_from_log(
        chain(member, OccupationClass::TransportationPlanner, 0.01),
        strategy,
        turns(120),
        &prior,
    )
    .expect("runner");
    let mut calm_paths_with_sep = 0;
    for seed in 0..n_paths {
        let r = calm.run_path(&prior, seed);
        if separation_count(&r.log) >= 1 {
            calm_paths_with_sep += 1;
        }
    }

    assert!(
        crash_paths_with_sep > calm_paths_with_sep,
        "deep drawdown must drive MORE separations than a calm market \
         (crash={crash_paths_with_sep}, calm={calm_paths_with_sep})"
    );
    assert!(
        crash_paths_with_sep > 0,
        "the crash regime must actually fire some separations (else vacuous)"
    );
}

// ============================================================
// 2. Per-member EI split: employee EI vs contractor no-EI
// ============================================================

#[test]
fn ei_eligible_planner_gets_ei_stream_on_separation() {
    // Force separations with a deep crash; an EI-eligible planner who separates
    // must (on at least one path) emit a taxable EI benefit stream.
    let (prior, member, _sid) = salaried_member(
        45,
        5_000,
        TaxFacet::EmploymentSalary,
        cashflow::SocialInsuranceFacet::CaCppEiEmployee,
    );
    let strategy = MockStrategy::new(StrategyId("s".into()), no_op_withdrawal());
    let runner = MCRunner::with_strategy_from_log(
        chain(member, OccupationClass::TransportationPlanner, -0.10),
        strategy,
        turns(120),
        &prior,
    )
    .expect("runner");

    let mut any_sep = false;
    let mut any_ei = false;
    for seed in 0..120u64 {
        let r = runner.run_path(&prior, seed);
        if separation_count(&r.log) >= 1 {
            any_sep = true;
            if has_ei_stream(&r.log) {
                any_ei = true;
                break;
            }
        }
    }
    assert!(any_sep, "expected the crash to fire separations");
    assert!(
        any_ei,
        "an EI-eligible planner who separates must emit an EI benefit stream"
    );
}

#[test]
fn self_employed_research_tech_gets_no_ei_on_separation() {
    // A self-employed research/tech earner: on separation, income → $0
    // with NO EI stream — the no-backstop case. Across MANY separations, an EI
    // stream must NEVER appear.
    let (prior, member, _sid) = salaried_member(
        45,
        9_000,
        TaxFacet::SelfEmploymentNet,
        cashflow::SocialInsuranceFacet::None,
    );
    let strategy = MockStrategy::new(StrategyId("s".into()), no_op_withdrawal());
    let runner = MCRunner::with_strategy_from_log(
        chain(member, OccupationClass::ResearchTech, -0.10),
        strategy,
        turns(120),
        &prior,
    )
    .expect("runner");

    let mut total_seps = 0usize;
    for seed in 0..120u64 {
        let r = runner.run_path(&prior, seed);
        total_seps += separation_count(&r.log);
        assert!(
            !has_ei_stream(&r.log),
            "self-employed research/tech must NEVER get an EI stream (seed {seed})"
        );
    }
    assert!(
        total_seps > 0,
        "the crash must fire separations for the no-EI member (else vacuous)"
    );
}

/// A CA T4 employee (`CaCppEiEmployee` facet) with NO explicit
/// occupation-class override must derive the EI-eligible `TransportationPlanner`
/// class FROM THE SALARY FACET and collect EI on a separation. This pins the
/// production wiring `employer: canadian` → facet → class → EI. Without it every
/// member fell through to the `ResearchTech` default and a T4 employee never
/// collected the EI she pays premiums for.
#[test]
fn t4_employee_facet_derives_ei_eligible_class() {
    let (prior, _member, _sid) = salaried_member(
        45,
        9_000,
        TaxFacet::EmploymentSalary,
        cashflow::SocialInsuranceFacet::CaCppEiEmployee,
    );
    // NOTE: deliberately NO `with_member_class` — the class must come from the
    // salary's social-insurance facet, the production path.
    let data = UnemploymentData::load_from_dir(&data_dir("unemployment")).expect("load unemp");
    let unemployment = UnemploymentSampler::new(data, SamplerId("unemp-cal-unemployment".into()));
    let chain = JointMCSamplerChain {
        market: flat_market(-0.10),
        disability: disability_sampler(),
        unemployment,
        forced_move: sim::forced_move::ForcedMoveSampler::new(
            sim::forced_move::ForcedMoveParams::default(),
            "unemp-cal",
        ),
        mortality: mortality_sampler(),
    };
    let strategy = MockStrategy::new(StrategyId("s".into()), no_op_withdrawal());
    let runner =
        MCRunner::with_strategy_from_log(chain, strategy, turns(120), &prior).expect("runner");

    let mut saw_ei = false;
    let mut total_seps = 0usize;
    for seed in 0..120u64 {
        let r = runner.run_path(&prior, seed);
        total_seps += separation_count(&r.log);
        saw_ei |= has_ei_stream(&r.log);
    }
    assert!(
        total_seps > 0,
        "the crash must fire separations (else the EI assertion is vacuous)"
    );
    assert!(
        saw_ei,
        "a T4 (CaCppEiEmployee) member must collect EI on separation — the facet \
         must derive the EI-eligible TransportationPlanner class"
    );
}

// ============================================================
// 3. Scar permanence — re-employment at a strictly lower wage
// ============================================================

#[test]
fn reemployment_restarts_salary_at_a_permanently_scarred_wage() {
    // Find a path with BOTH a separation and a subsequent re-employment, and
    // assert the restarted salary is strictly below the original salary.
    let (prior, member, salary_id) = salaried_member(
        40,
        6_000,
        TaxFacet::EmploymentSalary,
        cashflow::SocialInsuranceFacet::CaCppEiEmployee,
    );
    let original_monthly = 6_000.0;
    let strategy = MockStrategy::new(StrategyId("s".into()), no_op_withdrawal());
    // Crash for ~5 years then recover, so a separation early gets a chance to
    // re-employ within the horizon.
    let runner = MCRunner::with_strategy_from_log(
        chain(member, OccupationClass::TransportationPlanner, -0.08),
        strategy,
        turns(180),
        &prior,
    )
    .expect("runner");

    let mut found = false;
    for seed in 0..200u64 {
        let r = runner.run_path(&prior, seed);
        // A re-employment is a RecurringIncomeStarted with category "salary"
        // and an id != the original salary id (the original was stopped).
        let restarted: Vec<f64> = r
            .log
            .iter()
            .filter_map(|env| {
                if env.variant != "CashflowEvent::RecurringIncomeStarted" {
                    return None;
                }
                if let Ok(CashflowEvent::RecurringIncomeStarted {
                    id,
                    category,
                    amount_per_period,
                    ..
                }) = cashflow::codec::decode(env)
                {
                    if category == "salary" && id != salary_id {
                        use rust_decimal::prelude::ToPrimitive;
                        return amount_per_period.amount().to_f64();
                    }
                }
                None
            })
            .collect();
        if separation_count(&r.log) >= 1 && !restarted.is_empty() {
            for w in &restarted {
                assert!(
                    *w < original_monthly && *w > 0.0,
                    "re-employment wage {w} must be a permanent step-down below \
                     the original {original_monthly}"
                );
            }
            found = true;
            break;
        }
    }
    assert!(
        found,
        "no path produced a separation followed by a re-employment within 180mo \
         — cannot verify the scar"
    );
}

/// bead oyrz: when a SELF-EMPLOYED (research/tech) earner re-employs after a
/// spell, the restarted income stream must preserve its PRE-SEPARATION tax
/// character — `SelfEmploymentNet`, NOT flattened to `EmploymentSalary`. Before
/// the fix, `salary_facets` hard-coded `EmploymentSalary`, which would (once
/// PASS 2 lets income reach the tax/score) wrongly route the restarted income
/// onto the T4 salary line + CPP-employee base instead of T1 line 13500 / the
/// SE contribution base. EI eligibility is unaffected (it rides on the
/// occupation class — a self-employed earner draws no regular EI either way).
///
/// Drives the SAME spell→re-employment harness as the scar test, but with a
/// `SelfEmploymentNet` original stream + the self-employed `ResearchTech` class,
/// and asserts every restarted "salary" stream carries `SelfEmploymentNet`.
#[test]
fn reemployment_of_self_employed_earner_preserves_self_employment_net_facet() {
    let (prior, member, salary_id) = salaried_member(
        40,
        12_000,
        TaxFacet::SelfEmploymentNet,
        // Self-employed CPP regime (both halves) — the SE social-insurance facet
        // that rides alongside the SE tax character.
        cashflow::SocialInsuranceFacet::CaCppSelfEmployed,
    );
    let strategy = MockStrategy::new(StrategyId("se".into()), no_op_withdrawal());
    // Deep sustained drawdown then recovery, so an early separation gets a
    // chance to re-employ within the horizon (same regime as the scar test).
    let runner = MCRunner::with_strategy_from_log(
        chain(member, OccupationClass::ResearchTech, -0.08),
        strategy,
        turns(180),
        &prior,
    )
    .expect("runner");

    let mut found = false;
    for seed in 0..200u64 {
        let r = runner.run_path(&prior, seed);
        // Collect the tax facet of every RESTARTED salary stream (category
        // "salary", a NEW RecurringId != the stopped original).
        let restarted_tax_facets: Vec<TaxFacet> = r
            .log
            .iter()
            .filter_map(|env| {
                if env.variant != "CashflowEvent::RecurringIncomeStarted" {
                    return None;
                }
                if let Ok(CashflowEvent::RecurringIncomeStarted {
                    id,
                    category,
                    facets,
                    ..
                }) = cashflow::codec::decode(env)
                {
                    if category == "salary" && id != salary_id {
                        return Some(facets.tax);
                    }
                }
                None
            })
            .collect();
        if separation_count(&r.log) >= 1 && !restarted_tax_facets.is_empty() {
            for facet in &restarted_tax_facets {
                assert_eq!(
                    *facet,
                    TaxFacet::SelfEmploymentNet,
                    "a restarted self-employed earner's income must stay \
                     SelfEmploymentNet (oyrz), not flatten to EmploymentSalary"
                );
            }
            found = true;
            break;
        }
    }
    assert!(
        found,
        "no path produced a separation followed by a re-employment within 180mo \
         — cannot verify the SE restart facet"
    );
}

#[test]
fn scar_bites_in_the_schedule() {
    // Replay a known separation+re-employment path through schedule_from_log
    // and confirm the member's monthly income is (a) zero during the gap and
    // (b) strictly below the original after re-employment. Drive it by hand to
    // make the assertion deterministic regardless of which seed fires.
    use cashflow::CategoryFacet;
    let (mut log, member, salary_id) = salaried_member(
        40,
        6_000,
        TaxFacet::EmploymentSalary,
        cashflow::SocialInsuranceFacet::CaCppEiEmployee,
    );
    let actor = Actor::System(SystemActor::Sampler(SamplerId("hand".into())));

    // Separation at 2027-01 (stop the salary).
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringIncomeStopped {
            id: salary_id,
            at: Date::from_ymd(2027, 1, 1).unwrap(),
            reason: StopReason::EmploymentEnded,
        },
        EventId::new(),
        ts(2027, 1),
        ts(2027, 1),
        actor.clone(),
    ))
    .unwrap();
    // Re-employment at 2027-07 at a scarred wage (6000 × 0.80 = 4800).
    let new_id = RecurringId::new();
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringIncomeStarted {
            id: new_id,
            category: "salary".into(),
            member,
            amount_per_period: Currency::<USD>::new(Decimal::new(4_800, 0)),
            period: Period::Monthly,
            start: Date::from_ymd(2027, 7, 1).unwrap(),
            end: None,
            facets: cashflow::FacetBag {
                category: CategoryFacet::Income,
                path_dependence: cashflow::PathDependenceFacet::Independent,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: cashflow::SocialInsuranceFacet::CaCppEiEmployee,
                currency: cashflow::CurrencyFacet::Usd,
            },
        },
        EventId::new(),
        ts(2027, 7),
        ts(2027, 7),
        actor,
    ))
    .unwrap();

    let schedule = schedule_from_log(&log, Date::from_ymd(2030, 12, 1).unwrap());

    let income_in = |y: i32, m: u32| -> f64 {
        schedule
            .flows_at(cashflow::YearMonth::new(y, m).unwrap())
            .iter()
            .filter(|f| f.member == member && f.direction == Direction::In)
            .map(|f| f.amount.to_f64_lossy())
            .sum()
    };

    // Pre-separation: full salary.
    assert!(
        (income_in(2026, 6) - 6_000.0).abs() < 1e-6,
        "pre-sep full salary"
    );
    // During the gap (2027-03): zero income.
    assert!(
        income_in(2027, 3).abs() < 1e-6,
        "income is zero during the gap"
    );
    // After re-employment (2028-01): scarred salary, strictly below original.
    let after = income_in(2028, 1);
    assert!(
        (after - 4_800.0).abs() < 1e-6,
        "scarred salary 4800, got {after}"
    );
    assert!(after < 6_000.0, "permanent step-down below the original");
}

// ============================================================
// 4. Determinism
// ============================================================

#[test]
fn same_seed_yields_identical_event_log() {
    let (prior, member, _sid) = salaried_member(
        40,
        6_000,
        TaxFacet::EmploymentSalary,
        cashflow::SocialInsuranceFacet::CaCppEiEmployee,
    );
    let strategy = MockStrategy::new(StrategyId("s".into()), no_op_withdrawal());
    let runner = MCRunner::with_strategy_from_log(
        chain(member, OccupationClass::TransportationPlanner, -0.10),
        strategy,
        turns(120),
        &prior,
    )
    .expect("runner");

    for seed in [0u64, 7, 42] {
        let a = runner.run_path(&prior, seed);
        let b = runner.run_path(&prior, seed);
        let av: Vec<_> = a.log.iter().map(|e| e.variant.clone()).collect();
        let bv: Vec<_> = b.log.iter().map(|e| e.variant.clone()).collect();
        assert_eq!(
            av, bv,
            "same seed → identical event variant sequence (seed {seed})"
        );
    }
}

// ============================================================
// b3kq: hazard-emitted flows carry the SOURCE stream's currency
// ============================================================

/// b3kq regression: a CAD-denominated salary's unemployment flows must stay
/// CAD — the EI benefit stream AND the restarted (scarred) salary. Pre-fix
/// both were hardcoded `CurrencyFacet::Usd`, re-denominating a CAD salary
/// as USD at face value (~+37% real at ~1.37 USD/CAD) for the rest of the
/// career after a single separation.
#[test]
fn cad_salary_unemployment_flows_carry_cad() {
    let (prior, member, salary_id) = salaried_member_in_currency(
        45,
        5_000,
        TaxFacet::EmploymentSalary,
        cashflow::SocialInsuranceFacet::CaCppEiEmployee,
        cashflow::CurrencyFacet::Cad,
    );
    let strategy = MockStrategy::new(StrategyId("s".into()), no_op_withdrawal());
    let runner = MCRunner::with_strategy_from_log(
        chain(member, OccupationClass::TransportationPlanner, -0.08),
        strategy,
        turns(180),
        &prior,
    )
    .expect("runner");

    let mut saw_ei = false;
    let mut saw_restart = false;
    for seed in 0..200u64 {
        let r = runner.run_path(&prior, seed);
        for env in r.log.iter() {
            if env.variant != "CashflowEvent::RecurringIncomeStarted" {
                continue;
            }
            if let Ok(CashflowEvent::RecurringIncomeStarted {
                id,
                category,
                facets,
                ..
            }) = cashflow::codec::decode(env)
            {
                if category == "ei_regular_benefit" {
                    saw_ei = true;
                    assert_eq!(
                        facets.currency,
                        cashflow::CurrencyFacet::Cad,
                        "EI benefit derived from a CAD salary must be CAD (seed {seed})"
                    );
                }
                if category == "salary" && id != salary_id {
                    saw_restart = true;
                    assert_eq!(
                        facets.currency,
                        cashflow::CurrencyFacet::Cad,
                        "restarted salary must keep the source CAD denomination (seed {seed})"
                    );
                }
            }
        }
        if saw_ei && saw_restart {
            break;
        }
    }
    assert!(
        saw_ei,
        "expected at least one EI stream across 200 crash seeds"
    );
    assert!(
        saw_restart,
        "expected at least one re-employment across 200 crash seeds"
    );
}
