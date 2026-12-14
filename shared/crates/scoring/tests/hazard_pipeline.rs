//! Whole-pipeline hazard integration test (v3.0.0 regression net, bead rygi).
//!
//! The per-sampler calibration suites
//! (`crates/sim/tests/{disability,unemployment,mortality}_calibration.rs`) and
//! the income-seam suite (`crates/strategy/tests/cashflow_reaches_score.rs`)
//! already prove each hazard FIRES and bites the schedule, and that income
//! reaches wealth with no double-count. What was NOT tested anywhere: a
//! **salaried** household run through the **full** `JointMCSamplerChain`
//! `{market, disability, unemployment, mortality}` (incl. the `SYNTH_CADUSD` FX
//! leg) end-to-end to a `PolicyScore`, asserting the score/wealth delta between
//! hazards-inert and hazards-active. The only existing whole-chain tests use an
//! aged, no-salary member (`crates/scoring/tests/integration.rs`,
//! `crates/sim/src/joint_mc.rs` test mod) where the income hazards never bite
//! (`tracked_member_count() == 0`).
//!
//! This is the regression net for the whole hazard layer and the noise-robust
//! complement to the N=5 score goldens (z4d4): goldens are fragile single-seed
//! detectors; this test uses N=128 medians/quantiles to assert signed,
//! attributable score moves, and owns its own seed count to sidestep z4d4
//! fragility entirely.
//!
//! ## Reuse, not duplication
//! - The four-sampler chain is built via `sim::canonical_v3_chain` (the ONE
//!   source of truth bead rygi extracted — see `crates/sim/src/canonical_chain.rs`).
//! - Hazard toggles + fixtures + strategy builders + median/quantile helpers
//!   live in the shared `testkit` crate (reused by the next task, gr9g).
//! - Per-sampler onset-band / separation-frequency calibration is NOT
//!   re-asserted here (already covered) — this is strictly the JOINT, SALARIED,
//!   SCORE-LEVEL gap.
//!
//! ## "Toggle" = run the SAME pipeline twice (inert vs active), attribute the
//! score delta to the one hazard that changed. The absolute unemployment
//! separation pin (`with_separation_probability_pin`) holds the market path
//! identical across both arms so the separation event is the only difference —
//! clean A/B attribution (the basis of P1).
//!
//! ## Property → fixture map (each chosen so the probe BITES, not vacuously):
//! - P0: a true {market,mortality}-only chain is architecturally impossible
//!   (`JointMCSamplerChain` is hardwired to four samplers), so P0's substantive
//!   guarantee — inert hazards don't perturb the {market,mortality} baseline —
//!   is carried by `p0_inert_emits_nothing` (inert hazards emit zero events) +
//!   `p0_unemployment_does_not_perturb_death_draws` (a score-moving hazard
//!   leaves death draws bit-identical, ADR 0059/0052). The
//!   `p0_all_inert_pipeline_is_byte_reproducible_*` tests verify determinism of
//!   the inert pipeline (not inert-vs-a-smaller-chain).
//! - P1 unemployment (median bequest ↓): accumulation regime (income
//!   accumulates → terminal wealth is monotone in cumulative income; a forced
//!   separation crushes the median bequest).
//! - P1 disability — BOTH bead conjuncts: (i) income loss ↓ bequest, asserted as
//!   a PAIRED per-seed monotonicity (accumulation regime): ∀ seed
//!   bequest_active ≤ bequest_inert AND ∃ seed strictly < (a median can't move
//!   it — `incidence_multiplier:1000` clamps to the SSA bound → onset on only
//!   ~6.25% of seeds; the strictly-less seeds are exactly the onset seeds); and
//!   (ii) essential-CVaR ↑ from the care expense (income-dependent RETIRED
//!   regime with a base essential the household must fund).
//! - P1 FX: a WIRING SMOKE TEST only — the `SYNTH_CADUSD` leg flows through the
//!   joint chain. `scoring` is tax-blind (no tax field on `PolicyScore`), and
//!   the FX→score channel lands only through the tax-settlement rewriter, so the
//!   signed debit==report-under-non-parity-FX property is asserted end-to-end by
//!   `cli/src/bin/finplan/score.rs::full_path_debit_equals_report_under_non_parity_fx`
//!   (referenced, not duplicated, per "reuse, do NOT duplicate").
//! - P2 fire-order + sole death emitter: a salaried member with disability +
//!   unemployment forced + the high-hazard mortality table, on a seed where ALL
//!   FOUR fire (seed 2) — the new coverage the aged/no-salary joint test lacks.
//! - P3 no double-count: zero returns + a static test-double strategy + forced
//!   unemployment reducing `Σincome` — terminal wealth equals
//!   `INITIAL + Σincome − Σwithdrawal` EXACTLY through the full chain.

use testkit::*;

// ============================================================================
// P0 — inert hazards do not perturb the {market, mortality} baseline
// ============================================================================
//
// The bead's P0 is "all hazards inert => PolicyScore byte-identical to a
// {market, mortality}-only chain." A TRUE two-sampler chain CANNOT be
// constructed — `JointMCSamplerChain` is hardwired to exactly four samplers
// (`market, disability, unemployment, mortality`) — so `market_mortality_only()`
// is necessarily the all-inert four-sampler chain itself. P0's substantive
// guarantee is therefore carried NOT by a self-comparison but by two real
// ADR-0051/0052 guards below:
//
//   - `p0_inert_emits_nothing` — the inert disability + unemployment samplers
//     emit ZERO events across all seeds (so "inert" is genuine inertness, not a
//     coincidental self-cancellation), AND
//   - `p0_unemployment_does_not_perturb_death_draws` — activating a hazard that
//     DOES move the score (forced unemployment) leaves every mortality death
//     month bit-identical (market gets the unmixed seed; mortality gets
//     seed^MORTALITY_DOMAIN_MIX; both INDEPENDENT of the income samplers' draw).
//
// Together those establish: the {market, mortality} marginal is unchanged by
// the presence/inertness of the income hazards.
//
// The two tests immediately below are NOT the inert-vs-baseline comparison
// (that baseline can't be built); they verify the all-inert pipeline is
// byte-REPRODUCIBLE / deterministic — same seeds, two independent
// constructions, bit-identical PolicyScore. (This reuses the byte-diff helper
// the real guards above also rely on; it is a determinism check, not a fragile
// single-seed golden.)

fn assert_all_inert_deterministic<St: sim::strategy::Strategy + Sync, Mk: Fn() -> St>(
    hh: &SalariedHousehold,
    make: Mk,
    label: &str,
) {
    // Two INDEPENDENT constructions of the all-inert four-sampler chain. Both
    // are `chain_with_toggles(all_inert)` (a true {market,mortality}-only chain
    // is architecturally impossible — see the module comment), so this asserts
    // byte-reproducibility of the inert pipeline, not inert-vs-a-smaller-chain.
    // The SAME household instance threads into both the strategy builder and the
    // runner (no double-`default_household()`).
    let (run_a, _) = run_policy(market_mortality_only(hh.member), make(), hh);
    let (run_b, _) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), false),
        make(),
        hh,
    );
    assert!(
        first_policy_score_diff(&run_a, &run_b).is_none(),
        "{label}: the all-inert pipeline must be byte-REPRODUCIBLE across \
         independent constructions on the same seeds. diff: {:?}",
        first_policy_score_diff(&run_a, &run_b)
    );
}

#[test]
fn p0_all_inert_pipeline_is_byte_reproducible_tpaw() {
    let hh = default_household();
    assert_all_inert_deterministic(&hh, || build_tpaw(&hh), "TPAW");
}

#[test]
fn p0_all_inert_pipeline_is_byte_reproducible_spaw() {
    let hh = default_household();
    assert_all_inert_deterministic(&hh, || build_spaw(&hh), "SPAW");
}

#[test]
fn p0_inert_emits_nothing() {
    // The inertness half: across all N seeds the all-inert chain emits ZERO
    // disability + unemployment events. Without this, P0's byte-identity could
    // hold trivially even if "inert" silently fired and self-cancelled.
    let hh = default_household();
    let mut care = 0;
    let mut income_mod = 0;
    let mut stopped = 0;
    for seed in 1..=N_SEEDS {
        let c = count_hazard_events(
            chain_with_toggles(hh.member, &HazardToggles::all_inert(), false),
            build_tpaw(&hh),
            &hh,
            INITIAL_BALANCE,
            seed,
        );
        care += c.care_expense;
        income_mod += c.income_modified;
        stopped += c.income_stopped;
    }
    assert_eq!(
        (care, income_mod, stopped),
        (0, 0, 0),
        "all-inert chain must emit zero disability (care/income-mod) + zero \
         unemployment (income-stopped) events across {N_SEEDS} seeds; got \
         care={care} income_mod={income_mod} stopped={stopped}"
    );
}

#[test]
fn p0_unemployment_does_not_perturb_death_draws() {
    // The sharp no-perturbation guard (ADR 0052): activating unemployment
    // (forced separations — which DO change the score, see P1) must NOT shift
    // any mortality death month. Uses the high-hazard table so deaths actually
    // occur (non-vacuous: an all-survive vs all-survive check would be empty).
    let hh = default_household();
    let (_, inert_paths) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), true),
        build_tpaw(&hh),
        &hh,
    );
    let (_, forced_paths) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::unemployment_only(), true),
        build_tpaw(&hh),
        &hh,
    );
    let inert_lifespans: Vec<u32> = inert_paths
        .iter()
        .map(|(_, ps)| ps.lifespan_months)
        .collect();
    let forced_lifespans: Vec<u32> = forced_paths
        .iter()
        .map(|(_, ps)| ps.lifespan_months)
        .collect();
    let deaths = inert_lifespans
        .iter()
        .filter(|&&m| m < HORIZON as u32)
        .count();
    assert!(
        deaths > 0,
        "high-hazard table must kill at least one member (non-vacuous); got {deaths}"
    );
    assert_eq!(
        inert_lifespans, forced_lifespans,
        "unemployment activity must NOT perturb mortality death months \
         (ADR 0052 independent-substream property)"
    );
}

// ============================================================================
// P1 — signed, attributable per-hazard move (TPAW + SPAW)
// ============================================================================

/// P1 unemployment: a FORCED separation (absolute pin 1.0) lowers the MEDIAN
/// terminal wealth (bequest) vs the all-inert baseline, with the market path
/// held identical across both arms. Under TPAW AND SPAW (strategy-agnostic).
///
/// BITES: the pin is the ONLY difference between arms (same market, same
/// mortality draws). If the separation didn't stop income, the income would
/// still accumulate and the median bequest wouldn't move. Empirically the
/// median falls from ~$1.46M (inert) to ~$0.32M (forced) — a self-employed
/// earner's income → $0 on the gap.
fn assert_p1_unemployment_lowers_median_bequest<
    St: sim::strategy::Strategy + Sync,
    Mk: Fn() -> St,
>(
    make: Mk,
    label: &str,
) {
    let hh = default_household();
    let (_, inert) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), false),
        make(),
        &hh,
    );
    let (_, forced) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::unemployment_only(), false),
        make(),
        &hh,
    );
    let inert_med = median_terminal_wealth(&inert);
    let forced_med = median_terminal_wealth(&forced);
    assert!(
        forced_med < inert_med,
        "{label}: forced unemployment must LOWER median bequest (income loss). \
         inert_median={inert_med:.2}, forced_median={forced_med:.2}"
    );
}

#[test]
fn p1_unemployment_lowers_median_bequest_tpaw() {
    let hh = default_household();
    assert_p1_unemployment_lowers_median_bequest(|| build_tpaw(&hh), "TPAW");
}

#[test]
fn p1_unemployment_lowers_median_bequest_spaw() {
    let hh = default_household();
    assert_p1_unemployment_lowers_median_bequest(|| build_spaw(&hh), "SPAW");
}

/// P1 unemployment non-vacuity guard: the forced-separation arm must actually
/// emit `RecurringIncomeStopped` events (else the median move could be an
/// artifact). Confirms the pin fires.
#[test]
fn p1_unemployment_actually_separates() {
    let hh = default_household();
    let c = count_hazard_events(
        chain_with_toggles(hh.member, &HazardToggles::unemployment_only(), false),
        build_tpaw(&hh),
        &hh,
        INITIAL_BALANCE,
        7,
    );
    assert!(
        c.income_stopped > 0,
        "forced unemployment must emit RecurringIncomeStopped (else the P1 \
         median move is vacuous); got {}",
        c.income_stopped
    );
}

/// P1 disability: a forced-onset disability raises the essential-CVaR (`ess_es`)
/// vs the all-inert baseline, because the disability care expense (`Essential`)
/// plus the income reduction push the realized essential withdrawal below the
/// household's essential target. Uses the income-dependent RETIRED fixture (base
/// essential the household must fund from a modest portfolio). Under TPAW AND
/// SPAW.
///
/// BITES: in the inert arm the household funds its essentials from salary +
/// portfolio (`ess_es == 0`); disability's care expense + income loss is exactly
/// what creates the shortfall. Assert the direction, not a table-specific amount.
fn assert_p1_disability_raises_essential_cvar<
    St: sim::strategy::Strategy + Sync,
    Mk: Fn(&SalariedHousehold) -> St,
>(
    make: Mk,
    label: &str,
) {
    // Salary covers the baseline essential expense. A small buffer makes even
    // a short disability episode observable without depending on a licensed
    // duration table producing long episodes. Both arms use the same buffer.
    const BALANCE: f64 = 1_000.0;
    let hh = essential_household();
    let (inert, _) = run_policy_with_balance(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), false),
        make(&hh),
        &hh,
        BALANCE,
    );
    let (disabled, _) = run_policy_with_balance(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        make(&hh),
        &hh,
        BALANCE,
    );
    assert_eq!(
        inert.ess_es, 0.0,
        "{label}: the inert household funds its essentials (ess_es must be 0 \
         baseline so the disability rise is attributable); got {}",
        inert.ess_es
    );
    assert!(
        disabled.ess_es > inert.ess_es,
        "{label}: forced disability must RAISE essential-CVaR (care expense + \
         income loss → unfunded essentials). inert ess_es={}, disabled ess_es={}",
        inert.ess_es,
        disabled.ess_es
    );
}

#[test]
fn p1_disability_raises_essential_cvar_tpaw() {
    assert_p1_disability_raises_essential_cvar(
        |hh| build_tpaw_retired(hh, BASE_ESSENTIAL as f64),
        "TPAW",
    );
}

#[test]
fn p1_disability_raises_essential_cvar_spaw() {
    assert_p1_disability_raises_essential_cvar(
        |hh| build_spaw_retired(hh, BASE_ESSENTIAL as f64),
        "SPAW",
    );
}

/// A month's events come after its spending, so the care a disability's
/// onset creates is due from the next month: a household rich enough to fund
/// every essential leaves none unpaid, the onset month included. It used to
/// count the onset month's care as unpaid: the month was decided, and paid,
/// before it.
#[test]
fn p1_disability_care_is_due_from_the_month_after_onset() {
    let hh = essential_household();
    let (disabled, paths) = run_policy_with_balance(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        build_tpaw_retired(&hh, BASE_ESSENTIAL as f64),
        &hh,
        10_000_000.0,
    );
    let onsets: usize = (1..=N_SEEDS)
        .map(|seed| {
            count_hazard_events(
                chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
                build_tpaw_retired(&hh, BASE_ESSENTIAL as f64),
                &hh,
                10_000_000.0,
                seed,
            )
            .care_expense
        })
        .sum();
    assert!(onsets > 0, "a disability onsets on some seed");
    let unpaid: Vec<_> = paths
        .iter()
        .filter(|(_, p)| p.essential_shortfall > 0.0)
        .map(|(seed, p)| (*seed, p.essential_shortfall))
        .collect();
    assert!(
        unpaid.is_empty() && disabled.ess_es == 0.0,
        "every essential is paid when it is due: {unpaid:?}"
    );
}

/// P1 disability — the INCOME-LOSS conjunct (the bead's "median bequest down
/// (income loss)"), asserted as a PAIRED per-seed monotonicity rather than a
/// median move. `incidence_multiplier: 1000.0` clamps to the SSA empirical
/// annual bound, so onset fires on only ~6.25% of seeds (8/128) — a median is
/// provably insensitive. The truer statement of attribution is: holding the
/// market path + mortality draws identical, disability (income reduction + care
/// expense, both monotone wealth-reducers) can NEVER raise terminal wealth, and
/// it strictly lowers it on the onset seeds. Accumulation regime (income
/// accumulates into wealth so the income loss reaches the bequest ledger).
/// Under TPAW AND SPAW.
///
/// BITES: the strictly-less seeds are EXACTLY the onset seeds (verified:
/// `[2,6,14,50,52,87,94,98]` — the wealth-drop set equals the care/income-mod
/// event set). Neutralize disability's income/expense effect and those seeds
/// stop dropping → `∃ strictly-less` fails → the test fails. The
/// `strictly_greater == 0` half is a real bug detector: a wealth-RAISING
/// disability onset would be a seam defect, surfaced not masked.
fn assert_p1_disability_income_loss_monotone<St: sim::strategy::Strategy + Sync, Mk: Fn() -> St>(
    make: Mk,
    label: &str,
) {
    let hh = default_household();
    let (_, inert) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), false),
        make(),
        &hh,
    );
    let (_, disabled) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        make(),
        &hh,
    );
    let delta = paired_delta(&inert, &disabled, |ps| ps.terminal_wealth);
    // Monotone: disability can NEVER raise terminal wealth (income loss + care
    // expense only subtract). Any strictly-greater seed is a real bug.
    assert!(
        delta.strictly_greater.is_empty(),
        "{label}: disability raised terminal wealth on some seed(s) — a monotone \
         wealth-reducer must never do this (BUG, not noise): {:?}",
        delta.strictly_greater
    );
    // Non-vacuity: onset fired on ≥1 seed and actually reduced the bequest, so
    // the income-loss channel genuinely reaches the score through the joint chain.
    assert!(
        !delta.strictly_less.is_empty(),
        "{label}: disability income loss must reach the bequest on at least one \
         seed (else the income-loss channel is dead on this fixture — a seam \
         finding, not a pass). strictly_less is empty; equal={}",
        delta.equal
    );
}

#[test]
fn p1_disability_income_loss_lowers_bequest_tpaw() {
    let hh = default_household();
    assert_p1_disability_income_loss_monotone(|| build_tpaw(&hh), "TPAW");
}

#[test]
fn p1_disability_income_loss_lowers_bequest_spaw() {
    let hh = default_household();
    assert_p1_disability_income_loss_monotone(|| build_spaw(&hh), "SPAW");
}

/// P1 disability non-vacuity guard: the forced-onset arm must actually emit the
/// disability care expense (`RecurringExpenseStarted`) and income modification
/// across the scored seeds — else the `ess_es` rise could be spurious. (Onset is
/// probabilistic even at incidence 1000.0, so we scan seeds and require at least
/// one onsets.)
#[test]
fn p1_disability_actually_onsets() {
    let hh = essential_household();
    let mut total_care = 0;
    let mut total_income_mod = 0;
    for seed in 1..=N_SEEDS {
        let c = count_hazard_events(
            chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
            build_tpaw_retired(&hh, BASE_ESSENTIAL as f64),
            &hh,
            400_000.0,
            seed,
        );
        total_care += c.care_expense;
        total_income_mod += c.income_modified;
    }
    assert!(
        total_care > 0 && total_income_mod > 0,
        "forced disability must onset across {N_SEEDS} seeds (care expense + \
         income mod) for the essential-CVaR rise to be attributable; got \
         care={total_care} income_mod={total_income_mod}"
    );
}

/// P1 FX — WIRING SMOKE TEST, not the P1-FX signed-delta assertion. This only
/// proves the `SYNTH_CADUSD` leg is plumbed through the FULL joint chain: a
/// non-parity level reaches the realized market log distinct from the parity
/// baseline, with the chain otherwise identical.
///
/// It deliberately does NOT assert a score delta: `scoring` is tax-blind by
/// design — `PolicyScore` has no tax field, and the FX→score channel (the
/// income-entry USD↔CAD conversion + FTC) lands ONLY through the tax-settlement
/// rewriter, which is cli-test-local. The signed P1-FX property — debit ==
/// report under non-parity FX, with the FX delta confined to tax/FTC — is
/// asserted end-to-end by
/// `cli/src/bin/finplan/score.rs::full_path_debit_equals_report_under_non_parity_fx`.
/// That delegation is architecturally correct (reuse, do NOT duplicate); this
/// test is the joint-chain wiring half only.
#[test]
fn p1_fx_leg_flows_through_joint_chain() {
    use domain::symbol::Symbol;
    use rust_decimal::prelude::ToPrimitive;
    let hh = cad_income_household(40, domain::sex::Sex::Male);

    let observe_fx = |fx_active: bool| -> Option<f64> {
        let toggles = if fx_active {
            HazardToggles::fx_only()
        } else {
            HazardToggles::all_inert()
        };
        let chain = chain_with_toggles(hh.member, &toggles, false);
        let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
            chain,
            build_tpaw(&hh),
            horizon_turns(),
            sim::PortfolioState::new(INITIAL_BALANCE, 0.6),
        );
        let result = runner.run_path(&hh.log, 7);
        // Read the realized SYNTH_CADUSD leg out of the market log.
        let mstate = market::MarketState::from_log(&result.log);
        mstate
            .projection
            .latest(&Symbol::new("SYNTH_CADUSD"))
            .and_then(|l| l.value().to_f64())
    };

    let parity = observe_fx(false).expect("SYNTH_CADUSD present in parity arm log");
    let non_parity = observe_fx(true).expect("SYNTH_CADUSD present in non-parity arm log");
    // The non-parity level must differ from parity — proving the FX leg is
    // genuinely driven by the configured series through the joint chain, not
    // pinned to a constant.
    assert!(
        (parity - non_parity).abs() > 1e-6,
        "FX leg must carry the non-parity level distinct from parity through the \
         joint chain: parity={parity}, non_parity={non_parity} (expected \
         non_parity≈{NON_PARITY_FX})"
    );
}

// ============================================================================
// P2 — fire-order + sole death emitter, JOINT, SALARIED
// ============================================================================

/// P2: with a salaried member, disability + unemployment forced, and the
/// high-hazard mortality table, on a seed where ALL FOUR samplers fire (seed 2),
/// assert (a) the per-turn emission order is the FULL
/// market → disability → unemployment → mortality, INCLUDING the
/// disability-before-unemployment middle boundary, and (b) `MortalitySampler` is
/// the SOLE `MemberDeceased` emitter. This is the NEW coverage the existing
/// joint test lacks (its member has `tracked_member_count() == 0`, so the income
/// hazards never fire).
///
/// Ordering is keyed on the emitting sampler's id (the actor), not the event
/// variant — both income samplers share variants (`RecurringIncomeStarted`:
/// disability CPP-D + unemployment EI; etc.), so the actor is the unambiguous
/// phase discriminator and gives a COMPLETE order check (market < disability <
/// unemployment < mortality), not just the outer market-first / mortality-last
/// boundaries.
#[test]
fn p2_fire_order_and_sole_death_emitter_joint_salaried() {
    use sim::SamplerChain;
    let hh = default_household();
    let chain = chain_with_toggles(
        hh.member,
        &HazardToggles::disability_and_unemployment(),
        true,
    );

    let household = sim::HouseholdSnapshot::from_log(&hh.log).unwrap();
    let portfolio = sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32);
    let mk = market::MarketState::empty();
    let cf = cashflow::CashflowState::empty();
    let pr = preference::PreferenceSnapshot::default();
    let tax = sim::TaxState::default();
    let horizon = domain::time::TimeRange::new(ts(2026, 1), HORIZON as u32);
    let view = sim::SimView::new(
        &hh.log, &portfolio, &mk, &cf, &pr, &household, &tax, &horizon,
    );

    let seed = 2u64; // verified: disability + unemployment + death all fire here.
    let mut state = chain.init_path(&view, seed);
    let mut counter = 0u64;

    // Phase of an event by its emitting sampler id (the hard fire-order). A
    // non-`Sampler` actor would be unexpected in this chain → panic.
    let phase_of = |actor_dbg: &str, variant: &str, t: &domain::time::Timestamp| -> u8 {
        if actor_dbg.contains("hazard-pipeline-market") {
            4
        } else if actor_dbg.contains("hazard-pipeline-disability") {
            1
        } else if actor_dbg.contains("hazard-pipeline-unemployment") {
            2
        } else if actor_dbg.contains("hazard-pipeline-mortality") {
            3
        } else {
            panic!("unexpected emitter {actor_dbg} for {variant} (turn {t:?})")
        }
    };

    let mut saw_disability = false;
    let mut saw_unemployment = false;
    let mut saw_death = false;
    let mut death_emitters = std::collections::BTreeSet::new();

    for t in horizon_turns().iter() {
        // A month opens with the market's opening level alone; once it is
        // decided, it draws the household's events (the hard fire-order
        // below), then the market's row.
        let opened = chain.opening(&view, &mut state, *t, seed, &mut counter);
        assert!(
            opened
                .iter()
                .all(|e| format!("{:?}", e.actor).contains("hazard-pipeline-market")),
            "only the market's opening level is known before the month is decided \
             (turn {t:?})"
        );
        let evs = chain.fire(&view, &mut state, *t, seed, &mut counter);
        // Per-turn phases of the draws must be NON-DECREASING:
        // disability(1) → unemployment(2) → mortality(3) → market(4). This
        // single check enforces the full order incl. the disability→unemployment
        // middle boundary (a disability event after an unemployment event in the
        // same turn would drop the phase from 2 back to 1 and trip the assert).
        let mut prev_phase = 0u8;
        for e in evs.iter() {
            let actor_dbg = format!("{:?}", e.actor);
            let phase = phase_of(&actor_dbg, &e.variant, t);
            assert!(
                phase >= prev_phase,
                "fire-order violation in turn {t:?}: {} (phase {phase}) emitted \
                 after a phase-{prev_phase} event — order must be disability → \
                 unemployment → mortality → market",
                e.variant
            );
            prev_phase = phase;
            match phase {
                1 => saw_disability = true,
                2 => saw_unemployment = true,
                3 => {
                    saw_death = true;
                    assert_eq!(
                        e.variant,
                        plan::codec::household::MEMBER_DECEASED_VARIANT,
                        "the mortality sampler must only emit MemberDeceased in \
                         this chain; got {} (turn {t:?})",
                        e.variant
                    );
                    death_emitters.insert(actor_dbg);
                }
                _ => {}
            }
        }
    }

    // Non-vacuity: all three hazard classes actually fired on this salaried path.
    assert!(
        saw_disability,
        "P2 must exercise a disability emission (seed {seed})"
    );
    assert!(
        saw_unemployment,
        "P2 must exercise an unemployment separation (seed {seed})"
    );
    assert!(
        saw_death,
        "P2 must exercise a MemberDeceased (high-hazard, seed {seed})"
    );
    // Sole emitter: every MemberDeceased came from the mortality sampler.
    assert_eq!(
        death_emitters.len(),
        1,
        "MemberDeceased must have exactly one emitter; got {death_emitters:?}"
    );
    let emitter = death_emitters.iter().next().unwrap();
    assert!(
        emitter.contains("hazard-pipeline-mortality"),
        "MortalitySampler must be the SOLE MemberDeceased emitter (ADR 0059/0052); \
         got {emitter}"
    );
}

// ============================================================================
// P3 — seam integrity end-to-end, no double-count (EXACT)
// ============================================================================

/// P3: under ZERO market returns + a fixed test-double withdrawal, terminal
/// wealth must equal `INITIAL + Σincome − Σwithdrawal` EXACTLY — now through the
/// FULL joint chain with a live income hazard (forced unemployment) reducing
/// `Σincome`. Income lands in wealth through exactly one channel
/// (`AccountFold.income`, fed live); a double-count would miss by a full
/// `Σincome`, a phantom tax would lower it.
///
/// BITES: a double-count is ~$1.2M off (the unimpaired income); the forced
/// separation cuts `Σincome` well below $1.2M, so the identity also confirms the
/// hazard genuinely reduced realized income (vacuous only if income were
/// unchanged, which the separation rules out).
#[test]
fn p3_no_double_count_through_full_chain() {
    use cashflow::{CategoryFacet, Direction, RealizedCashflow, YearMonth, schedule_from_log};
    use rust_decimal::prelude::ToPrimitive;

    let hh = default_household();
    let monthly_withdrawal = 1_500.0;

    // Forced unemployment reduces income; zero returns make wealth pure cashflow
    // arithmetic. The test double reads income via the shared live accessor.
    let chain = chain_with_toggles(hh.member, &HazardToggles::unemployment_only(), false);
    let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
        chain,
        StaticWithdrawalStrategy::new(monthly_withdrawal),
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let seed = 7u64;
    let result = runner.run_path(&hh.log, seed);
    let terminal_wealth = result.portfolio_state.total_balance();

    // Σwithdrawal from the materialized log.
    let total_withdrawn: f64 = result
        .log
        .iter()
        .filter_map(|env| {
            if !env.variant.starts_with("Action::Withdrawal") {
                return None;
            }
            match sim::action::codec::decode(env) {
                Ok(sim::action::Action::Withdrawal(wd)) => wd.total().amount().to_f64(),
                _ => None,
            }
        })
        .sum();

    // Σincome (the REDUCED income, post-separation) re-derived from the realized
    // schedule the same way the live accessor reads it (net income, no FX).
    let schedule = schedule_from_log(
        &result.log,
        domain::time::Date::from_ymd(2077, 1, 1).unwrap(),
    );
    let origin = YearMonth::new(2026, 1).unwrap();
    let gross_income: f64 = (0..HORIZON)
        .map(|m| {
            let ym = origin.add_months(m);
            schedule
                .flows_at(ym)
                .iter()
                .filter(|f: &&RealizedCashflow| {
                    f.member == hh.member
                        && f.direction == Direction::In
                        && f.facets.category != CategoryFacet::FutureSavings
                })
                .map(|f| f.amount.to_f64_lossy())
                .sum::<f64>()
        })
        .sum();

    let expected = INITIAL_BALANCE + gross_income - total_withdrawn;
    assert!(
        (terminal_wealth - expected).abs() < 1.0,
        "income must be credited ONCE and no phantom tax debited through the full \
         chain: terminal={terminal_wealth:.4}, expected={expected:.4} \
         (gross_income={gross_income:.4}, withdrawn={total_withdrawn:.4})"
    );

    // Non-vacuity: the forced separation genuinely cut income below the
    // unimpaired $10k/mo × 120 = $1.2M, so the identity is exercising a live
    // hazard, not a hazard-free log.
    assert!(
        gross_income < 1_200_000.0 && gross_income > 0.0,
        "forced unemployment must reduce realized income below the unimpaired \
         $1.2M (else P3 is vacuous on the hazard); got {gross_income:.2}"
    );
}
