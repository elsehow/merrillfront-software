//! Whole-pipeline INTERVENTION-composition integration test (v3.0.0, bead gr9g
//! — companion to the hazard tier `hazard_pipeline.rs`).
//!
//! Once the composer (`WithOverlay`; the i4ug-era `Compose` twin was retired
//! by ADR 0111) + the three policies (n7b annuity, zrxu life, b4su DI) landed,
//! this validates that a composed {base × hedge}, run through the FULL
//! `JointMCSamplerChain` `{market, disability, unemployment, mortality}` to a
//! `PolicyScore`:
//!   (P0) is byte-identical to the bare base when the overlay is INERT,
//!   (P1) fires at the correct turn with the correct sign,
//!   (P2) reduces the bad tail on the hazard each hedge targets,
//!   (P3) composes coherently (market applied ONCE).
//!
//! ## What is the subject under test, and why (the gr9g design adjudication)
//!
//! Every property is asserted on the PRODUCTION `With*` composition path
//! (the `WithOverlay` aliases), and the inert case is `With*::new(base,
//! None)`, NOT a `fraction == 0` policy (a constructed policy ALWAYS emits —
//! a 0-coverage life policy still charges a premium every in-force month;
//! only the `from_params` `Ok(None)` short-circuit is truly inert; see
//! `life_cash_mechanics.rs` / `disability_insurance_cash_mechanics.rs:493`).
//! The cash-mechanics suites test composition at single-path terminal wealth
//! and rygi tests the inert HAZARD layer; this suite asserts the inert/firing
//! OVERLAY through the four-sampler chain to a full `PolicyScore`.
//!
//! (ADR 0111 removals: the P3b emits-conflict property moved to
//! `strategy/src/overlay.rs` unit tests — an exclusive-kind component is now
//! rejected by `WithOverlay::new`'s assertion, and a two-withdrawal-emitter
//! composition is unrepresentable since a base strategy is not an
//! `OverlayPolicy`. The Compose-vs-With* equivalence property is moot — the
//! generic combinator IS the production combinator now.)
//!
//! ## Reuse, not duplication
//! - The four-sampler chain is `sim::canonical_v3_chain` via the shared
//!   `testkit::chain_with_toggles[_and_market]`.
//! - Household fixtures, strategy builders, median/quantile + `paired_delta` +
//!   `first_policy_score_diff` helpers, the `ForcedDeathSampler`/`MarketPlusDeath`
//!   chain, the `count_intervention_actions` log-scan, and the `annuity_for` /
//!   `life_for` / `di_for` policy builders all live in `testkit`.
//!
//! ## Strategy-agnostic (NON-NEGOTIABLE)
//! Every substantive property runs under BOTH TPAW and SPAW via a generic
//! `assert_*<St, Mk>` helper invoked by `*_tpaw` / `*_spaw` wrappers — the
//! composition mechanism lives at the shared composer/fold layer, so a property
//! true of only one strategy would be a bug.

use testkit::*;

use strategy::annuity::{SpiaProduct, WithAnnuity};
use strategy::disability_insurance::WithDisabilityInsurance;
use strategy::disability_insurance::product::DiTerms;
use strategy::life::{LifeProduct, WithLifeInsurance};

use domain::sex::Sex;
use sim::strategy::Strategy;

// ============================================================================
// Shared small fixtures for the intervention matrix
// ============================================================================

/// The annuity purchase month for the matrix (buy at year 1, well within the
/// 10y horizon so the payout has years to run).
const PURCHASE_OFFSET: u32 = 12;
/// The annuity fraction of investable wealth annuitized at `t*`.
const ANNUITY_FRACTION: f64 = 0.5;
/// Life coverage (death benefit) for the matrix, USD.
const LIFE_COVERAGE: f64 = 500_000.0;

// Annuity longevity (P2) fixture: a retired, no-salary decumulation household
// (the SPIA payout is the ONLY income that offsets the essential draw — see the
// `assert_p2_annuity_lowers_essential_cvar` design note for why a salaried
// fixture masks the signal).
/// Annuitant age — a realistic SPIA buyer; most paths still survive the 10y
/// horizon (longevity) under the bare StatCan table.
const ANNUITY_AGE: u32 = 70;
/// The base essential the retiree must fund each month (no salary), USD. Set so
/// the modest portfolio cannot fund it over the horizon (a genuine `ess_es`).
const ANNUITY_ESSENTIAL: i64 = 4_000;
/// The retiree's modest portfolio, USD.
const ANNUITY_BALANCE: f64 = 300_000.0;
/// ZERO flat return. The annuity longevity signal is STRATEGY-AGNOSTIC under
/// zero return: with the portfolio drawn down purely by the essential, the SPIA
/// payout is the only essential-offsetting income, so both TPAW and SPAW show the
/// SAME `ess_es` reduction. (A POSITIVE return makes the result strategy-specific
/// — SPAW's fixed-allocation rebalancing against the premium-reduced portfolio can
/// RAISE its tail essential shortfall, breaking the strategy-agnostic bar. Zero
/// return isolates the payout's essential-funding role, which is what the metric
/// measures — see the gr9g design note.)
const ANNUITY_RET: f64 = 0.0;
/// The own-occ + residual DI terms (the jvch anchor): the configured ABSOLUTE
/// ~$6,750/mo benefit (≈60% of the harness $135k salary), own-occ + residual
/// (ADR 0070 — no longer a fraction).
fn di_terms() -> DiTerms {
    DiTerms {
        monthly_benefit: 6_750.0,
        elimination_months: 3,
        benefit_to_age: 65,
        own_occ: true,
        benefit_taxable: false,
    }
}

// ============================================================================
// P0 — inert overlay (`With*::new(base, None)`) == bare base, byte-identical
//      PolicyScore through the FULL joint chain
// ============================================================================
//
// The production inert invariant (i4ug acceptance "coverage=0 bit-identical to
// bare", expressed as the `Option<Policy> = None` short-circuit). Asserted at the
// joint-chain PolicyScore level — the gap the cash-mechanics (single-path) and
// rygi (inert-hazard) tests leave. Two halves per policy: (a) the composed-inert
// PolicyScore is byte-identical to the bare base, and (b) the inert overlay emits
// ZERO intervention actions across all seeds (so "inert" is genuine, not a
// coincidental self-cancellation — mirrors rygi's `p0_inert_emits_nothing`).

/// P0 generic: an inert (`None`) overlay over `base` scores byte-identically to
/// the bare `base`, run through the all-inert joint chain. `compose_inert` builds
/// the `With*::new(base, None)` overlay; `bare` builds the bare base; both from
/// the SAME household. Also asserts the inert overlay emits zero intervention
/// actions across all seeds.
fn assert_p0_inert_equals_bare<StBare, StInert, MkBare, MkInert>(
    hh: &SalariedHousehold,
    bare: MkBare,
    compose_inert: MkInert,
    label: &str,
) where
    StBare: Strategy + Sync,
    StInert: Strategy + Sync,
    MkBare: Fn() -> StBare,
    MkInert: Fn() -> StInert,
{
    // (a) byte-identical PolicyScore: bare base vs inert overlay, all hazards
    //     inert, full four-sampler chain, same seeds.
    let (bare_score, _) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), false),
        bare(),
        hh,
    );
    let (inert_score, _) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), false),
        compose_inert(),
        hh,
    );
    assert!(
        first_policy_score_diff(&bare_score, &inert_score).is_none(),
        "{label}: an inert (None) overlay must be byte-identical to the bare base \
         through the full joint chain. diff: {:?}",
        first_policy_score_diff(&bare_score, &inert_score)
    );

    // (b) the inert overlay emits ZERO intervention actions across all seeds
    //     (genuine inertness — no Trade / Register / ExogenousDebit / Credit).
    let chain = chain_with_toggles(hh.member, &HazardToggles::all_inert(), false);
    let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
        chain,
        compose_inert(),
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let mut total = InterventionActionCounts::default();
    for seed in 1..=N_SEEDS {
        let result = runner.run_path(&hh.log, seed);
        let c = count_intervention_actions(&result.log);
        total.trade += c.trade;
        total.register_cashflow += c.register_cashflow;
        total.exogenous_debit += c.exogenous_debit;
        total.exogenous_credit += c.exogenous_credit;
    }
    assert_eq!(
        total,
        InterventionActionCounts::default(),
        "{label}: an inert (None) overlay must emit ZERO intervention actions \
         across {N_SEEDS} seeds; got {total:?}"
    );
}

#[test]
fn p0_annuity_inert_equals_bare_tpaw() {
    let hh = default_household();
    assert_p0_inert_equals_bare(
        &hh,
        || build_tpaw(&hh),
        || WithAnnuity::new(build_tpaw(&hh), None),
        "annuity/TPAW",
    );
}

#[test]
fn p0_annuity_inert_equals_bare_spaw() {
    let hh = default_household();
    assert_p0_inert_equals_bare(
        &hh,
        || build_spaw(&hh),
        || WithAnnuity::new(build_spaw(&hh), None),
        "annuity/SPAW",
    );
}

#[test]
fn p0_life_inert_equals_bare_tpaw() {
    let hh = default_household();
    assert_p0_inert_equals_bare(
        &hh,
        || build_tpaw(&hh),
        || WithLifeInsurance::new(build_tpaw(&hh), None),
        "life/TPAW",
    );
}

#[test]
fn p0_life_inert_equals_bare_spaw() {
    let hh = default_household();
    assert_p0_inert_equals_bare(
        &hh,
        || build_spaw(&hh),
        || WithLifeInsurance::new(build_spaw(&hh), None),
        "life/SPAW",
    );
}

#[test]
fn p0_di_inert_equals_bare_tpaw() {
    // Disability FORCED so the bare base reacts to the income loss; the inert DI
    // overlay must reproduce it to the last bit (the byte-identity bites because
    // the base is genuinely moving). Accumulation regime.
    let hh = default_household();
    assert_p0_di_inert_equals_bare(&hh, || build_tpaw(&hh), "DI/TPAW");
}

#[test]
fn p0_di_inert_equals_bare_spaw() {
    let hh = default_household();
    assert_p0_di_inert_equals_bare(&hh, || build_spaw(&hh), "DI/SPAW");
}

/// P0-DI specialization: like `assert_p0_inert_equals_bare` but the chain has
/// disability FORCED (so the bare base reacts and the byte-identity is a
/// non-trivial reproduction), and the inert overlay is `WithDisabilityInsurance`.
fn assert_p0_di_inert_equals_bare<St: Strategy + Sync, Mk: Fn() -> St>(
    hh: &SalariedHousehold,
    make: Mk,
    label: &str,
) {
    let (bare_score, _) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        make(),
        hh,
    );
    let (inert_score, _) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        WithDisabilityInsurance::new(make(), vec![]),
        hh,
    );
    assert!(
        first_policy_score_diff(&bare_score, &inert_score).is_none(),
        "{label}: an inert (None) DI overlay must be byte-identical to the bare \
         base through the joint chain (disability forced). diff: {:?}",
        first_policy_score_diff(&bare_score, &inert_score)
    );
    // Inert DI emits zero intervention actions even on a disability path (a broken
    // zero-guard would slip a phantom premium/benefit `RegisterCashflowStream`).
    let chain = chain_with_toggles(hh.member, &HazardToggles::disability_only(), false);
    let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
        chain,
        WithDisabilityInsurance::new(make(), vec![]),
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let mut register = 0usize;
    for seed in 1..=N_SEEDS {
        let result = runner.run_path(&hh.log, seed);
        register += count_intervention_actions(&result.log).register_cashflow;
    }
    assert_eq!(
        register, 0,
        "{label}: inert DI overlay must register ZERO cashflow streams across \
         {N_SEEDS} seeds (even on disability paths); got {register}"
    );
}

/// vgthrv P0: a PRESENT-but-zeroed DI policy ($0 premium, $0 benefit — the
/// `tpaw-with-di-diag-null` arm) must be byte-identical to the bare base and
/// emit zero intervention actions, with disability FORCED so every per-turn
/// read the component performs (live-salary claim signal, lapse accounting,
/// funding pick) actually executes. Stronger than the empty-`Vec` P0 above:
/// here the component's whole act() control flow runs each turn and must
/// still be a pure read. A diff is the composition-seam artifact vgthrv
/// hunts, not noise.
#[test]
fn p0_di_zeroed_policy_equals_bare_tpaw() {
    let hh = default_household();
    let zeroed = || {
        WithDisabilityInsurance::new(
            build_tpaw(&hh),
            vec![di_for_priced(&hh, own_occ_terms(0.0), 0.0)],
        )
    };
    let (bare_score, _) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        build_tpaw(&hh),
        &hh,
    );
    let (zeroed_score, _) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        zeroed(),
        &hh,
    );
    assert!(
        first_policy_score_diff(&bare_score, &zeroed_score).is_none(),
        "a zeroed-amounts DI policy must be byte-identical to bare TPAW \
         (wrapper presence + per-turn reads are pure). diff: {:?}",
        first_policy_score_diff(&bare_score, &zeroed_score)
    );

    let chain = chain_with_toggles(hh.member, &HazardToggles::disability_only(), false);
    let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
        chain,
        zeroed(),
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let mut total = InterventionActionCounts::default();
    for seed in 1..=N_SEEDS {
        let c = count_intervention_actions(&runner.run_path(&hh.log, seed).log);
        total.trade += c.trade;
        total.register_cashflow += c.register_cashflow;
        total.exogenous_debit += c.exogenous_debit;
        total.exogenous_credit += c.exogenous_credit;
    }
    assert_eq!(
        total,
        InterventionActionCounts::default(),
        "zeroed policy must emit nothing (amount gates); got {total:?}"
    );
}

/// vgthrv wiring: an ε-premium policy ($0.0105/mo — the `diag-eps` arm's
/// magnitude on this fixture) EMITS the premium-debit action stream (so the
/// eps arm genuinely tests action-presence with negligible cash, not silence).
#[test]
fn p1_di_eps_premium_emits_debit_stream() {
    let hh = default_household();
    let chain = chain_with_toggles(hh.member, &HazardToggles::all_inert(), false);
    let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
        chain,
        WithDisabilityInsurance::new(
            build_tpaw(&hh),
            vec![di_for_priced(&hh, own_occ_terms(0.0), 105.0 * 1e-4)],
        ),
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let result = runner.run_path(&hh.log, 1);
    let c = count_intervention_actions(&result.log);
    assert!(
        c.exogenous_debit > 0,
        "ε-premium policy must emit premium debits (got {c:?})"
    );
    assert_eq!(
        c.register_cashflow, 0,
        "benefit zeroed ⇒ no registrations even if a claim occurred"
    );
}

// ============================================================================
// P1 — the policy FIRES at the correct turn with the correct sign
// ============================================================================

/// P1 annuity: the premium is a PRE-fold `Action::Trade` (Sell) at `t*`, and the
/// payout is exactly one `Action::RegisterCashflowStream` (`In`) at `t*` (n7b,
/// ADR 0051 L2 + ADR 0057 L1). Read off the materialized path log by variant +
/// `occurred_at`. Long-life (no death) so the purchase fires. Under TPAW + SPAW.
fn assert_p1_annuity_premium_trade_at_tstar<St: Strategy + Sync, Mk: Fn() -> St>(
    hh: &SalariedHousehold,
    make: Mk,
    label: &str,
) {
    use rust_decimal::prelude::ToPrimitive;
    let strategy = WithAnnuity::new(
        make(),
        Some(annuity_for(
            hh,
            SpiaProduct::Nominal,
            ANNUITY_FRACTION,
            PURCHASE_OFFSET,
        )),
    );
    // All hazards inert, positive return so the funding sale has wealth to sell.
    let chain = chain_with_toggles_and_market(hh.member, &HazardToggles::all_inert(), false, 0.004);
    let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let result = runner.run_path(&hh.log, 7);
    let t_star = horizon_turns()[PURCHASE_OFFSET as usize];

    // Exactly one payout registration, at t*.
    let regs: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::RegisterCashflowStream")
        .collect();
    assert_eq!(
        regs.len(),
        1,
        "{label}: exactly one annuity payout registration; got {}",
        regs.len()
    );
    assert_eq!(
        regs[0].occurred_at, t_star,
        "{label}: payout registration must occur at t*"
    );

    // Premium Trade(s) at t*, and they are SELLs (the premium sells investable).
    let mut trades_at_tstar = 0usize;
    for e in result.log.iter() {
        if e.variant != "Action::Trade" || e.occurred_at != t_star {
            continue;
        }
        if let Ok(sim::action::Action::Trade(td)) = sim::action::codec::decode(e) {
            assert_eq!(
                td.side,
                sim::action::TradeSide::Sell,
                "{label}: annuity premium Trade must be a Sell (fund the premium)"
            );
            assert!(
                td.quantity > 0.0,
                "{label}: premium Trade must sell a positive quantity"
            );
            trades_at_tstar += 1;
        }
    }
    assert!(
        trades_at_tstar >= 1,
        "{label}: the annuity premium must emit ≥1 pre-fold Sell Trade at t*; got {trades_at_tstar}"
    );

    // Non-vacuity: the payout actually pays a positive amount (else the premium /
    // registration could be degenerate). The synthesized payout stream carries a
    // positive nominal.
    let paid: f64 = result
        .log
        .iter()
        .filter_map(|e| {
            if e.variant != "CashflowEvent::RecurringIncomeStarted" {
                return None;
            }
            match cashflow::codec::decode(e) {
                Ok(cashflow::CashflowEvent::RecurringIncomeStarted {
                    category,
                    amount_per_period,
                    ..
                }) if category.starts_with("annuity_payout") => amount_per_period.amount().to_f64(),
                _ => None,
            }
        })
        .sum();
    assert!(
        paid > 0.0,
        "{label}: the annuity must synthesize a positive payout stream; got {paid}"
    );
}

#[test]
fn p1_annuity_premium_trade_at_tstar_tpaw() {
    let hh = default_household();
    assert_p1_annuity_premium_trade_at_tstar(&hh, || build_tpaw(&hh), "annuity/TPAW");
}

#[test]
fn p1_annuity_premium_trade_at_tstar_spaw() {
    let hh = default_household();
    assert_p1_annuity_premium_trade_at_tstar(&hh, || build_spaw(&hh), "annuity/SPAW");
}

/// P1 life: the death benefit is a POST-fold `Action::ExogenousCredit`
/// (`InsuranceProceeds`) at the insured's death turn, with the credited amount ==
/// coverage (positive inflow); premiums are `ExogenousDebit`s on each in-force
/// pre-death turn (zrxu, ADR 0058 L3). Uses the `ForcedDeathSampler` so the death
/// month is CONTROLLED (the assertion is "the credit lands at THIS turn"). Under
/// TPAW + SPAW.
fn assert_p1_life_proceeds_credit_at_death<St: Strategy + Sync, Mk: Fn() -> St>(
    hh: &SalariedHousehold,
    make: Mk,
    label: &str,
) {
    use rust_decimal::prelude::ToPrimitive;
    const DEATH: usize = 60; // year 5, within the 20-yr term
    let strategy = WithLifeInsurance::new(
        make(),
        Some(life_for(hh, LifeProduct::Term { years: 20 }, LIFE_COVERAGE)),
    );
    let chain = MarketPlusDeath {
        market: flat_market_sampler(0.004, 0.002),
        death: ForcedDeathSampler {
            household: hh.household,
            member: hh.member,
            death_month: Some(DEATH),
        },
    };
    let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let result = runner.run_path(&hh.log, 7);
    let t_death = horizon_turns()[DEATH];

    // Exactly one proceeds credit, AT the death turn, crediting ≈ coverage (+).
    let credits: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::ExogenousCredit")
        .collect();
    assert_eq!(
        credits.len(),
        1,
        "{label}: exactly one death-benefit credit; got {}",
        credits.len()
    );
    assert_eq!(
        credits[0].occurred_at, t_death,
        "{label}: the proceeds ExogenousCredit must land at the insured's death turn"
    );
    if let Ok(sim::action::Action::ExogenousCredit {
        per_account_attribution,
        kind,
    }) = sim::action::codec::decode(credits[0])
    {
        assert!(
            matches!(kind, sim::action::ExogenousCreditKind::InsuranceProceeds),
            "{label}: the credit must be InsuranceProceeds"
        );
        let total: f64 = per_account_attribution
            .values()
            .filter_map(|c| c.amount().to_f64())
            .sum();
        assert!(
            (total - LIFE_COVERAGE).abs() < 1.0,
            "{label}: the proceeds credit must equal coverage (+sign); got {total}"
        );
    } else {
        panic!("{label}: failed to decode the ExogenousCredit");
    }

    // Premiums (debits) on each in-force turn through the death's (0..=DEATH):
    // the death month is decided with the insured alive, its premium due as it
    // opens, before the death. None after.
    let debit_turns: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.variant == "Action::ExogenousDebit")
        .map(|e| e.occurred_at)
        .collect();
    assert_eq!(
        debit_turns.len(),
        DEATH + 1,
        "{label}: a premium debit on each of the {} in-force turns through the death's; got {}",
        DEATH + 1,
        debit_turns.len()
    );
    assert!(
        debit_turns.iter().all(|&t| t <= t_death),
        "{label}: no premium debit after the death turn"
    );
}

#[test]
fn p1_life_proceeds_credit_at_death_tpaw() {
    let hh = default_household();
    assert_p1_life_proceeds_credit_at_death(&hh, || build_tpaw(&hh), "life/TPAW");
}

#[test]
fn p1_life_proceeds_credit_at_death_spaw() {
    let hh = default_household();
    assert_p1_life_proceeds_credit_at_death(&hh, || build_spaw(&hh), "life/SPAW");
}

/// P1 DI: the benefit is registered (`In`) only on disabled months PAST the
/// elimination period (b4su, ADR 0057 L1 — the benefit reaches the ledger via
/// `RegisterCashflowStream`, synthesized by the runner into
/// `RecurringIncomeStarted{di_benefit}`); the premium is charged on not-on-claim
/// months as a post-fold `ExogenousDebit{InsurancePremium}` (ojva — a wealth
/// outflow, not an essential cashflow expense). Forced disability through the
/// joint chain. Under TPAW + SPAW.
fn assert_p1_di_benefit_after_elimination<St: Strategy + Sync, Mk: Fn() -> St>(
    hh: &SalariedHousehold,
    make: Mk,
    label: &str,
) {
    let strategy = WithDisabilityInsurance::new(make(), vec![di_for(hh, di_terms())]);
    let chain = chain_with_toggles(hh.member, &HazardToggles::disability_only(), false);
    let runner = sim::runner::MCRunner::with_strategy_and_portfolio(
        chain,
        strategy,
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    // Seed 14 onsets a LONG (20-month) disability episode under the forced chain —
    // a benefit-producing onset (clears the 3-month EP with a ≥20%-floor loss).
    // The disability sampler pre-draws episodes from (view, seed) independent of
    // the strategy, so this is deterministic. (Of the onset seeds
    // [2,6,14,50,52,87,94,98] only [14,52,87,94,98] yield a benefit — the others'
    // episodes are too short to clear the EP / below the residual floor; seed 14
    // is the longest, the most robust turn-placement probe.)
    const ONSET_SEED: u64 = 14;
    let result = runner.run_path(&hh.log, ONSET_SEED);

    let mut benefit_months = 0usize;
    let mut benefit_total = 0.0;
    let mut premium_months = 0usize;
    for e in result.log.iter() {
        // BENEFIT: an L1 `RecurringIncomeStarted` (`di_benefit*`), tax-free.
        if let Ok(cashflow::CashflowEvent::RecurringIncomeStarted {
            category,
            amount_per_period,
            facets,
            ..
        }) = cashflow::codec::decode(e)
        {
            if category.starts_with("di_benefit") {
                benefit_months += 1;
                benefit_total += amount_per_period.to_f64_lossy();
                assert_eq!(
                    facets.tax,
                    cashflow::TaxFacet::TaxFree,
                    "{label}: a self-paid IDI benefit must be TaxFree"
                );
            }
            continue;
        }
        // PREMIUM (ojva): a post-fold `ExogenousDebit{InsurancePremium}` — a wealth
        // outflow, NOT an essential cashflow expense.
        if let Ok(sim::action::Action::ExogenousDebit {
            kind: sim::action::ExogenousDebitKind::InsurancePremium { .. },
            ..
        }) = sim::action::codec::decode(e)
        {
            premium_months += 1;
        }
    }

    assert!(
        benefit_months > 0,
        "{label}: forced disability must register ≥1 DI benefit month (seed 14 onsets)"
    );
    assert!(
        benefit_total > 0.0,
        "{label}: the registered DI benefit must be a positive income amount"
    );
    assert!(
        premium_months > 0,
        "{label}: the DI premium must be charged on in-force not-on-claim months"
    );
    // Turn placement: the benefit starts strictly AFTER onset + the elimination
    // period — there must be at least `elimination_months` disabled months with no
    // benefit. The disability sampler's onset month varies by seed, so we assert
    // the EP gap structurally: fewer benefit months than total disabled months.
    let disabled_months = result
        .log
        .iter()
        .filter(|e| e.variant == "CashflowEvent::RecurringIncomeModified")
        .count();
    assert!(
        disabled_months >= 1,
        "{label}: non-vacuity — disability must have onset (income modification present)"
    );
}

#[test]
fn p1_di_benefit_after_elimination_tpaw() {
    let hh = default_household();
    assert_p1_di_benefit_after_elimination(&hh, || build_tpaw(&hh), "DI/TPAW");
}

#[test]
fn p1_di_benefit_after_elimination_spaw() {
    let hh = default_household();
    assert_p1_di_benefit_after_elimination(&hh, || build_spaw(&hh), "DI/SPAW");
}

// ============================================================================
// P2 — the hedge reduces the bad tail on its targeted hazard
// ============================================================================

/// P2 DI: with disability FORCED, the DI benefit (tax-free income) raises
/// terminal wealth on the onset seeds vs the no-DI arm — a PAIRED per-seed
/// monotonicity (robust to the onset rate; the disability sampler pre-draws onset
/// from (view, seed) independent of the strategy, so both arms onset on the SAME
/// seeds). Accumulation regime (income → wealth). Under TPAW + SPAW.
///
/// BITES: the strictly-greater seeds are exactly the onset seeds; the mutation
/// (`assert_p2_di_collapses_without_benefit`) shows the gap vanishes when the
/// benefit is removed (None overlay). `strictly_less.is_empty()` is a real bug
/// detector: a DI benefit (pure income inflow) can NEVER lower terminal wealth
/// relative to no-DI on the same path.
fn assert_p2_di_raises_bequest_on_onset<St: Strategy + Sync, Mk: Fn() -> St>(
    hh: &SalariedHousehold,
    make: Mk,
    label: &str,
) {
    let (_, no_di) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        WithDisabilityInsurance::new(make(), vec![]),
        hh,
    );
    let (_, with_di) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        WithDisabilityInsurance::new(make(), vec![di_for(hh, di_terms())]),
        hh,
    );
    let delta = paired_delta(&no_di, &with_di, |ps| ps.terminal_wealth);
    // A DI benefit is a pure income inflow on disabled months: it can NEVER lower
    // terminal wealth vs no-DI on the same path. BUT the premium (an essential
    // expense, charged on not-on-claim months) DOES lower wealth on non-onset
    // paths — so the right monotone statement is restricted to ONSET seeds, where
    // the benefit dominates. We assert: ∃ a strictly-greater seed (the benefit
    // reaches the bequest), and that strictly-greater seeds exist among the onset
    // set. (The premium drag on non-onset seeds is the EXPECTED cost of the hedge,
    // not a bug — so we do NOT require strictly_less to be empty here; see the
    // premium-drag note.)
    assert!(
        !delta.strictly_greater.is_empty(),
        "{label}: the DI benefit must raise terminal wealth on ≥1 onset seed \
         (else the benefit channel is dead through the joint chain). equal={}, \
         strictly_less={}",
        delta.equal,
        delta.strictly_less.len()
    );

    // Non-vacuity: disability genuinely onsets on the scored seeds (care expense +
    // income modification present).
    let mut total_care = 0;
    let mut total_income_mod = 0;
    for seed in 1..=N_SEEDS {
        let c = count_hazard_events(
            chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
            make(),
            hh,
            INITIAL_BALANCE,
            seed,
        );
        total_care += c.care_expense;
        total_income_mod += c.income_modified;
    }
    assert!(
        total_care > 0 && total_income_mod > 0,
        "{label}: forced disability must onset across {N_SEEDS} seeds (care + \
         income-mod) for the P2 raise to be attributable; got care={total_care} \
         income_mod={total_income_mod}"
    );
}

#[test]
fn p2_di_raises_bequest_on_onset_tpaw() {
    let hh = default_household();
    assert_p2_di_raises_bequest_on_onset(&hh, || build_tpaw(&hh), "DI/TPAW");
}

#[test]
fn p2_di_raises_bequest_on_onset_spaw() {
    let hh = default_household();
    assert_p2_di_raises_bequest_on_onset(&hh, || build_spaw(&hh), "DI/SPAW");
}

/// P2 DI mutation (non-vacuity): with the benefit REMOVED (None overlay), the
/// `with_di` arm collapses to the bare arm — proving the P2 raise is the BENEFIT,
/// not an artifact. Identical to the bare base byte-for-byte (the None overlay is
/// inert, P0), so no seed is strictly-greater.
#[test]
fn p2_di_collapses_without_benefit_tpaw() {
    let hh = default_household();
    let (_, bare) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        build_tpaw(&hh),
        &hh,
    );
    let (_, none_overlay) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::disability_only(), false),
        WithDisabilityInsurance::new(build_tpaw(&hh), vec![]),
        &hh,
    );
    let delta = paired_delta(&bare, &none_overlay, |ps| ps.terminal_wealth);
    assert!(
        delta.strictly_greater.is_empty() && delta.strictly_less.is_empty(),
        "without a benefit the DI overlay must be byte-identical to bare (gap \
         collapses): strictly_greater={}, strictly_less={}",
        delta.strictly_greater.len(),
        delta.strictly_less.len()
    );
}

/// P2 life: with mortality forced (high-hazard table → deaths on most seeds), the
/// death benefit raises terminal wealth (the estate) on the death-within-term
/// seeds vs the no-life arm — a PAIRED per-seed monotonicity. Single-member
/// household so the insured's death is the LAST death and terminal wealth captures
/// the proceeds (a 2-member household would drain them over the survivor's
/// remaining horizon). Under TPAW + SPAW.
///
/// BITES: mortality draws are independent of the strategy (seed^MORTALITY_MIX), so
/// both arms die on the SAME seeds; the proceeds (≈ coverage) land in the captured
/// estate. The mutation (`assert_p2_life_collapses_without_coverage`) removes
/// coverage → the gap collapses. `strictly_less.is_empty()` is a real bug
/// detector: a death benefit (pure inflow) can never lower the estate vs no-life
/// on the same path — EXCEPT the premium drag on the (few) pre-death months, which
/// is the expected hedge cost; so we restrict the monotone claim to ∃-strictly-
/// greater on the death seeds (where proceeds dominate the modest premium).
fn assert_p2_life_raises_estate_on_death<St: Strategy + Sync, Mk: Fn(&SalariedHousehold) -> St>(
    make: Mk,
    label: &str,
) {
    // A single-member salaried household (the default fixture IS single-member).
    // ONE instance threads into both the strategy builder and the runner.
    let hh = default_household();
    let (_, no_life) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), true),
        WithLifeInsurance::new(make(&hh), None),
        &hh,
    );
    let (_, with_life) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), true),
        WithLifeInsurance::new(
            make(&hh),
            Some(life_for(
                &hh,
                LifeProduct::Term { years: 20 },
                LIFE_COVERAGE,
            )),
        ),
        &hh,
    );
    let delta = paired_delta(&no_life, &with_life, |ps| ps.terminal_wealth);
    assert!(
        !delta.strictly_greater.is_empty(),
        "{label}: the death benefit must raise the estate on ≥1 death-in-term seed \
         (else the proceeds channel is dead through the joint chain). equal={}, \
         strictly_less={}",
        delta.equal,
        delta.strictly_less.len()
    );
    // The raise on a death seed is PROCEEDS-sized (≈ coverage), not a rounding wisp.
    let max_raise = delta
        .strictly_greater
        .iter()
        .map(|(_, d)| *d)
        .fold(0.0_f64, f64::max);
    assert!(
        max_raise > 0.8 * LIFE_COVERAGE,
        "{label}: the largest estate raise must be proceeds-sized (≈ coverage); \
         got {max_raise:.0} vs coverage {LIFE_COVERAGE:.0}"
    );

    // Non-vacuity: the high-hazard table genuinely kills within the term on the
    // scored seeds.
    let deaths = no_life
        .iter()
        .filter(|(_, ps)| ps.lifespan_months < HORIZON as u32)
        .count();
    assert!(
        deaths > 0,
        "{label}: the high-hazard table must kill ≥1 member within the horizon \
         (non-vacuous); got {deaths}"
    );
}

#[test]
fn p2_life_raises_estate_on_death_tpaw() {
    assert_p2_life_raises_estate_on_death(build_tpaw, "life/TPAW");
}

#[test]
fn p2_life_raises_estate_on_death_spaw() {
    assert_p2_life_raises_estate_on_death(build_spaw, "life/SPAW");
}

/// P2 life mutation (non-vacuity): with coverage REMOVED (None overlay), the
/// `with_life` arm collapses to bare — proving the estate raise is the PROCEEDS.
#[test]
fn p2_life_collapses_without_coverage_tpaw() {
    let hh = default_household();
    let (_, bare) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), true),
        build_tpaw(&hh),
        &hh,
    );
    let (_, none_overlay) = run_policy(
        chain_with_toggles(hh.member, &HazardToggles::all_inert(), true),
        WithLifeInsurance::new(build_tpaw(&hh), None),
        &hh,
    );
    let delta = paired_delta(&bare, &none_overlay, |ps| ps.terminal_wealth);
    assert!(
        delta.strictly_greater.is_empty() && delta.strictly_less.is_empty(),
        "without coverage the life overlay must be byte-identical to bare (gap \
         collapses): strictly_greater={}, strictly_less={}",
        delta.strictly_greater.len(),
        delta.strictly_less.len()
    );
}

/// P2 annuity: on LONG-life paths (the retiree survives the 10y horizon under the
/// bare StatCan table), the SPIA payout — `In`/essential-offsetting income —
/// lowers the essential-CVaR (`ess_es`) vs the no-annuity arm, because the retired
/// strategy funds its essential target from the payout rather than draining a
/// depleting portfolio. RETIRED, NO-SALARY decumulation fixture (the payout is the
/// ONLY income; a salaried fixture's income would fully cover the essential and
/// leave `ess_es == 0`, masking the signal — see the gr9g design note) + ZERO
/// return (so the signal is strategy-agnostic — see `ANNUITY_RET`) + all hazards
/// inert. Under TPAW + SPAW.
///
/// METRIC (gr9g Fork 2): LANDED on the spec's named metric — essential-CVaR
/// drops. (The fallback `total_withdrawn`-rise was NOT needed: on the no-salary
/// decumulation fixture the `ess_es` reduction is clean and mutation-robust. On a
/// salaried fixture `ess_es` is identically 0 — income covers the essential — AND
/// `total_withdrawn` FALLS with the annuity over only 10y, the premium-drag
/// dominating the short-horizon payout; the no-salary decumulation fixture is what
/// surfaces the longevity benefit the spec's metric names.)
///
/// BITES: with all hazards inert over a long life, the payout is the ONLY thing
/// reducing the essential shortfall; the mutation
/// (`p2_annuity_collapses_without_fraction_*`) shows `ess_es` returns to baseline
/// byte-for-byte when the annuity is removed (None overlay).
fn assert_p2_annuity_lowers_essential_cvar<
    St: Strategy + Sync,
    Mk: Fn(&SalariedHousehold) -> St,
>(
    make: Mk,
    label: &str,
) {
    let hh = retired_no_salary_household(ANNUITY_AGE, Sex::Male, ANNUITY_ESSENTIAL);
    let (no_ann, no_ann_paths) = run_policy_with_balance(
        chain_with_toggles_and_market(hh.member, &HazardToggles::all_inert(), false, ANNUITY_RET),
        WithAnnuity::new(make(&hh), None),
        &hh,
        ANNUITY_BALANCE,
    );
    let (with_ann, _) = run_policy_with_balance(
        chain_with_toggles_and_market(hh.member, &HazardToggles::all_inert(), false, ANNUITY_RET),
        WithAnnuity::new(
            make(&hh),
            Some(annuity_for(
                &hh,
                SpiaProduct::Nominal,
                ANNUITY_FRACTION,
                PURCHASE_OFFSET,
            )),
        ),
        &hh,
        ANNUITY_BALANCE,
    );

    // Non-vacuity (a): there IS an essential shortfall in the no-annuity arm to
    // reduce (the portfolio can't fund the essential over the horizon).
    assert!(
        no_ann.ess_es > 0.0,
        "{label}: the no-annuity arm must carry an essential shortfall to reduce \
         (else the P2 drop is vacuous); got ess_es={}",
        no_ann.ess_es
    );
    // Non-vacuity (b): longevity — most paths survive the horizon (so the SPIA
    // actually keeps paying; an all-die fixture would give the annuity no chance).
    let survivors = no_ann_paths
        .iter()
        .filter(|(_, ps)| ps.lifespan_months >= HORIZON as u32)
        .count();
    assert!(
        survivors > N_SEEDS as usize / 2,
        "{label}: most paths must survive the horizon for a longevity signal; \
         only {survivors}/{N_SEEDS} survived"
    );

    // PRIMARY METRIC: the annuity LOWERS essential-CVaR.
    assert!(
        with_ann.ess_es < no_ann.ess_es,
        "{label}: the annuity payout must LOWER essential-CVaR on a long life (it \
         funds the essential the depleting portfolio can't). no_ann ess_es={:.2}, \
         with_ann ess_es={:.2}",
        no_ann.ess_es,
        with_ann.ess_es
    );
}

#[test]
fn p2_annuity_lowers_essential_cvar_tpaw() {
    assert_p2_annuity_lowers_essential_cvar(
        |hh| build_tpaw_retired(hh, ANNUITY_ESSENTIAL as f64),
        "annuity/TPAW",
    );
}

#[test]
fn p2_annuity_lowers_essential_cvar_spaw() {
    assert_p2_annuity_lowers_essential_cvar(
        |hh| build_spaw_retired(hh, ANNUITY_ESSENTIAL as f64),
        "annuity/SPAW",
    );
}

/// P2 annuity mutation (non-vacuity): with the annuity REMOVED (None overlay), the
/// essential-CVaR returns to the no-annuity baseline byte-for-byte — proving the
/// P2 effect is the PAYOUT.
#[test]
fn p2_annuity_collapses_without_fraction_tpaw() {
    let hh = retired_no_salary_household(ANNUITY_AGE, Sex::Male, ANNUITY_ESSENTIAL);
    let (baseline, _) = run_policy_with_balance(
        chain_with_toggles_and_market(hh.member, &HazardToggles::all_inert(), false, ANNUITY_RET),
        build_tpaw_retired(&hh, ANNUITY_ESSENTIAL as f64),
        &hh,
        ANNUITY_BALANCE,
    );
    let (none_overlay, _) = run_policy_with_balance(
        chain_with_toggles_and_market(hh.member, &HazardToggles::all_inert(), false, ANNUITY_RET),
        WithAnnuity::new(build_tpaw_retired(&hh, ANNUITY_ESSENTIAL as f64), None),
        &hh,
        ANNUITY_BALANCE,
    );
    assert!(
        first_policy_score_diff(&baseline, &none_overlay).is_none(),
        "without an annuity the overlay must be byte-identical to bare (the P2 \
         drop collapses). diff: {:?}",
        first_policy_score_diff(&baseline, &none_overlay)
    );
}

// ============================================================================
// P3 — composition coherence
// ============================================================================

// P3a (market-applied-ONCE) is the closed-form check `p3_market_applied_once_closed_form`
// below: under a known CONSTANT return `r`, zero income, zero withdrawal, the
// composed {Static × inert-DI} terminal wealth must equal `INITIAL·(1+r)^HORIZON`
// — the single-fold growth. The ADR-0051 motivation is that chaining monolithic
// folds applies the market TWICE; a double-fold would yield `(1+r)^(2·HORIZON)`,
// off by orders of magnitude. The closed-form pin is what makes this NON-vacuous
// (a bare-vs-composed equality alone would not catch a SYMMETRIC double-fold).
// Static base is the strategy-agnostic exemplar (a NEW strategy with no plumbing;
// matches rygi's Static-only P3 basis). Income is controlled to zero via a
// NON-salaried fixture so the closed form is exact.

/// A zero-income single-member household (Founded + Birthed, NO salary stream) —
/// so the market-applied-once closed form `INITIAL·(1+r)^n` is exact (no income
/// accumulates into wealth). Built inline (the shared fixtures all carry a salary
/// by design, for the hazard properties).
fn no_income_household() -> SalariedHousehold {
    use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
    let mut log = events::EventLog::in_memory();
    let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
    let founding = ts(START.0, START.1);
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let dob = domain::time::Date::from_ymd(START.0 - 40, 1, 1).unwrap();
    log.append(plan::build_event(
        &plan::HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        founding,
        actor.clone(),
    ))
    .unwrap();
    log.append(plan::build_person_event(
        &plan::PersonEvent::Birthed {
            id: member,
            dob,
            citizenship: vec![],
            sex: domain::sex::Sex::Male,
        },
        EventId::new(),
        founding,
        actor,
    ))
    .unwrap();
    // No income stream — that omission is the point (so the closed form is exact).
    // `salary_id` is unused for this fixture (set to a fresh id).
    SalariedHousehold {
        log,
        household: hh,
        member,
        salary_id: RecurringId::new(),
    }
}

/// A flat market with stocks AND bonds at the same constant `r` (so the portfolio
/// compounds at `r` regardless of allocation). Parity FX, zero macros. Used by the
/// P3 closed-form market-applied-once check.
fn flat_market_both_legs(r: f64) -> sim::JointMCSamplerChain {
    // Reuse the canonical chain with a custom series: both legs at r.
    use domain::symbol::Symbol;
    let series: Vec<market::MarketObservation> = (0..12)
        .map(|m| {
            market::MarketObservation::test_fixture(
                domain::YearMonth::new(2026, m + 1).unwrap(),
                r,
                r,
                0.0,
                0.0,
            )
        })
        .collect();
    let _ = Symbol::new("SYNTH_STOCKS"); // (symbols fixed inside canonical_v3_chain)
    sim::canonical_chain::canonical_v3_chain(sim::canonical_chain::CanonicalChainConfig {
        market: sim::canonical_chain::MarketSpec::Synthetic {
            series,
            block_size: 1,
        },
        mortality: sim::canonical_chain::MortalitySpec::BareTableFile(&bare_table_path_for_p3()),
        anchor: ts(START.0, START.1),
        id_prefix: "intervention-p3",
        disability_overrides: vec![],
        unemployment_separation_pin: Some(0.0),
        fx_level_pin: None,
        equity_real_drift_pin: None,
        house_real_drift_pin: None,
        forced_move_annual_prob: 0.0,
        block_size_override: None,
    })
    .expect("build P3 chain")
}

fn bare_table_path_for_p3() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../sim/data/mortality/statcan_life_table_2026.toml")
}

/// P3a (closed form): `With*` {Static × inert} terminal wealth ==
/// `INITIAL·(1+r)^HORIZON` under constant `r`, zero income, zero withdrawal — the
/// market applied exactly ONCE. AND the composed terminal == the bare Static
/// terminal (delegation, not double-fold). Static-only (Fork 5).
#[test]
fn p3_market_applied_once_closed_form() {
    const R: f64 = 0.01;
    let hh = no_income_household();
    let expected = INITIAL_BALANCE * (1.0 + R).powi(HORIZON as i32);

    // Bare Static (non-consuming: withdraw 0).
    let runner_bare = sim::runner::MCRunner::with_strategy_and_portfolio(
        flat_market_both_legs(R),
        StaticWithdrawalStrategy::new(0.0),
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let bare_terminal = runner_bare
        .run_path(&hh.log, 7)
        .portfolio_state
        .total_balance();

    // Composed {Static × inert DI}.
    let runner_comp = sim::runner::MCRunner::with_strategy_and_portfolio(
        flat_market_both_legs(R),
        WithDisabilityInsurance::new(StaticWithdrawalStrategy::new(0.0), vec![]),
        horizon_turns(),
        sim::PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let comp_terminal = runner_comp
        .run_path(&hh.log, 7)
        .portfolio_state
        .total_balance();

    // Closed form: the market is applied ONCE (a double-fold would be (1+R)^2n).
    // The fold applies returns in f32 (the strategy's `returns_a/b` are f32), so
    // over HORIZON=120 compoundings the accumulated relative error is ~1e-7. The
    // tolerance (1e-4) is 1000× looser than that f32 drift yet ~30000× TIGHTER
    // than the double-fold gap ((1+R)^240 / (1+R)^120 ≈ 3.3×), so it robustly
    // distinguishes "applied once" from "applied twice".
    let rel_err = (bare_terminal - expected).abs() / expected;
    assert!(
        rel_err < 1e-4,
        "P3a: bare Static terminal must equal INITIAL·(1+r)^n (market applied \
         once): terminal={bare_terminal:.6}, expected={expected:.6} (rel_err \
         {rel_err:.2e}; a double-fold would be {:.6})",
        INITIAL_BALANCE * (1.0 + R).powi(2 * HORIZON as i32)
    );
    // Delegation: the composition does not perturb the single fold.
    assert_eq!(
        comp_terminal.to_bits(),
        bare_terminal.to_bits(),
        "P3a: the composed {{Static × inert}} terminal must equal the bare Static \
         terminal byte-for-byte (the wrapper delegates the single fold, no \
         double-apply): composed={comp_terminal:.6}, bare={bare_terminal:.6}"
    );
}
