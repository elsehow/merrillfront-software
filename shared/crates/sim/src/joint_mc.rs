//! `JointMCSamplerChain` — the joint Monte-Carlo sampler chain composing
//! returns × disability × unemployment × longevity.
//!
//! Phase 3 shipped a 2-element `{ market, mortality }`. v3.0.0 (bead 34ie)
//! extended it PAST two elements for the first time by adding `disability`
//! between market and mortality; bead `nvf` adds `unemployment` after market
//! (it must read the realized equity drawdown) and before mortality. The
//! generalization — the domain-mix seed scheme, the ordering guarantee, and how
//! future samplers (`1th` FX) slot in — is ADR 0052; the per-turn
//! market-conditioned departure (unemployment is NOT pre-drawn) is ADR 0060.
//!
//! Per arch §400-422 (named-struct chain pattern) and ADR 0005
//! (compile-time composition).
//!
//! ## Ordering: market opening → decision → disability → unemployment → forced-move → mortality → market
//!
//! A month opens with the market's opening levels (`opening`); the runner
//! lets the strategy decide; only then does `fire` draw the month: the
//! household's events, then the market's row. The fire order is a HARD
//! guarantee (ADR 0052): **disability fires before mortality** so the
//! disabled-life death-coupling is consistent. **Unemployment** (ADR 0060)
//! reads the realized equity drawdown out of `MarketState` through the month
//! before, and **forced-move** (ADR 0074 inc2b) the realized
//! `SYNTH_HOUSE_CAPGAIN` through the month before, so a rent re-strike (a
//! `CashflowEvent`) lands ahead of `MemberDeceased` like the income hazards.
//! Forced-move is pre-drawn (the disability pattern, not unemployment's
//! per-turn entry) and inert at its default zero move probability, so it
//! cannot move a golden. Unemployment sits between disability and mortality:
//! it and disability are independent (both just emit income cashflow events;
//! neither feeds the other), and placing it before mortality keeps all
//! income-side cashflow events ahead of mortality's `MemberDeceased` in the
//! turn's emission block. The disability death-coupling is established at
//! `init_path` time (see below), not at `fire` time — all samplers' per-turn
//! emissions are independent given their PathStates — but the declared order
//! is kept for legibility and so the property holds if a future sampler ever
//! needs within-turn cascading.
//!
//! Within a single `fire` the chain does NOT cascade emissions (each
//! sub-sampler sees the same input `SimView`); this is intentional and
//! unchanged from Phase 3. Mortality's `wealth_at_death` reads
//! `view.portfolio().balance_f64()` (live state folded by the runner), not
//! the current turn's market/disability emissions.
//!
//! ## Death coupling at `init_path` (ADR 0059 + ADR 0052)
//!
//! `init_path` builds the substates IN ORDER. Disability's coupling
//! ([`DisabilityMortalityCoupling`]: the disabled intervals + the
//! death-terminating-episode death months) is built FIRST via
//! [`DisabilitySampler::init_coupling`], then threaded into mortality's
//! pre-draw via [`MortalitySampler::init_path_with_disability`]. So a
//! disabled member's mortality draw sees the elevated q_x and the death cap.
//! `MortalitySampler` stays the sole emitter of `MemberDeceased`; disability
//! never emits it. When no disability episode occurs the coupling is inert
//! and mortality's draws are byte-identical to the uncoupled pre-draw.
//!
//! ## Seed mixing (the domain-mix seed scheme — ADR 0052)
//!
//! Each sub-sampler receives an independently-mixed seed derived from the
//! path seed via XOR with a distinct irrational-derived odd constant. Same
//! path seed → reproducible draws per marginal, but the marginals are
//! de-correlated by the mix. The constants themselves — and the contract that
//! their VALUES are frozen, plus mortality's intentional no-per-draw-mix
//! "raw-seed" exception — live in one auditable module, [`crate::rng_mix`];
//! this chain only references them. Adding a sampler = adding one more constant
//! *there*; it does NOT perturb the existing samplers' seeds (market and
//! mortality get the SAME mixed seed they got pre-3.0.0), so adding disability
//! cannot move a golden via seed-stream reshuffling — only via the coupling
//! actually firing. Unemployment (bead nvf) adds
//! [`crate::rng_mix::UNEMPLOYMENT_DOMAIN_MIX`] and likewise leaves the others
//! untouched; but unlike disability it is market-conditioned and CAN fire at a
//! golden seed (deep V7 drawdowns), so goldens may legitimately move via a real
//! income flip (ADR 0060), not seed reshuffling.

use crate::block_bootstrap::{BlockBootstrapPathState, BlockBootstrapSampler};
use crate::disability::{DisabilityPathState, DisabilitySampler};
use crate::forced_move::{ForcedMovePathState, ForcedMoveSampler};
use crate::mortality::{MortalityPathState, MortalitySampler};
use crate::rng_mix::{
    DISABILITY_DOMAIN_MIX, FORCED_MOVE_DOMAIN_MIX, MORTALITY_DOMAIN_MIX, UNEMPLOYMENT_DOMAIN_MIX,
};
use crate::sampler::Sampler;
use crate::sampler_chain::SamplerChain;
use crate::unemployment::{UnemploymentPathState, UnemploymentSampler};
use crate::view::SimView;
use domain::time::Timestamp;
use events::EventEnvelope;
pub mod archive;

// The cross-sampler domain-mix constants (MORTALITY/DISABILITY/UNEMPLOYMENT
// _DOMAIN_MIX) now live in one place — `crate::rng_mix` — so the determinism
// contract (frozen values, pairwise distinctness, mortality's no-per-draw-mix
// raw-seed exception) is auditable in a single module. See that module's docs.

pub struct JointMCSamplerChain {
    pub market: BlockBootstrapSampler,
    pub disability: DisabilitySampler,
    /// Market-conditioned income-disruption hazard (bead nvf, ADR 0060). Fires
    /// AFTER market (reads the realized equity drawdown) and before mortality.
    pub unemployment: UnemploymentSampler,
    /// Housing rent-risk hazard (ADR 0074 inc2b, tk 6rjdxt). Pre-drawn forced
    /// moves re-strike the renter's `housing_*` stream to the current market
    /// level (folded from `SYNTH_HOUSE_CAPGAIN`); fires after market (reads the
    /// realized housing capgain) and before mortality. Inert (no events, no
    /// counter advance) at its default zero move probability ⇒ goldens stable.
    pub forced_move: ForcedMoveSampler,
    pub mortality: MortalitySampler,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct JointMCPathState {
    pub market: BlockBootstrapPathState,
    pub disability: DisabilityPathState,
    pub unemployment: UnemploymentPathState,
    pub forced_move: ForcedMovePathState,
    pub mortality: MortalityPathState,
}

impl SamplerChain for JointMCSamplerChain {
    type PathState = JointMCPathState;

    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        let market = <BlockBootstrapSampler as Sampler>::init_path(&self.market, view, seed);
        // Disability FIRST, so its death-coupling can be threaded into the
        // mortality pre-draw (ADR 0059 + ADR 0052). One draw feeds BOTH the
        // path state and the coupling (disabled intervals + death-terminating
        // death months) — `init_path_and_coupling` re-derives nothing, so the
        // coupling threaded into mortality (elevated q_x + death cap) comes from
        // the SAME episodes as the path state. Mortality stays the sole
        // `MemberDeceased` emitter.
        let (disability, coupling) = self
            .disability
            .init_path_and_coupling(view, seed ^ DISABILITY_DOMAIN_MIX);
        let mortality =
            self.mortality
                .init_path_with_disability(view, seed ^ MORTALITY_DOMAIN_MIX, &coupling);
        // Unemployment: per-turn market-conditioned (ADR 0060). Its `init_path`
        // discovers each member's income stream (shared seam) and zeroes the
        // drawdown tracker; entry is decided per turn, not pre-drawn.
        let unemployment = <UnemploymentSampler as Sampler>::init_path(
            &self.unemployment,
            view,
            seed ^ UNEMPLOYMENT_DOMAIN_MIX,
        );
        // Forced-move: pre-draws each `housing_*` rent stream's move schedule
        // (own domain-mixed seed; empty at the default zero hazard ⇒ inert).
        let forced_move = <ForcedMoveSampler as Sampler>::init_path(
            &self.forced_move,
            view,
            seed ^ FORCED_MOVE_DOMAIN_MIX,
        );
        JointMCPathState {
            market,
            disability,
            unemployment,
            forced_move,
            mortality,
        }
    }

    /// The month's draws, which fire only after it is decided: the
    /// household's events (disability, unemployment, a forced move, deaths),
    /// then the market's row, its returns, rates and inflation. Order:
    /// disability → unemployment → forced move → mortality → market (ADR
    /// 0052 + 0053), so income/care/CPP-D/EI events land before mortality's
    /// MemberDeceased. Every sub-sampler sees the month as it opened (the
    /// chain does not cascade emissions within a call): unemployment's
    /// drawdown tracker and the forced move read the market through the
    /// month before (ADR 0060), and none of them reads the market's row.
    fn fire(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let mut out = self.disability.sample(
            view,
            &mut state.disability,
            t,
            seed ^ DISABILITY_DOMAIN_MIX,
            event_id_counter,
        );
        out.extend(self.unemployment.sample(
            view,
            &mut state.unemployment,
            t,
            seed ^ UNEMPLOYMENT_DOMAIN_MIX,
            event_id_counter,
        ));
        // Forced-move reads the prior-turn SYNTH_HOUSE_CAPGAIN and lands any
        // rent re-strike (a CashflowEvent) ahead of MemberDeceased. Emits
        // nothing (no EventId counter advance) at the default zero move
        // probability.
        out.extend(self.forced_move.sample(
            view,
            &mut state.forced_move,
            t,
            seed ^ FORCED_MOVE_DOMAIN_MIX,
            event_id_counter,
        ));
        out.extend(self.mortality.sample(
            view,
            &mut state.mortality,
            t,
            seed ^ MORTALITY_DOMAIN_MIX,
            event_id_counter,
        ));
        out.extend(
            self.market
                .sample(view, &mut state.market, t, seed, event_id_counter),
        );
        out
    }

    /// What the month opens with, before it is decided: the levels the
    /// market opens at (the exchange rate, the government rate), each a
    /// function of earlier months' draws only. The household's events of the
    /// month are among its draws ([`Self::fire`]).
    fn opening(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        Sampler::opening(
            &self.market,
            view,
            &mut state.market,
            t,
            seed,
            event_id_counter,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    mod archives;
    use crate::household_state::HouseholdSnapshot;
    use crate::portfolio_state::PortfolioState;
    use crate::tax_state::TaxState;
    use cashflow::CashflowState;
    use domain::country::CountryCode;
    use domain::id::{EventId, HouseholdId, MemberId};
    use domain::sex::Sex;
    use domain::time::{Date, TimeRange};
    use events::{Actor, EventLog, SystemActor};
    use market::{MarketObservation, MarketState};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
    use preference::PreferenceSnapshot;
    use test_support::ts;

    /// The test chain, routed through the canonical constructor (bead rygi —
    /// ONE source of truth for the four-sampler chain). Two synthetic
    /// block-bootstrap rows (block 1), the bare statcan period table (no
    /// overlays), vendored disability + unemployment data, no hazard toggles.
    /// The SamplerId leg strings differ from the old per-builder ids
    /// ("market-test" → "joint-mc-test-market", etc.), which is immaterial:
    /// these tests assert on emission order, substate cardinality, and
    /// per-seed determinism — none key on the SamplerId string.
    fn build_test_chain() -> JointMCSamplerChain {
        use domain::YearMonth;
        let series = vec![
            MarketObservation::test_fixture(
                YearMonth::new(2026, 1).unwrap(),
                0.01,
                0.001,
                0.0,
                0.0,
            ),
            MarketObservation::test_fixture(
                YearMonth::new(2026, 2).unwrap(),
                -0.02,
                0.002,
                0.0,
                0.0,
            ),
        ];
        let table_path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("data/mortality/statcan_life_table_2026.toml");
        crate::canonical_chain::canonical_v3_chain(crate::canonical_chain::CanonicalChainConfig {
            market: crate::canonical_chain::MarketSpec::Synthetic {
                series,
                block_size: 1,
            },
            mortality: crate::canonical_chain::MortalitySpec::BareTableFile(&table_path),
            anchor: ts(2026, 1),
            id_prefix: "joint-mc-test",
            disability_overrides: Vec::new(),
            unemployment_separation_pin: None,
            fx_level_pin: None,
            equity_real_drift_pin: None,
            house_real_drift_pin: None,
            forced_move_annual_prob: 0.0,
            block_size_override: None,
        })
        .expect("build canonical test chain")
    }

    /// The test chain with the forced-move (housing rent-risk) hazard turned on
    /// at `annual_prob` — used to confirm the leg threads through `init_path` /
    /// `fire` when a `housing_*` stream is present.
    fn build_test_chain_with_forced_move(annual_prob: f64) -> JointMCSamplerChain {
        use domain::YearMonth;
        let series = vec![
            MarketObservation::test_fixture(
                YearMonth::new(2026, 1).unwrap(),
                0.01,
                0.001,
                0.0,
                0.0,
            ),
            MarketObservation::test_fixture(
                YearMonth::new(2026, 2).unwrap(),
                -0.02,
                0.002,
                0.0,
                0.0,
            ),
        ];
        let table_path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("data/mortality/statcan_life_table_2026.toml");
        crate::canonical_chain::canonical_v3_chain(crate::canonical_chain::CanonicalChainConfig {
            market: crate::canonical_chain::MarketSpec::Synthetic {
                series,
                block_size: 1,
            },
            mortality: crate::canonical_chain::MortalitySpec::BareTableFile(&table_path),
            anchor: ts(2026, 1),
            id_prefix: "joint-mc-test",
            disability_overrides: Vec::new(),
            unemployment_separation_pin: None,
            fx_level_pin: None,
            equity_real_drift_pin: None,
            house_real_drift_pin: None,
            forced_move_annual_prob: annual_prob,
            block_size_override: None,
        })
        .expect("build canonical test chain with forced-move")
    }

    fn build_log() -> (EventLog, HouseholdId, MemberId) {
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let founding_ts = ts(2026, 1);
        let hh = HouseholdId::new();
        let alice = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            founding_ts,
            actor.clone(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: Date::from_ymd(1940, 1, 1).unwrap(), // age 86 → high hazard
                citizenship: vec![CountryCode::CA],
                sex: Sex::Female,
            },
            EventId::new(),
            founding_ts,
            actor,
        ))
        .unwrap();
        (log, hh, alice)
    }

    #[test]
    fn init_path_constructs_both_substates() {
        let chain = build_test_chain();
        let (log, _, _) = build_log();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let m = MarketState::empty();
        let c = CashflowState::empty();
        let pr = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 120);
        let view = SimView::new(&log, &portfolio, &m, &c, &pr, &household, &tax, &horizon);

        let state = chain.init_path(&view, 42);
        // Market state: indices pre-computed at init for the full horizon
        // (per v1.0.6 perf change 1542934 — `init_path` now produces a
        // horizon-length index vector rather than growing lazily).
        assert_eq!(state.market.indices.len(), horizon.len_months as usize);
        // Mortality state: one member entry.
        assert_eq!(state.mortality.death_month_offset_by_member.len(), 1);
        // Disability state: one member entry (0 or 1 episodes pre-drawn).
        assert_eq!(state.disability.episodes_by_member.len(), 1);
        // Unemployment state: this fixture's member has NO salary stream, so
        // the income-discovery seam finds nothing and no member is tracked.
        assert_eq!(state.unemployment.tracked_member_count(), 0);
        // Forced-move state: this fixture's log carries NO housing_* rent
        // stream, so the discovery seam finds nothing and no stream is tracked.
        assert_eq!(state.forced_move.tracked_stream_count(), 0);
    }

    #[test]
    fn a_month_opens_with_its_fx_level_then_draws_its_household_events_and_market() {
        // A month opens with what is known before it is decided: the level
        // the exchange rate opens at (one ReturnsObserved), and nothing else.
        // Its draws, fired after the month is decided, are the household's
        // events, disability before mortality (ADR 0052), then the market's
        // row: stocks, bonds, real_rate, inflation and SYNTH_TIPS.
        let chain = build_test_chain();
        let (log, _, _) = build_log();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let m = MarketState::empty();
        let c = CashflowState::empty();
        let pr = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 120);
        let view = SimView::new(&log, &portfolio, &m, &c, &pr, &household, &tax, &horizon);

        let mut state = chain.init_path(&view, 42);
        let mut counter = 0u64;
        let opened = chain.opening(&view, &mut state, ts(2026, 1), 42, &mut counter);
        let drawn = chain.fire(&view, &mut state, ts(2026, 1), 42, &mut counter);
        assert_eq!(opened.len(), 1, "a month opens with its FX level alone");
        assert!(opened.iter().all(crate::mock::known_at_opening));
        let (household_events, market): (Vec<_>, Vec<_>) = drawn
            .iter()
            .partition(|env| !env.variant.starts_with("MarketEvent::"));
        assert_eq!(market.len(), 5, "five market draws per month");
        assert!(
            drawn[household_events.len()..]
                .iter()
                .all(|env| env.variant == "MarketEvent::ReturnsObserved"),
            "the market's row follows the household's events"
        );
        let mut seen_deceased = false;
        for env in household_events {
            let is_cashflow = env.variant.starts_with("CashflowEvent::");
            let is_deceased = env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT;
            assert!(
                is_cashflow || is_deceased,
                "unexpected household event {}",
                env.variant
            );
            if is_deceased {
                seen_deceased = true;
            } else if is_cashflow {
                assert!(
                    !seen_deceased,
                    "disability CashflowEvent must not follow a MemberDeceased (order: \
                     disability before mortality)"
                );
            }
        }
    }

    #[test]
    fn init_path_deterministic_per_seed() {
        let chain = build_test_chain();
        let (log, _, _) = build_log();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let m = MarketState::empty();
        let c = CashflowState::empty();
        let pr = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 120);
        let view = SimView::new(&log, &portfolio, &m, &c, &pr, &household, &tax, &horizon);

        let a = chain.init_path(&view, 42);
        let b = chain.init_path(&view, 42);
        // Same seed → same death-month draws.
        let aa: Vec<_> = a
            .mortality
            .death_month_offset_by_member
            .values()
            .copied()
            .collect();
        let bb: Vec<_> = b
            .mortality
            .death_month_offset_by_member
            .values()
            .copied()
            .collect();
        assert_eq!(aa, bb);
    }

    /// The forced-move leg threads through the chain: with a `housing_*` rent
    /// stream in the log and a positive hazard, `init_path` discovers + tracks
    /// it and `fire` emits a `RecurringExpenseModified` re-strike. (The synthetic
    /// deck carries no `SYNTH_HOUSE_CAPGAIN`, so the level fold reads 0 and the
    /// re-strike is to the anchor — this asserts the WIRING, not the drift, which
    /// `forced_move`'s own unit tests cover.)
    #[test]
    fn forced_move_leg_fires_through_the_chain() {
        use cashflow::event::{CashflowEvent, Period};
        use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet};
        use cashflow::{Condition, CurrencyFacet, TaxFacet};
        use domain::currency::{Currency, USD};
        use domain::id::RecurringId;
        use rust_decimal::Decimal;

        let (mut log, _, alice) = build_log();
        // A housing rent stream (the plan-loader's housing_needs output).
        let rent = CashflowEvent::RecurringExpenseStarted {
            id: RecurringId::new(),
            category: "housing_family".into(),
            payer: alice,
            amount_per_period: Currency::<USD>::new(Decimal::new(4000, 0)),
            period: Period::Monthly,
            start: Date::from_ymd(2026, 1, 1).unwrap(),
            end: Some(Date::from_ymd(2050, 12, 31).unwrap()),
            facets: FacetBag {
                category: CategoryFacet::Essential,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::TaxFree,
                social_insurance: SocialInsuranceFacet::None,
                currency: CurrencyFacet::Cad,
            },
            condition: Condition::AnyMemberAlive(vec![alice]),
        };
        log.append(cashflow::codec::encode(
            &rent,
            EventId::new(),
            ts(2026, 1),
            ts(2026, 1),
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();

        // A near-certain monthly hazard so a move is drawn within the horizon.
        let chain = build_test_chain_with_forced_move(0.95);
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let portfolio = PortfolioState::new(500_000.0, 0.6);
        let m = MarketState::empty();
        let c = CashflowState::empty();
        let pr = PreferenceSnapshot::default();
        let tax = TaxState::default();
        let horizon = TimeRange::new(ts(2026, 1), 120);
        let view = SimView::new(&log, &portfolio, &m, &c, &pr, &household, &tax, &horizon);

        let mut state = chain.init_path(&view, 42);
        assert_eq!(
            state.forced_move.tracked_stream_count(),
            1,
            "the chain's forced-move leg discovers the housing_* stream"
        );

        let mut counter = 0u64;
        let mut restrikes = 0usize;
        for mo in 0..120u32 {
            let t = ts(2026 + (mo / 12) as i32, 1 + mo % 12);
            // A forced move is one of the month's draws, after it is decided.
            chain.opening(&view, &mut state, t, 42, &mut counter);
            let evs = chain.fire(&view, &mut state, t, 42, &mut counter);
            restrikes += evs
                .iter()
                .filter(|e| e.variant == "CashflowEvent::RecurringExpenseModified")
                .count();
        }
        assert!(
            restrikes > 0,
            "a 0.95/yr hazard over 10yr must re-strike the rent through the chain"
        );
    }
}
