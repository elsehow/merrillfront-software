//! Frozen driver — capture a seed's exogenous world once, replay it
//! byte-identically ([ADR 0073](../../../docs/architecture/decisions/0073-dual-backend-execution-strategy-view.md)
//! follow-on).
//!
//! The sampler chain's per-turn emissions are strategy-invariant for a fixed
//! `(prior log, chain, turns, seed)`: market / disability / unemployment
//! draws read only exogenous state, and mortality's death months are
//! pre-drawn at `init_path`. Under CRN (the same `[1..n]` seed set across
//! every BO trial of a study) each trial therefore re-pays identical
//! sampling work. A [`FrozenDriver`] captures one seed's emission stream
//! from a strategy-free run; [`ReplayChain`] is a [`SamplerChain`] that
//! re-emits it, so any strategy/trial can consume the same world without
//! re-sampling. This is also the kernel's input contract (ADR 0073).
//!
//! Two fields are NOT verbatim-replayable, and the replayer reconstructs
//! both exactly as a live chain would:
//!
//! - **`EventId`s** are stamped from the path-local counter, which
//!   interleaves sampler and strategy emissions — so the counter value at
//!   any turn is strategy-dependent. Replay re-stamps every envelope from
//!   the live counter (`EventId::from_path_local`), exactly as samplers do.
//! - **`MemberDeceased::wealth_at_death`** is read from the live portfolio
//!   at the pre-drawn death turn (`mortality.rs`) — strategy-dependent by
//!   construction. Replay decodes the captured death event, re-reads the
//!   balance from the live view, and re-encodes.
//! - **Sampler-minted `RecurringId`s** (EI benefit, scarred-wage
//!   re-employment, disability care, CPP-D streams) come from the SAME
//!   interleaved counter — `RecurringId::from_path_local(mixed_seed, c)`,
//!   one tick, minted just before the envelope id. Replay re-mints them
//!   from the live counter in the same order and carries an old→new map so
//!   later Stopped/Modified references resolve to the re-minted streams.
//!   Plan-log stream ids are never in the map and pass through untouched.
//!
//! Everything else — draw values, payloads, actors, timestamps, emission
//! order — is byte-identical to a live chain by construction. The parity
//! gate lives in `crates/scoring/tests/frozen_driver_parity.rs`: live-chain
//! and replay-chain paths must produce identical logs + portfolio state,
//! per strategy, across seeds.
//!
//! **Scope guard:** a driver is valid only for the exact
//! `(prior log, chain construction, turns, seed)` it was captured from.
//! [`ReplayChain::fire`] asserts the turn timestamps line up, which catches
//! horizon/anchor mismatches; distinguishing chain *configurations* (e.g.
//! an FX pin) is the caller's job — key any persistent cache on those
//! inputs.

use std::collections::BTreeMap;

use cashflow::event::CashflowEvent;
use domain::currency::{Currency, USD};
use domain::id::{EventId, RecurringId};
use domain::time::Timestamp;
use events::{Actor, EventEnvelope, EventLog, SystemActor};
use plan::HouseholdEvent;

use crate::runner::MCRunner;
use crate::sampler_chain::SamplerChain;
use crate::view::SimView;

/// One seed's captured exogenous world: the chain's emissions per turn, in
/// emission order. Envelope `id`s are capture-run artifacts and are
/// re-stamped at replay; `MemberDeceased` wealth is re-read at replay.
#[derive(Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct FrozenDriver {
    pub seed: u64,
    /// `turn_timestamps[i]` is the i-th turn the capture run fired;
    /// `emissions[i]` are that turn's chain envelopes (possibly empty).
    /// Covers exactly the fired prefix of the turn list — termination (last
    /// death or horizon end) is mortality-driven, hence identical for every
    /// strategy replaying this driver.
    pub turn_timestamps: Vec<Timestamp>,
    pub emissions: Vec<Vec<EventEnvelope>>,
}

/// A [`SamplerChain`] that replays captured drivers (one per seed).
///
/// Per-path state is the turn cursor; `fire` re-stamps `EventId`s from the
/// live counter and re-reads `MemberDeceased::wealth_at_death` from the
/// live view, exactly as the live chain would.
#[derive(Clone)]
pub struct ReplayChain {
    drivers: BTreeMap<u64, FrozenDriver>,
}

impl ReplayChain {
    pub fn new(drivers: impl IntoIterator<Item = FrozenDriver>) -> Self {
        Self {
            drivers: drivers.into_iter().map(|d| (d.seed, d)).collect(),
        }
    }

    /// Capture every seed's driver by running `chain` with `NoStrategy`
    /// (sampler emissions are strategy-invariant; see module docs), then
    /// build the replay chain. Consumes the live chain — replay fully
    /// replaces it for these `(prior, turns, seeds)`.
    pub fn capture<C: SamplerChain>(
        chain: C,
        prior: &EventLog,
        turns: &[Timestamp],
        seeds: &[u64],
    ) -> Self {
        let runner = MCRunner::new(chain, turns.to_vec());
        let prior_len = prior.iter().count();
        Self::new(seeds.iter().map(|&seed| {
            let result = runner.run_path(prior, seed);
            extract_driver(&result.log, prior_len, turns, seed)
        }))
    }

    pub fn drivers(&self) -> impl Iterator<Item = &FrozenDriver> {
        self.drivers.values()
    }

    pub fn driver(&self, seed: u64) -> Option<&FrozenDriver> {
        self.drivers.get(&seed)
    }
}

/// Partition a completed capture-path log into a [`FrozenDriver`]: the
/// sampler-actor envelopes appended during the path, grouped by turn.
fn extract_driver(
    log: &EventLog,
    prior_len: usize,
    turns: &[Timestamp],
    seed: u64,
) -> FrozenDriver {
    let mut by_turn: BTreeMap<Timestamp, Vec<EventEnvelope>> = BTreeMap::new();
    for env in log.iter().skip(prior_len) {
        if matches!(&env.actor, Actor::System(SystemActor::Sampler(_))) {
            by_turn
                .entry(env.occurred_at)
                .or_default()
                .push(env.clone());
        }
    }
    // The market sampler emits every fired turn, so the last sampler
    // emission marks the capture run's final turn (the runner breaks AFTER
    // firing the last-death turn).
    let last_fired = *by_turn
        .keys()
        .next_back()
        .expect("capture path fired at least one turn with sampler emissions");
    let fired: Vec<Timestamp> = turns
        .iter()
        .take_while(|t| **t <= last_fired)
        .copied()
        .collect();
    let emissions = fired
        .iter()
        .map(|t| by_turn.remove(t).unwrap_or_default())
        .collect();
    FrozenDriver {
        seed,
        turn_timestamps: fired,
        emissions,
    }
}

/// Per-path replay state: the turn cursor plus the capture→live map for
/// sampler-minted `RecurringId`s (see module docs).
pub struct ReplayCursor {
    turn: usize,
    id_map: BTreeMap<RecurringId, RecurringId>,
}

impl SamplerChain for ReplayChain {
    type PathState = ReplayCursor;

    fn init_path(&self, _view: &SimView, seed: u64) -> Self::PathState {
        assert!(
            self.drivers.contains_key(&seed),
            "ReplayChain: no captured driver for seed {seed}"
        );
        ReplayCursor {
            turn: 0,
            id_map: BTreeMap::new(),
        }
    }

    fn fire(
        &self,
        view: &SimView,
        cursor: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let driver = &self.drivers[&seed];
        let i = cursor.turn;
        cursor.turn += 1;
        assert!(
            i < driver.turn_timestamps.len() && driver.turn_timestamps[i] == t,
            "ReplayChain: turn mismatch at cursor {i} (seed {seed}): this driver was \
             captured for a different (prior, turns, chain) than it is replaying under"
        );
        driver.emissions[i]
            .iter()
            .map(|captured| restamp(captured, view, &mut cursor.id_map, event_id_counter))
            .collect()
    }
}

/// Reconstruct a captured envelope exactly as the live chain would emit it
/// this run: re-stamp the envelope `EventId` (and any payload-embedded
/// sampler-minted `RecurringId`) from the live counter, re-read
/// `MemberDeceased::wealth_at_death` from the live view. Samplers stamp ids
/// with their DOMAIN-MIXED seed (high 64 bits; rng_mix.rs), which is
/// strategy-invariant — so the captured seed-part is reused and only the
/// counter half is live.
fn restamp(
    captured: &EventEnvelope,
    view: &SimView,
    id_map: &mut BTreeMap<RecurringId, RecurringId>,
    event_id_counter: &mut u64,
) -> EventEnvelope {
    let mixed_seed = (captured.id.as_uuid().as_u128() >> 64) as u64;
    let next_id = |counter: &mut u64| {
        let c = *counter;
        *counter += 1;
        c
    };

    if captured.variant.starts_with("CashflowEvent::") {
        let mut ev = cashflow::codec::decode(captured).expect("captured cashflow envelope decodes");
        match &mut ev {
            // Sampler-minted stream ids: one counter tick, minted BEFORE the
            // envelope id (unemployment.rs / disability.rs emission order).
            CashflowEvent::RecurringIncomeStarted { id, .. }
            | CashflowEvent::RecurringExpenseStarted { id, .. } => {
                let minted = RecurringId::from_path_local(mixed_seed, next_id(event_id_counter));
                id_map.insert(*id, minted);
                *id = minted;
            }
            // References to streams: re-point at the re-minted id when the
            // stream was sampler-started in-path; plan-log ids pass through.
            CashflowEvent::RecurringIncomeStopped { id, .. }
            | CashflowEvent::RecurringIncomeModified { id, .. }
            | CashflowEvent::RecurringExpenseStopped { id, .. } => {
                if let Some(n) = id_map.get(id) {
                    *id = *n;
                }
            }
            // Any other sampler-emitted cashflow variant carries no minted
            // ids today; decode→encode below is a byte-stable round trip,
            // and the parity gate fails loudly if a future variant breaks
            // this assumption.
            _ => {}
        }
        let env_id = EventId::from_path_local(mixed_seed, next_id(event_id_counter));
        return cashflow::codec::encode(
            &ev,
            env_id,
            captured.occurred_at,
            captured.recorded_at,
            captured.actor.clone(),
        );
    }

    let id = EventId::from_path_local(mixed_seed, next_id(event_id_counter));
    if captured.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
        let ev = plan::codec::household::decode(captured)
            .expect("captured MemberDeceased envelope decodes");
        let HouseholdEvent::MemberDeceased {
            household, member, ..
        } = ev
        else {
            unreachable!("MemberDeceased variant decoded to a different event")
        };
        // Mirror mortality.rs's death-branch read exactly (ADR 0006
        // boundary: f64 → Currency<USD> via from_f64_retain; non-finite
        // falls back to zero).
        let wealth = Currency::<USD>::new(
            rust_decimal::Decimal::from_f64_retain(view.portfolio().balance_f64())
                .unwrap_or(rust_decimal::Decimal::ZERO),
        );
        return plan::codec::household::encode(
            &HouseholdEvent::MemberDeceased {
                household,
                member,
                wealth_at_death: wealth,
            },
            id,
            captured.occurred_at,
            captured.recorded_at,
            captured.actor.clone(),
        );
    }
    let mut env = captured.clone();
    env.id = id;
    env
}

/// A [`SamplerChain`] that is either the live chain or a replay — the
/// score-CLI seam (bead ve50): every monomorphized strategy arm wraps its
/// chain in this enum so batch mode can swap in a shared capture with zero
/// per-arm changes. `Live` is pure delegation (byte-identical to the bare
/// chain); `Replay` shares one capture across a whole trial batch.
pub enum DriverOrLive<C: SamplerChain> {
    Live(C),
    Replay(std::sync::Arc<ReplayChain>),
}

pub enum DriverOrLiveState<S> {
    Live(S),
    Replay(ReplayCursor),
}

impl<C: SamplerChain> SamplerChain for DriverOrLive<C> {
    type PathState = DriverOrLiveState<C::PathState>;

    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        match self {
            DriverOrLive::Live(c) => DriverOrLiveState::Live(c.init_path(view, seed)),
            DriverOrLive::Replay(r) => DriverOrLiveState::Replay(r.init_path(view, seed)),
        }
    }

    fn fire(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        match (self, state) {
            (DriverOrLive::Live(c), DriverOrLiveState::Live(s)) => {
                c.fire(view, s, t, seed, event_id_counter)
            }
            (DriverOrLive::Replay(r), DriverOrLiveState::Replay(s)) => {
                r.fire(view, s, t, seed, event_id_counter)
            }
            _ => unreachable!("DriverOrLive state/chain variant mismatch"),
        }
    }
}
