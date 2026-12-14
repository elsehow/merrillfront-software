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
//! re-sampling.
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
use events::{EventEnvelope, EventLog};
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
    /// `openings[i]` is what turn `i` opened with (`SamplerChain::opening`),
    /// folded before the strategy decides; `emissions[i]` are its draws,
    /// fired after. Empty for a driver whose chain opens with nothing.
    #[serde(default)]
    pub openings: Vec<Vec<EventEnvelope>>,
}

impl FrozenDriver {
    /// A driver whose turns emit `emissions` as the production chain does:
    /// each opens with those known when its month opens
    /// ([`crate::mock::known_at_opening`]) and draws the rest.
    pub fn by_phase(seed: u64, turns: Vec<Timestamp>, emissions: Vec<Vec<EventEnvelope>>) -> Self {
        let (openings, emissions) = emissions
            .into_iter()
            .map(|turn| turn.into_iter().partition(crate::mock::known_at_opening))
            .unzip();
        Self {
            seed,
            turn_timestamps: turns,
            emissions,
            openings,
        }
    }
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
        let recorded = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let runner = MCRunner::new(
            Recording {
                chain,
                recorded: recorded.clone(),
            },
            turns.to_vec(),
        );
        Self::new(seeds.iter().map(|&seed| {
            recorded.lock().expect("capture record").clear();
            runner.run_path(prior, seed);
            let recorded = std::mem::take(&mut *recorded.lock().expect("capture record"));
            driver_from_record(recorded, seed)
        }))
    }

    pub fn drivers(&self) -> impl Iterator<Item = &FrozenDriver> {
        self.drivers.values()
    }

    pub fn driver(&self, seed: u64) -> Option<&FrozenDriver> {
        self.drivers.get(&seed)
    }
}

/// One turn of a capture run, as the chain emitted it.
struct Recorded {
    t: Timestamp,
    opening: Vec<EventEnvelope>,
    drawn: Vec<EventEnvelope>,
}

/// A chain that records what it opens each turn with and what it draws,
/// kept apart, so a replay opens and draws each turn as the live chain did.
struct Recording<C> {
    chain: C,
    recorded: std::sync::Arc<std::sync::Mutex<Vec<Recorded>>>,
}

impl<C: SamplerChain> SamplerChain for Recording<C> {
    type PathState = C::PathState;

    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        self.chain.init_path(view, seed)
    }

    fn opening(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let opening = self.chain.opening(view, state, t, seed, event_id_counter);
        self.recorded
            .lock()
            .expect("capture record")
            .push(Recorded {
                t,
                opening: opening.clone(),
                drawn: Vec::new(),
            });
        opening
    }

    fn fire(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let drawn = self.chain.fire(view, state, t, seed, event_id_counter);
        let mut recorded = self.recorded.lock().expect("capture record");
        let turn = recorded
            .last_mut()
            .expect("a month is drawn after it opens");
        assert_eq!(turn.t, t, "a month is drawn after it opens");
        turn.drawn = drawn.clone();
        drawn
    }
}

/// The driver a capture run recorded: every turn it fired, in order (the
/// runner breaks AFTER firing the last-death turn).
fn driver_from_record(recorded: Vec<Recorded>, seed: u64) -> FrozenDriver {
    assert!(!recorded.is_empty(), "capture path fired at least one turn");
    let mut driver = FrozenDriver {
        seed,
        turn_timestamps: Vec::with_capacity(recorded.len()),
        emissions: Vec::with_capacity(recorded.len()),
        openings: Vec::with_capacity(recorded.len()),
    };
    for turn in recorded {
        driver.turn_timestamps.push(turn.t);
        driver.openings.push(turn.opening);
        driver.emissions.push(turn.drawn);
    }
    driver
}

/// Per-path replay state: the turn cursor plus the capture→live map for
/// sampler-minted `RecurringId`s (see module docs).
pub struct ReplayCursor {
    turn: usize,
    id_map: BTreeMap<RecurringId, RecurringId>,
}

impl SamplerChain for ReplayChain {
    type PathState = ReplayCursor;

    fn opening(
        &self,
        view: &SimView,
        cursor: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let driver = &self.drivers[&seed];
        let i = cursor.turn;
        assert!(
            i < driver.turn_timestamps.len() && driver.turn_timestamps[i] == t,
            "ReplayChain: turn mismatch at cursor {i} (seed {seed}): this driver was \
             captured for a different (prior, turns, chain) than it is replaying under"
        );
        driver
            .openings
            .get(i)
            .into_iter()
            .flatten()
            .map(|captured| restamp(captured, view, &mut cursor.id_map, event_id_counter))
            .collect()
    }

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

    // Only recurring streams embed sampler-minted IDs. Copy other
    // payloads verbatim below. Decoding an accounting observation as a
    // plain cash flow would discard its source prices and exchange rate.
    if captured.variant.starts_with("CashflowEvent::Recurring") {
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
            | CashflowEvent::RecurringExpenseModified { id, .. }
            | CashflowEvent::RecurringExpenseStopped { id, .. } => {
                if let Some(n) = id_map.get(id) {
                    *id = *n;
                }
            }
            _ => unreachable!("expected a recurring cash flow"),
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
