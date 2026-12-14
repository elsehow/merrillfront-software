//! `Sampler` — per-turn world-fact emitter with per-path precomputed state.
//!
//! At the start of each path, `init_path(view, seed)` builds the
//! `PathState` — pre-drawn indices, RNG, regime Markov state, or `()` for
//! stateless samplers. Per turn, `sample(view, &mut state, t, seed)` reads
//! and updates that state to emit events for turn `t`.
//!
//! Structurally symmetric with `Strategy::act` (lands Phase 1d.4) modulo the
//! return type — both consume a prior log per turn; Sampler returns world
//! facts (`Vec<EventEnvelope>`); Strategy returns typed decisions
//! (`Vec<Action>`). See canonical doc § Simulation primitive +
//! [ADR 0003](../../../docs/architecture/decisions/0003-strategy-sampler-per-path-state.md).
//!
//! Concrete impls: `MockSampler` (this crate, Phase 1b),
//! `BlockBootstrapSampler` (Phase 1c), regime + hazard marginals (Phase 5).
//!
//! **Object safety.** The associated type makes this trait NOT object-safe;
//! `Box<dyn Sampler>` will not compile. Composition of multiple samplers
//! into a chain is handled by `SamplerChain` (Phase 1d.3) rather than a
//! `Vec<Box<dyn Sampler>>` runtime collection.

use crate::view::SimView;
use domain::time::Timestamp;
use events::EventEnvelope;

/// Emit events for a path, with per-path precomputed state.
///
/// Implementations must be **deterministic in `(prior, seed)`** at
/// `init_path` and in `(prior, state, t, seed)` at `sample` — same inputs
/// return a byte-identical result. RNG state for stateful samplers lives in
/// `PathState`, constructed in `init_path` from `seed`; subsequent `sample`
/// calls advance the RNG state in place via `&mut state`.
///
/// Stateless samplers use `type PathState = ();` and an empty `init_path`.
///
/// **Causality discipline (sampler-internal):** when emitting an event at
/// time `t`, only project `prior` at cutoff `≤ t`. The framework doesn't
/// enforce this; samplers do. Look-ahead leaks make sampled paths
/// inconsistent with lived-log semantics.
///
/// # Determinism contract (load-bearing — goldens depend on it)
///
/// Determinism bugs here are the worst kind: nondeterministic, golden-breaking,
/// and stack-traceless. The following rules are part of the trait's contract and
/// every multi-member, RNG-driven impl MUST honour them. They were previously
/// re-explained inline in each hazard sampler ([`crate::mortality`],
/// [`crate::disability`], [`crate::unemployment`]); they are stated here once so
/// new samplers inherit them.
///
/// 1. **Canonical member order.** Any per-member draw loop MUST iterate members
///    in the canonical order — `household.sorted_alive_member_ids()` — NOT a
///    `HashMap`/`HashSet` iteration order. The iteration order is itself
///    draw-affecting (the RNG advances across members), so a hash-randomized
///    order would silently change every draw downstream of the first member.
///
/// 2. **RNG advances in canonical member order.** Seed each draw stream once per
///    path (in `init_path`, from the path `seed`) and let it advance NATURALLY
///    as the sorted member loop consumes draws. Do not re-seed per member, and
///    do not reorder the loop relative to the RNG. Output goes into a sorted
///    container (`BTreeMap`) so the *emitted* order is canonical regardless of
///    draw order.
///
/// 3. **Per-path seeds are domain-mixed in one place.** When composed under
///    [`crate::joint_mc::JointMCSamplerChain`], each sampler receives
///    `seed ^ <SAMPLER>_DOMAIN_MIX`; those constants — and the frozen-value
///    contract plus mortality's intentional no-per-draw-mix "raw-seed"
///    exception — live in [`crate::rng_mix`]. Never inline a new domain-mix
///    constant; add it there.
///
/// 4. **Deterministic in the seed.** As stated above, `init_path` is a pure
///    function of `(prior, seed)` and `sample` of `(prior, state, t, seed)`.
pub trait Sampler {
    /// Per-path scratch and precomputed state.
    type PathState: Send;

    /// Construct the per-path state once at the start of each path. Called
    /// by `MCRunner::run_path` before the per-turn loop. Receives a
    /// `SimView` over the prior log and the path seed.
    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState;

    /// Emit events for turn `t`. Reads state through `view` (which sees
    /// the accumulated log up to this turn) and may mutate `state`
    /// (advance RNG, update position, etc.). Receives the per-turn seed;
    /// stateful samplers typically draw from their carried RNG and ignore
    /// this argument.
    ///
    /// `event_id_counter` is a per-path monotonic counter the sampler
    /// post-increments and packs with `seed` via
    /// `EventId::from_path_local(seed, counter)` to stamp each emitted
    /// envelope's `EventId`. Cheaper than UUID v7 (no entropy syscall,
    /// no timestamp read) and globally unique across paths so long as
    /// seeds are.
    fn sample(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope>;

    /// Emit what is known when month `t` opens, before its draws: only
    /// functions of earlier months' draws, such as the level an exchange
    /// rate closed the month before at. The runner folds these before the
    /// strategy decides, and fires [`Self::sample`] only after it has. The
    /// default emits nothing.
    fn opening(
        &self,
        _view: &SimView,
        _state: &mut Self::PathState,
        _t: Timestamp,
        _seed: u64,
        _event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        Vec::new()
    }
}
