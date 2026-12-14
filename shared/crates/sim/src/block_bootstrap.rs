//! `BlockBootstrapSampler` — historical block-bootstrap of monthly returns.
//!
//! Replicates upstream `bengmathew/tpaw`'s `generate_sampling_indices`
//! algorithm byte-for-byte at the index level. Same seed + block params +
//! historical-series length → same `Vec<u32>` of indices.
//!
//! **Per-path state via `BlockBootstrapPathState`.** Built once at
//! `init_path` from the path seed; lazily grows the index vector as later
//! turns are sampled. No `Mutex` or `HashMap` — `PathState` is per-path,
//! single-threaded by construction.

use rand::Rng;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

/// Compute the block-bootstrap index sequence for a single run.
///
/// Byte-identical to upstream `bengmathew/tpaw`'s
/// `generate_sampling_indices` for `SamplingSpec::MonteCarlo` with one run,
/// given the same `(seed, block_size, stagger, num_months, series_len)`.
///
/// **Stagger discipline:** caller is responsible for translating any
/// run-index-derived stagger (TPAW's `stagger_run_starts: bool` mode) into a
/// concrete `stagger` value. Phase 1c callers always pass `stagger = 0`.
pub fn block_bootstrap_indices(
    seed: u64,
    block_size: u32,
    stagger: u32,
    num_months: u32,
    series_len: u32,
) -> Vec<u32> {
    let mut rng = ChaCha8Rng::seed_from_u64(seed);
    let mut indices = Vec::with_capacity(num_months as usize);

    // Mirrors upstream: initial pre-loop draw + stagger burn + main emit loop.
    // The initial draw is observable in the RNG state even when block_pos
    // overwrites block_start at month 0 — preserving byte-identity requires
    // making the draw.
    let mut block_pos: u32 = 0;
    let mut block_start: u32 = rng.gen_range(0..series_len);

    for _ in 0..stagger {
        block_pos += 1;
        if block_pos >= block_size {
            block_pos = 0;
            block_start = rng.gen_range(0..series_len);
        }
    }

    for _ in 0..num_months {
        if block_pos == 0 {
            block_start = rng.gen_range(0..series_len);
        }
        indices.push((block_start + block_pos) % series_len);
        block_pos += 1;
        if block_pos >= block_size {
            block_pos = 0;
        }
    }

    indices
}

/// Recenter monthly real returns at a declared annual geometric mean.
/// `drag` is an explicit annual charge; detailed tax callers pass zero.
pub fn recentered_returns(series: &[f64], annual: f64, drag: f64) -> Vec<f64> {
    assert!(!series.is_empty() && annual > -1.0 && (0.0..1.0).contains(&drag));
    let mean_log = series.iter().map(|r| r.ln_1p()).sum::<f64>() / series.len() as f64;
    let shift = annual.ln_1p() / 12.0 - mean_log + (1.0 - drag).ln() / 12.0;
    series
        .iter()
        .map(|r| (r.ln_1p() + shift).exp_m1())
        .collect()
}

// ---- Sampler wrapper ------------------------------------------------------

use crate::sampler::Sampler;
use crate::view::SimView;
use domain::id::EventId;
use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope, SamplerId, SystemActor};
use market::observation::{AssetId, MarketObservation};
use std::collections::HashMap;
use std::sync::Arc;

mod anchored_level;
use anchored_level::AnchoredLevel;
pub(crate) use anchored_level::level_change_rows;

/// Levels known when a month opens: the level each closed the month before
/// at. Emitted by the opening, before the month is decided; never the month's
/// own row.
pub const OPENING_LEVELS: [&str; 2] = [
    "SYNTH_CADUSD",
    crate::global_developed::CA_NOMINAL_GOVERNMENT_RATE,
];

/// A closure deriving one leg's value from a *sampled* source column's
/// `(prior, current)` values. `Send + Sync` so the sampler stays shareable
/// across MC path threads.
pub type DeriveFn = Arc<dyn Fn(ReturnRate, ReturnRate) -> ReturnRate + Send + Sync>;

/// One output leg of the sampler — emitted as one `ReturnsObserved` event per
/// turn. The sampler holds an **ordered list** of these (ADR 0053); `N` is
/// implicit (`columns.len()`), not a const or tuple arity. Emission order is
/// list order, which is what fixes the per-turn `EventId` sequence and
/// therefore the goldens.
#[derive(Clone)]
pub enum Column {
    /// Read straight from the historical series at the shared turn index.
    /// Every `Sampled` column reads the SAME index per turn → ADR 0029
    /// coherence (joint dependence across legs holds by construction).
    Sampled {
        symbol: Symbol,
        /// One value per historical month; length must match every other
        /// `Sampled` column (the shared index addresses all of them).
        series: Vec<ReturnRate>,
    },
    /// Computed from a *sampled* `source` column's `(prior, current)` values.
    /// `SYNTH_TIPS` is the first instance (derived from `real_rate`). `source`
    /// is a `Symbol` resolved to a column index at construction — never a raw
    /// positional index (which would silently rewire on reorder). A `source`
    /// naming a `Derived` column is rejected (derived-on-derived is out of
    /// scope per ADR 0053).
    Derived {
        symbol: Symbol,
        source: Symbol,
        derive: DeriveFn,
    },
}

/// Construction-resolved [`Column`]: a `Derived` column's `source` `Symbol`
/// has been resolved to the (validated `Sampled`) source's column index.
enum ResolvedColumn {
    Sampled {
        symbol: Symbol,
        series: Vec<ReturnRate>,
    },
    Derived {
        symbol: Symbol,
        source_idx: usize,
        derive: DeriveFn,
    },
}

impl ResolvedColumn {
    fn symbol(&self) -> &Symbol {
        match self {
            ResolvedColumn::Sampled { symbol, .. } | ResolvedColumn::Derived { symbol, .. } => {
                symbol
            }
        }
    }
}

/// Per-path state for `BlockBootstrapSampler`. Holds the pre-drawn index
/// sequence (computed in `init_path` from the path seed) plus the seed
/// itself (kept so that lazy growth in `sample` recomputes from the same
/// starting point — recomputation is byte-identical to extension).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct BlockBootstrapPathState {
    /// Indices into the historical series, one per turn. May start empty
    /// and grow as `sample` is called for later turns.
    pub indices: Vec<u32>,
    /// The path seed used to construct `indices`. Needed for lazy growth.
    pub seed: u64,
    /// Previous turn's per-column values (one entry per column), so a
    /// `Derived` column can compute `derive(prior[source], curr[source])`.
    /// `None` at the first turn (no prior month) → every `Derived` column
    /// emits `ReturnRate::zero()`. Generalizes the old single
    /// `prior_real_rate` to one entry per column.
    prior: Option<Vec<ReturnRate>>,
    /// Reused scratch buffer (`len == columns.len()`) holding this turn's
    /// per-column values. Reused across turns so `sample` does not
    /// heap-allocate per turn per path — preserving the v1.0.9 no-realloc
    /// property the old `(ReturnRate, …)` tuple-copy gave us.
    scratch: Vec<ReturnRate>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    next_anchored_turn: Option<u32>,
    /// The last turn opened ([`Sampler::opening`]); a turn is sampled only
    /// once it has opened.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    opened: Option<u32>,
}

/// `Sampler` that emits `MarketEvent::ReturnsObserved` events via historical
/// block-bootstrap, one event per [`Column`] per turn. The canonical
/// [`new`](Self::new) construction yields six columns in legacy emission order
/// — stocks, bonds, real_rate, inflation, SYNTH_TIPS, SYNTH_CADUSD — but the
/// sampler itself is general over an ordered `Vec<Column>` (ADR 0053): every
/// `Sampled` column reads ONE shared `hist_idx` per turn (so joint dependence
/// holds by construction, ADR 0029), and each `Derived` column computes from a
/// sampled source's `(prior, current)` values (SYNTH_TIPS via
/// `synth_tips::synth_tips_return`; SYNTH_CADUSD is a `Sampled` real-FX level,
/// bead 1th / ADR 0054, co-moving with equity via the shared index).
///
/// Construction fixes the columns, block size, stagger, and the calendar
/// anchor for turn 0; `sample(&mut state, t, …)` derives `turn_idx` from
/// `t.months_since(anchor)`.
///
/// Emits a payload of [`market::MarketEvent::ReturnsObserved`] wrapped in an
/// envelope stamped with `Actor::System(SystemActor::Sampler(SamplerId(...)))`.
///
/// **ADR 0040 / v2.0.0:** [`new`](Self::new) ingests
/// [`Vec<MarketObservation>`](market::observation::MarketObservation) — the
/// decomposed shape — reducing each observation's equity/bond legs to scalar
/// f32 totals (`(dividend_yield + interest_yield + price_appreciation) as f32`)
/// pre-converted to the Decimal-backed [`ReturnRate`], and reading the macro /
/// FX-level legs straight from `Decimal`. The reduction is bit-identical to the
/// legacy `HistoricalReturnQuadruple` path by `v7_derivation_parity`, so
/// goldens stay byte-stable.
///
/// **v1.0.9 perf:** each column's series is pre-converted to `ReturnRate` at
/// construction, and `sample()` copies into a reused per-path `scratch` buffer
/// rather than running `Decimal::from_f32_retain` per turn per path.
pub struct BlockBootstrapSampler {
    /// The ordered output legs (ADR 0053). `Sampled` columns each carry their
    /// own pre-converted series (all the same length, addressed by the shared
    /// turn index); `Derived` columns carry their resolved source index + a
    /// derivation closure. Emission iterates this list in order, which fixes
    /// the `EventId` sequence and therefore the goldens.
    columns: Vec<ResolvedColumn>,
    /// Length of the historical series (== every `Sampled` column's series
    /// length, cast to `u32`). Cached because `block_bootstrap_indices` wants
    /// u32.
    series_len: u32,
    block_size: u32,
    stagger: u32,
    anchor: Timestamp,
    sampler_id: SamplerId,
    anchored_level: Option<AnchoredLevel>,
    /// The level columns known when a month opens (the exchange rate and the
    /// government rate a mortgage is struck at, [`OPENING_LEVELS`]), in
    /// column order. They are emitted by [`Sampler::opening`], not with the
    /// month's draws (see there).
    opening_levels: Vec<usize>,
}

impl BlockBootstrapSampler {
    pub(crate) fn validate_checkpoint(
        &self,
        state: &BlockBootstrapPathState,
        seed: u64,
        last_turn: Option<Timestamp>,
    ) -> Result<(), &'static str> {
        self.validate_anchored_checkpoint(state, last_turn)?;
        if state.seed != seed
            || state.scratch.len() != self.columns.len()
            || state.indices.iter().any(|row| *row >= self.series_len)
            || state
                .prior
                .as_ref()
                .is_some_and(|row| row.len() != self.columns.len())
        {
            return Err("bootstrap checkpoint seed, rows or columns differ");
        }
        match (last_turn, &state.prior) {
            (None, None) if state.scratch.iter().all(|r| *r == ReturnRate::zero()) => Ok(()),
            (Some(at), Some(prior)) if at >= self.anchor => {
                let row = *state
                    .indices
                    .get(at.months_since(self.anchor) as usize)
                    .ok_or("bootstrap checkpoint lacks its completed row")?
                    as usize;
                let turn = at.months_since(self.anchor);
                if prior != &state.scratch
                    || state.opened != Some(turn)
                    || self.columns.iter().enumerate().any(|(index, column)| {
                        matches!(column, ResolvedColumn::Sampled { series, .. }
                        if !self.opens(index) && series[row] != prior[index])
                    })
                    || self.opening_levels.iter().any(|&column| {
                        self.anchored_level
                            .as_ref()
                            .is_none_or(|a| a.column != column)
                            && prior[column]
                                != self.unanchored_opening(column, &state.indices, turn)
                    })
                {
                    return Err("bootstrap checkpoint prior values differ from its completed row");
                }
                Ok(())
            }
            _ => Err("bootstrap checkpoint has a different completed boundary"),
        }
    }
    /// Canonical six-leg construction from the decomposed
    /// [`MarketObservation`] series (ADR 0040). Builds, in legacy emission
    /// order, four `Sampled` columns (stocks, bonds, real_rate, inflation), a
    /// `Derived` SYNTH_TIPS leg (from real_rate), and a `Sampled` SYNTH_CADUSD
    /// real-FX level leg, then delegates to [`from_columns`](Self::from_columns).
    /// Output is byte-identical to the pre-column-list wrapper: same series
    /// reductions, same emission order, same `EventId` sequence.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        observations: Vec<MarketObservation>,
        block_size: u32,
        stagger: u32,
        stocks_symbol: Symbol,
        bonds_symbol: Symbol,
        real_rate_symbol: Symbol,
        inflation_symbol: Symbol,
        synth_tips_symbol: Symbol,
        cad_usd_symbol: Symbol,
        anchor: Timestamp,
        sampler_id: SamplerId,
    ) -> Self {
        let columns = canonical_columns(
            &observations,
            block_size,
            stocks_symbol,
            bonds_symbol,
            real_rate_symbol,
            inflation_symbol,
            synth_tips_symbol,
            cad_usd_symbol,
        );
        Self::from_columns(columns, block_size, stagger, anchor, sampler_id)
    }

    /// Canonical construction **plus** a 7th `Sampled` leg: the Canadian REAL
    /// short rate (`CAD_SHORT_RATE`, bead s71e). Builds the same six legacy
    /// columns as [`new`](Self::new) in the same order — so the first six
    /// emissions per turn (and their `EventId` sequence / goldens) are
    /// byte-identical — then APPENDS the CAD short rate as a `Sampled` column
    /// read from `obs.macros.cad_short_rate` at the SAME shared `hist_idx`
    /// (ADR 0029 coherence: it co-moves with equity / FX / `real_rate`). The
    /// leg is a real annualized rate-like LEVEL (NOT a return), exactly like
    /// the FX leg (ADR 0054); it feeds the FX-hedge CAD-cash bucket return
    /// (bead sa3m) and CAD SPIA pricing (bead 7l0y).
    ///
    /// Kept separate from [`new`](Self::new) so the canonical six-leg callers
    /// and their goldens are untouched: opting into the CAD short rate is an
    /// explicit construction choice, mirroring how SYNTH_CADUSD was an
    /// additive leg rather than a rewrite of the existing emission sequence.
    #[allow(clippy::too_many_arguments)]
    pub fn new_with_cad_short_rate(
        observations: Vec<MarketObservation>,
        block_size: u32,
        stagger: u32,
        stocks_symbol: Symbol,
        bonds_symbol: Symbol,
        real_rate_symbol: Symbol,
        inflation_symbol: Symbol,
        synth_tips_symbol: Symbol,
        cad_usd_symbol: Symbol,
        cad_short_rate_symbol: Symbol,
        anchor: Timestamp,
        sampler_id: SamplerId,
    ) -> Self {
        let mut columns = canonical_columns(
            &observations,
            block_size,
            stocks_symbol,
            bonds_symbol,
            real_rate_symbol,
            inflation_symbol,
            synth_tips_symbol,
            cad_usd_symbol,
        );
        // Macro-level leg: read the `Decimal` DIRECTLY (NOT through
        // `f32_to_return_rate`), like the `cad_usd` / `real_rate` legs.
        // `cad_short_rate` is the CAD real annualized short-rate LEVEL
        // (bead s71e): emitted verbatim, co-moving with equity via the
        // shared index.
        let cad_short_rate: Vec<ReturnRate> = observations
            .iter()
            .map(|obs| ReturnRate::new(obs.macros.cad_short_rate.value()))
            .collect();
        columns.push(Column::Sampled {
            symbol: cad_short_rate_symbol,
            series: cad_short_rate,
        });
        Self::from_columns(columns, block_size, stagger, anchor, sampler_id)
    }

    /// Canonical construction **plus** a 7th `Sampled` leg: the Canadian REAL
    /// long rate (`CAD_LONG_RATE`, bead eopk). Builds the same six legacy
    /// columns as [`new`](Self::new) in the same order — so the first six
    /// emissions per turn (and their `EventId` sequence / goldens) are
    /// byte-identical — then APPENDS the CAD long rate as a `Sampled` column
    /// read from `obs.macros.cad_long_rate` at the SAME shared `hist_idx`
    /// (ADR 0029 coherence: it co-moves with equity / FX / `real_rate`). The
    /// leg is a real annualized rate-like LEVEL (NOT a return), exactly like
    /// the FX leg (ADR 0054) and the sibling CAD short-rate leg (bead s71e);
    /// it is reserved for CAD-denominated long-horizon discounting follow-ons
    /// (pricing route deferred).
    ///
    /// Kept separate from [`new`](Self::new) — and parallel to
    /// [`new_with_cad_short_rate`](Self::new_with_cad_short_rate) — so the
    /// canonical six-leg callers and their goldens are untouched: opting into
    /// the CAD long rate is an explicit construction choice, mirroring how
    /// SYNTH_CADUSD / CAD_SHORT_RATE were additive legs rather than a rewrite
    /// of the existing emission sequence.
    #[allow(clippy::too_many_arguments)]
    pub fn new_with_cad_long_rate(
        observations: Vec<MarketObservation>,
        block_size: u32,
        stagger: u32,
        stocks_symbol: Symbol,
        bonds_symbol: Symbol,
        real_rate_symbol: Symbol,
        inflation_symbol: Symbol,
        synth_tips_symbol: Symbol,
        cad_usd_symbol: Symbol,
        cad_long_rate_symbol: Symbol,
        anchor: Timestamp,
        sampler_id: SamplerId,
    ) -> Self {
        let mut columns = canonical_columns(
            &observations,
            block_size,
            stocks_symbol,
            bonds_symbol,
            real_rate_symbol,
            inflation_symbol,
            synth_tips_symbol,
            cad_usd_symbol,
        );
        // Macro-level leg: read the `Decimal` DIRECTLY (NOT through
        // `f32_to_return_rate`), like the `cad_usd` / `real_rate` /
        // `cad_short_rate` legs. `cad_long_rate` is the CAD real annualized
        // long-rate LEVEL (bead eopk): emitted verbatim, co-moving with equity
        // via the shared index.
        let cad_long_rate: Vec<ReturnRate> = observations
            .iter()
            .map(|obs| ReturnRate::new(obs.macros.cad_long_rate.value()))
            .collect();
        columns.push(Column::Sampled {
            symbol: cad_long_rate_symbol,
            series: cad_long_rate,
        });
        Self::from_columns(columns, block_size, stagger, anchor, sampler_id)
    }

    /// General constructor (ADR 0053): build a sampler from an ordered list of
    /// [`Column`]s. `N` is `columns.len()`. Every `Derived` column's `source`
    /// is resolved here to the index of its `Sampled` source; a `source`
    /// naming a `Derived` column (or an unknown symbol) panics — derived-on-
    /// derived chains are out of scope. All `Sampled` columns must share one
    /// series length (the shared turn index addresses all of them).
    pub fn from_columns(
        columns: Vec<Column>,
        block_size: u32,
        stagger: u32,
        anchor: Timestamp,
        sampler_id: SamplerId,
    ) -> Self {
        assert!(block_size > 0, "block_size must be positive");
        assert!(!columns.is_empty(), "sampler requires at least one column");

        // Series length comes from the `Sampled` columns; they must all agree
        // (one shared `hist_idx` per turn addresses every one of them).
        let mut series_len: Option<usize> = None;
        for col in &columns {
            if let Column::Sampled { series, .. } = col {
                match series_len {
                    None => series_len = Some(series.len()),
                    Some(len) => assert_eq!(
                        series.len(),
                        len,
                        "all Sampled columns must share one series length"
                    ),
                }
            }
        }
        let series_len = series_len.expect("sampler requires at least one Sampled column");
        assert!(series_len > 0, "historical observations must be non-empty");

        // Resolve each `Derived` column's `source` Symbol to a column index.
        // The lookup map holds ONLY `Sampled` columns, so a source naming a
        // `Derived` column (or an unknown symbol) is rejected here.
        let source_indices: Vec<Option<usize>> = {
            let sampled_idx: HashMap<&str, usize> = columns
                .iter()
                .enumerate()
                .filter_map(|(i, c)| match c {
                    Column::Sampled { symbol, .. } => Some((symbol.as_str(), i)),
                    Column::Derived { .. } => None,
                })
                .collect();
            columns
                .iter()
                .map(|c| match c {
                    Column::Derived { source, symbol, .. } => {
                        Some(*sampled_idx.get(source.as_str()).unwrap_or_else(|| {
                            panic!(
                                "Derived column {:?} sources {:?}, which is not a Sampled \
                                 column (derived-on-derived is out of scope)",
                                symbol.as_str(),
                                source.as_str()
                            )
                        }))
                    }
                    Column::Sampled { .. } => None,
                })
                .collect()
        };

        let resolved: Vec<ResolvedColumn> = columns
            .into_iter()
            .zip(source_indices)
            .map(|(col, src)| match col {
                Column::Sampled { symbol, series } => ResolvedColumn::Sampled { symbol, series },
                Column::Derived { symbol, derive, .. } => ResolvedColumn::Derived {
                    symbol,
                    source_idx: src.expect("Derived column has a resolved source index"),
                    derive,
                },
            })
            .collect();

        let opening_levels = (0..resolved.len())
            .filter(|&column| {
                matches!(&resolved[column], ResolvedColumn::Sampled { symbol, .. }
                    if OPENING_LEVELS.contains(&symbol.as_str()))
                    && !resolved.iter().any(|c| {
                        matches!(c, ResolvedColumn::Derived { source_idx, .. } if *source_idx == column)
                    })
            })
            .collect();
        Self {
            columns: resolved,
            series_len: series_len as u32,
            block_size,
            stagger,
            anchor,
            sampler_id,
            anchored_level: None,
            opening_levels,
        }
    }

    /// Grow `state.indices` to cover at least `up_to` turns (inclusive).
    ///
    /// v1.0.6 perf: `init_path` now pre-computes the full horizon-length
    /// index vector, so this is a no-op in the common case (indices vec is
    /// already long enough). Kept as a fallback in case a later phase emits
    /// turns past the initially-known horizon.
    fn ensure_indices(&self, state: &mut BlockBootstrapPathState, up_to: u32) {
        if state.indices.len() as u32 > up_to {
            return;
        }
        let needed = up_to + 1;
        state.indices = block_bootstrap_indices(
            state.seed,
            self.block_size,
            self.stagger,
            needed,
            self.series_len,
        );
    }

    /// Mean of the `Sampled` column at `idx` across the full window.
    /// Panics if `idx` is out of range or names a `Derived` column (whose
    /// mean is path-dependent, not a series statistic).
    fn sampled_mean(&self, idx: usize) -> ReturnRate {
        if let Some(anchor) = &self.anchored_level {
            if anchor.column == idx {
                return ReturnRate::new(anchor.initial);
            }
        }
        match &self.columns[idx] {
            ResolvedColumn::Sampled { series, .. } => {
                let n = rust_decimal::Decimal::from(series.len() as i64);
                let sum: rust_decimal::Decimal = series.iter().map(|r| r.value()).sum();
                ReturnRate::new(sum / n)
            }
            ResolvedColumn::Derived { .. } => {
                panic!("column {idx} is Derived; its mean is path-dependent")
            }
        }
    }

    /// Mean of the real_rate leg across the full bootstrapped window. Valid for
    /// samplers built via [`new`](Self::new) (standard layout — real_rate is
    /// column 2). Used by downstream consumers (e.g. AnnuityPolicy) as the
    /// bootstrap-coherent forward expectation per ADR 0029.
    pub fn historical_mean_real_rate(&self) -> ReturnRate {
        self.sampled_mean(2)
    }

    /// Mean of the inflation leg across the full bootstrapped window. Valid for
    /// samplers built via [`new`](Self::new) (standard layout — inflation is
    /// column 3).
    pub fn historical_mean_inflation(&self) -> ReturnRate {
        self.sampled_mean(3)
    }

    /// Mean of the CAD/USD real-FX **level** leg across the full bootstrapped
    /// window (bead 1th). Valid for samplers built via [`new`](Self::new)
    /// (standard layout — SYNTH_CADUSD is column 5). The per-path realized rate
    /// from `MarketState::latest(SYNTH_CADUSD)` is preferred where available.
    pub fn historical_mean_cad_usd(&self) -> ReturnRate {
        self.sampled_mean(5)
    }
}

impl crate::runner::checkpoint::CheckpointChain for BlockBootstrapSampler {
    type Archive = BlockBootstrapPathState;
    fn capture(
        &self,
        state: &Self::Archive,
        context: &crate::runner::checkpoint::Context<'_>,
    ) -> Result<Self::Archive, String> {
        self.validate_checkpoint(state, context.seed, context.last_turn)?;
        Ok(state.clone())
    }
    fn restore(
        &self,
        saved: &Self::Archive,
        context: &crate::runner::checkpoint::Context<'_>,
    ) -> Result<Self::Archive, String> {
        self.validate_checkpoint(saved, context.seed, context.last_turn)?;
        Ok(saved.clone())
    }
}

impl Sampler for BlockBootstrapSampler {
    type PathState = BlockBootstrapPathState;

    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        // v1.0.6 perf: pre-compute the full index sequence once at path init
        // using the horizon length the view supplies. Prior behavior grew the
        // vec lazily by regenerating from-seed each turn — that's O(N²) total
        // over the horizon because each grow regenerates from index 0. The
        // v1.0.5 profile showed this at 6.5% of serial samples.
        //
        // `block_bootstrap_indices` is deterministic in (seed, block_size,
        // stagger, num_months, series_len). Pre-computing with `num_months =
        // horizon.len_months` produces byte-identical indices vs the lazy
        // grow-to-N path because the function reseeds ChaCha8 from the same
        // seed on each call.
        let num_months = view.horizon().len_months;
        let indices = block_bootstrap_indices(
            seed,
            self.block_size,
            self.stagger,
            num_months,
            self.series_len,
        );
        BlockBootstrapPathState {
            indices,
            seed,
            prior: None,
            scratch: vec![ReturnRate::zero(); self.columns.len()],
            next_anchored_turn: self.anchored_level.as_ref().map(|_| 0),
            opened: None,
        }
    }

    /// The level the exchange rate opens month `t` at, before the month is
    /// drawn: the level the month before closed at, a function of earlier
    /// rows only (an anchored level compounds their changes from its
    /// observed opening). The month's own row is drawn by [`Self::sample`],
    /// whose returns the rate's change over the month then pairs with, at
    /// the next opening.
    fn opening(
        &self,
        _view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let turn_idx = t.months_since(self.anchor);
        assert!(
            state.opened.is_none_or(|last| last < turn_idx),
            "a month opens once"
        );
        self.ensure_indices(state, turn_idx);
        state.opened = Some(turn_idx);
        if self.anchored_level.is_some() {
            self.sample_anchored_level(state, turn_idx);
        }
        let actor = Actor::System(SystemActor::Sampler(self.sampler_id.clone()));
        self.opening_columns()
            .into_iter()
            .map(|column| {
                if self
                    .anchored_level
                    .as_ref()
                    .is_none_or(|a| a.column != column)
                {
                    state.scratch[column] =
                        self.unanchored_opening(column, &state.indices, turn_idx);
                }
                let payload = market::MarketEvent::ReturnsObserved {
                    symbol: self.columns[column].symbol().clone(),
                    return_: state.scratch[column],
                };
                let id = EventId::from_path_local(seed, *event_id_counter);
                *event_id_counter += 1;
                market::codec::encode(&payload, id, t, t, actor.clone())
            })
            .collect()
    }

    fn sample(
        &self,
        _view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let turn_idx = t.months_since(self.anchor);
        assert_eq!(
            state.opened,
            Some(turn_idx),
            "a month is drawn only once it has opened"
        );
        self.ensure_indices(state, turn_idx);
        // safe: ensure_indices guarantees state.indices.len() > turn_idx, and
        // every index is computed `% series_len` (series_len > 0 by the
        // constructor assert), so both this slice read and the per-column
        // `series[hist_idx]` reads below are in bounds for any turn.
        let hist_idx = state.indices[turn_idx as usize] as usize;

        // Pass 1: every `Sampled` column reads the SHARED `hist_idx` from its
        // own series into the reused scratch buffer (ADR 0029 coherence — one
        // index per turn across all sampled legs).
        for (i, col) in self.columns.iter().enumerate() {
            if let ResolvedColumn::Sampled { series, .. } = col
                && !self.opens(i)
            {
                state.scratch[i] = series[hist_idx];
            }
        }
        // Pass 2: every `Derived` column resolves from its sampled source's
        // `(prior, current)` values. At t=0 there is no prior month → emit
        // `ReturnRate::zero()` (the SYNTH_TIPS sentinel for "no observation
        // yet"; consumers ignore it or treat zero as a benign no-op). The
        // source is always a `Sampled` column (derived-on-derived rejected at
        // construction), so it is already filled by pass 1.
        //
        // SEAM SEMANTICS (tk merrillfront-ya5h): a `Derived` value is a
        // difference (`curr − prior`) over the SAMPLED source. At a block
        // boundary the prior turn's index and this turn's index come from
        // non-contiguous history (a fresh `block_start` was drawn — see the
        // `block_pos == 0` branch in `block_bootstrap_indices`), so the
        // cross-seam delta is a spurious level jump that `synth_tips_return`
        // amplifies by `DURATION_YEARS = 10`. A turn `t` starts a fresh block
        // iff `block_pos == 0`, i.e. `(stagger + t) % block_size == 0`. At such
        // a seam we emit the SAME `ReturnRate::zero()` carry-only sentinel as
        // the t=0 no-prior case — no delta-r is allowed to span a seam.
        let is_block_start =
            self.block_size > 0 && self.stagger.wrapping_add(turn_idx) % self.block_size == 0;
        for (i, col) in self.columns.iter().enumerate() {
            if let ResolvedColumn::Derived {
                source_idx, derive, ..
            } = col
            {
                let value = match &state.prior {
                    Some(_) if is_block_start => ReturnRate::zero(),
                    Some(prior) => derive(prior[*source_idx], state.scratch[*source_idx]),
                    None => ReturnRate::zero(),
                };
                state.scratch[i] = value;
            }
        }

        // Emit one envelope per column in list order, but the level emitted
        // when the month opened; the `EventId` counter advances per envelope.
        let actor = Actor::System(SystemActor::Sampler(self.sampler_id.clone()));
        let mut envelopes = Vec::with_capacity(self.columns.len());
        for (i, col) in self.columns.iter().enumerate() {
            if self.opens(i) {
                continue;
            }
            let payload = market::MarketEvent::ReturnsObserved {
                symbol: col.symbol().clone(),
                return_: state.scratch[i],
            };
            let id = EventId::from_path_local(seed, *event_id_counter);
            *event_id_counter += 1;
            envelopes.push(market::codec::encode(&payload, id, t, t, actor.clone()));
        }

        // Carry this turn's per-column values forward so the next turn's
        // `Derived` columns can compute `derive(prior[source], curr[source])`.
        state.prior = Some(state.scratch.clone());
        envelopes
    }
}

/// Build the canonical six legacy columns (stocks, bonds, real_rate,
/// inflation, SYNTH_TIPS, SYNTH_CADUSD) in legacy emission order from the
/// decomposed [`MarketObservation`] series. Shared by [`BlockBootstrapSampler::new`]
/// and [`BlockBootstrapSampler::new_with_cad_short_rate`] so both produce a
/// byte-identical first six columns (same reductions, same order, same
/// `EventId` sequence — the golden invariant).
#[allow(clippy::too_many_arguments)]
fn canonical_columns(
    observations: &[MarketObservation],
    block_size: u32,
    stocks_symbol: Symbol,
    bonds_symbol: Symbol,
    real_rate_symbol: Symbol,
    inflation_symbol: Symbol,
    synth_tips_symbol: Symbol,
    cad_usd_symbol: Symbol,
) -> Vec<Column> {
    assert!(
        !observations.is_empty(),
        "historical observations must be non-empty"
    );
    assert!(block_size > 0, "block_size must be positive");

    let n = observations.len();
    let mut stocks = Vec::with_capacity(n);
    let mut bonds = Vec::with_capacity(n);
    let mut real_rate = Vec::with_capacity(n);
    let mut inflation = Vec::with_capacity(n);
    let mut cad_usd = Vec::with_capacity(n);
    for obs in observations {
        // Equity/bond legs: reduce the decomposed asset to its scalar f32
        // total, then to `ReturnRate` via `from_f32_retain` — bit-identical
        // to the legacy `HistoricalReturnQuadruple` path
        // (`v7_derivation_parity`).
        stocks.push(f32_to_return_rate(reduce_total_f32(obs, AssetId::Sp500Us)));
        bonds.push(f32_to_return_rate(reduce_total_f32(
            obs,
            AssetId::Treasury10YrUs,
        )));
        // Macro / FX-level legs: read the `Decimal` DIRECTLY (NOT through
        // `f32_to_return_rate` — routing them via f32 would change
        // rounding). `cad_usd` is the CAD/USD real-FX LEVEL (bead 1th /
        // ADR 0054): emitted verbatim, co-moving with equity via the shared
        // index.
        real_rate.push(ReturnRate::new(obs.macros.real_rate.value()));
        inflation.push(ReturnRate::new(obs.macros.inflation.value()));
        cad_usd.push(ReturnRate::new(obs.macros.cad_usd.value()));
    }

    vec![
        Column::Sampled {
            symbol: stocks_symbol,
            series: stocks,
        },
        Column::Sampled {
            symbol: bonds_symbol,
            series: bonds,
        },
        Column::Sampled {
            symbol: real_rate_symbol.clone(),
            series: real_rate,
        },
        Column::Sampled {
            symbol: inflation_symbol,
            series: inflation,
        },
        Column::Derived {
            symbol: synth_tips_symbol,
            source: real_rate_symbol,
            derive: Arc::new(crate::synth_tips::synth_tips_return),
        },
        Column::Sampled {
            symbol: cad_usd_symbol,
            series: cad_usd,
        },
    ]
}

/// Convert an f32 monthly return to our typed `ReturnRate(Decimal)`.
/// `Decimal::from_f32_retain` preserves f32's 7 digits of precision; on the
/// degenerate input (NaN/Infinity) we fall back to zero — data sanitization
/// should have prevented those reaching here.
fn f32_to_return_rate(v: f32) -> ReturnRate {
    let dec = rust_decimal::Decimal::from_f32_retain(v).unwrap_or(rust_decimal::Decimal::ZERO);
    ReturnRate::new(dec)
}

/// Reduce a per-asset decomposed [`AssetReturn`] back to the scalar f32
/// total. For V7-derived observations this is bit-identical to the legacy
/// `HistoricalReturnQuadruple::{stocks,bonds}` per
/// `crates/market/tests/v7_derivation_parity.rs` — the load-bearing
/// invariant for golden byte-stability across the ADR-0040 migration.
/// Returns `0.0_f32` when the asset is absent (sparse-AssetId case).
fn reduce_total_f32(obs: &MarketObservation, id: AssetId) -> f32 {
    match obs.assets.get(&id) {
        Some(a) => (a.dividend_yield + a.interest_yield + a.price_appreciation) as f32,
        None => 0.0_f32,
    }
}

#[cfg(test)]
mod sampler_tests {
    use super::*;
    use events::EventLog;
    use test_support::ts;

    fn fixture_sampler_series() -> Vec<MarketObservation> {
        use domain::YearMonth;
        vec![
            MarketObservation::test_fixture(
                YearMonth::new(2026, 1).unwrap(),
                0.01,
                0.002,
                0.02,
                0.003,
            ),
            MarketObservation::test_fixture(
                YearMonth::new(2026, 2).unwrap(),
                0.02,
                0.003,
                0.021,
                0.0035,
            ),
            MarketObservation::test_fixture(
                YearMonth::new(2026, 3).unwrap(),
                -0.05,
                0.001,
                0.019,
                0.004,
            ),
            MarketObservation::test_fixture(
                YearMonth::new(2026, 4).unwrap(),
                0.07,
                0.004,
                0.022,
                0.0025,
            ),
        ]
    }

    fn fixture_sampler() -> BlockBootstrapSampler {
        let series = fixture_sampler_series();
        BlockBootstrapSampler::new(
            series,
            2,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(2026, 1),
            SamplerId("test".into()),
        )
    }

    /// Open month `t` and draw it, as the runner does, listing the events in
    /// column order: the level the month opened at in its own column.
    fn month(
        s: &BlockBootstrapSampler,
        view: &SimView,
        state: &mut BlockBootstrapPathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let opening = s.opening(view, state, t, seed, counter);
        let mut drawn = s.sample(view, state, t, seed, counter);
        for (column, level) in s.opening_columns().into_iter().zip(opening) {
            drawn.insert(column, level);
        }
        drawn
    }

    fn run_one(
        s: &BlockBootstrapSampler,
        t: Timestamp,
        seed: u64,
    ) -> (BlockBootstrapPathState, Vec<EventEnvelope>) {
        let log = EventLog::in_memory();
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let mut state = s.init_path(&view, seed);
        let mut counter = 0u64;
        let events = month(s, &view, &mut state, t, seed, &mut counter);
        (state, events)
    }

    // --- panic-safety: degenerate market input (2ox) -------------------------

    #[test]
    #[should_panic(expected = "historical observations must be non-empty")]
    fn empty_market_series_rejected_at_construction() {
        // An empty return series is rejected loudly at construction, before
        // any hot-loop indexing can divide-by / index-into a zero-length series.
        BlockBootstrapSampler::new(
            vec![],
            2,
            0,
            Symbol::new("S"),
            Symbol::new("B"),
            Symbol::new("R"),
            Symbol::new("I"),
            Symbol::new("T"),
            Symbol::new("F"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
    }

    #[test]
    #[should_panic(expected = "block_size must be positive")]
    fn zero_block_size_rejected_at_construction() {
        use domain::YearMonth;
        BlockBootstrapSampler::new(
            vec![MarketObservation::test_fixture(
                YearMonth::new(2026, 1).unwrap(),
                0.01,
                0.002,
                0.02,
                0.003,
            )],
            0, // zero block size — rejected
            0,
            Symbol::new("S"),
            Symbol::new("B"),
            Symbol::new("R"),
            Symbol::new("I"),
            Symbol::new("T"),
            Symbol::new("F"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
    }

    #[test]
    fn single_month_series_does_not_panic() {
        // Degenerate 1-element series: every bootstrap index is `% 1 == 0`.
        // Sampling must succeed (6 events incl. SYNTH_CADUSD), not panic on
        // the modulo/index.
        use domain::YearMonth;
        let s = BlockBootstrapSampler::new(
            vec![MarketObservation::test_fixture(
                YearMonth::new(2026, 1).unwrap(),
                0.01,
                0.002,
                0.02,
                0.003,
            )],
            1,
            0,
            Symbol::new("S"),
            Symbol::new("B"),
            Symbol::new("R"),
            Symbol::new("I"),
            Symbol::new("T"),
            Symbol::new("F"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
        let (_state, events) = run_one(&s, ts(2026, 1), 42);
        assert_eq!(events.len(), 6);
    }

    #[test]
    fn sampling_far_past_init_horizon_grows_indices_without_panic() {
        // Requesting a turn far beyond init grows the lazy index vec via
        // ensure_indices rather than indexing out of bounds.
        let s = fixture_sampler();
        let (state, events) = run_one(&s, ts(2055, 1), 7);
        assert_eq!(events.len(), 6);
        assert!(state.indices.len() as u32 > 348); // 29y * 12mo
    }

    #[test]
    fn sample_emits_six_events_per_turn() {
        use market::MarketEvent;
        let s = fixture_sampler();
        let (state, events) = run_one(&s, ts(2026, 1), 42);
        // bead 1th: 6th payload is SYNTH_CADUSD (the FX LEVEL). 5th is
        // SYNTH_TIPS (zero at t=0, no prior). After the call,
        // `state.prior_real_rate` is `Some(curr)` for the next turn.
        assert_eq!(events.len(), 6);
        let MarketEvent::ReturnsObserved {
            symbol: sym4,
            return_: ret4,
        } = market::codec::decode(&events[4]).unwrap();
        assert_eq!(sym4.as_str(), "SYNTH_TIPS");
        assert_eq!(
            ret4,
            ReturnRate::zero(),
            "t=0 SYNTH_TIPS is zero (no prior)"
        );
        // SYNTH_CADUSD is a LEVEL emitted verbatim every turn (no t=0
        // sentinel). fixture_sampler's series uses test_fixture, whose FX
        // level defaults to 1.0 (parity numéraire).
        let MarketEvent::ReturnsObserved {
            symbol: sym5,
            return_: ret5,
        } = market::codec::decode(&events[5]).unwrap();
        assert_eq!(sym5.as_str(), "SYNTH_CADUSD");
        assert_eq!(
            ret5,
            ReturnRate::new(rust_decimal::Decimal::ONE),
            "SYNTH_CADUSD emits the FX level verbatim (default 1.0 on test fixtures)"
        );
        assert!(
            state.prior.is_some(),
            "sample() updates state.prior before returning"
        );
    }

    #[test]
    fn events_carry_symbols_in_stocks_bonds_real_rate_inflation_synth_tips_cad_usd_order() {
        use market::MarketEvent;
        let s = fixture_sampler();
        let (_state, events) = run_one(&s, ts(2026, 1), 42);
        let MarketEvent::ReturnsObserved { symbol: sym0, .. } =
            market::codec::decode(&events[0]).unwrap();
        let MarketEvent::ReturnsObserved { symbol: sym1, .. } =
            market::codec::decode(&events[1]).unwrap();
        let MarketEvent::ReturnsObserved { symbol: sym2, .. } =
            market::codec::decode(&events[2]).unwrap();
        let MarketEvent::ReturnsObserved { symbol: sym3, .. } =
            market::codec::decode(&events[3]).unwrap();
        let MarketEvent::ReturnsObserved { symbol: sym4, .. } =
            market::codec::decode(&events[4]).unwrap();
        let MarketEvent::ReturnsObserved { symbol: sym5, .. } =
            market::codec::decode(&events[5]).unwrap();
        assert_eq!(sym0.as_str(), "SYNTH_STOCKS");
        assert_eq!(sym1.as_str(), "SYNTH_BONDS");
        assert_eq!(sym2.as_str(), "SYNTH_REAL_RATE");
        assert_eq!(sym3.as_str(), "SYNTH_INFLATION");
        assert_eq!(sym4.as_str(), "SYNTH_TIPS");
        assert_eq!(sym5.as_str(), "SYNTH_CADUSD");
    }

    #[test]
    fn events_carry_occurred_at_equal_to_turn() {
        let s = fixture_sampler();
        let t = ts(2026, 3);
        let (_state, events) = run_one(&s, t, 42);
        assert_eq!(events[0].occurred_at, t);
        assert_eq!(events[1].occurred_at, t);
        assert_eq!(events[2].occurred_at, t);
        assert_eq!(events[3].occurred_at, t);
        assert_eq!(events[4].occurred_at, t);
        assert_eq!(events[5].occurred_at, t);
    }

    #[test]
    fn sampler_emits_six_payloads_per_turn() {
        // Spec test from v1.3.0.1 Task 0.2, extended for bead 1th: the
        // sampler now emits 6 envelopes per turn (stocks, bonds, real_rate,
        // inflation, SYNTH_TIPS, SYNTH_CADUSD). The 5th (SYNTH_TIPS) return
        // is derived from the real-rate process; the 6th (SYNTH_CADUSD) is
        // the FX level emitted verbatim. This test only asserts envelope
        // count — value semantics are covered by `sample_emits_six_events_per_turn`,
        // `prior_real_rate_updates_across_turns`, and `cad_usd_level_co_moves_with_equity`.
        // See docs/architecture/notes/2026-05-21-synth-tips-calibration.md.
        use domain::YearMonth;
        let series: Vec<MarketObservation> = (0..12)
            .map(|i| {
                MarketObservation::test_fixture(
                    YearMonth::new(1970, 1 + i).unwrap(),
                    0.01,
                    0.005,
                    0.02,
                    0.003,
                )
            })
            .collect();
        let sampler = BlockBootstrapSampler::new(
            series,
            /* block_size */ 12,
            /* stagger */ 0,
            Symbol::new("STOCKS"),
            Symbol::new("BONDS"),
            Symbol::new("REAL_RATE"),
            Symbol::new("INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(1970, 1),
            SamplerId("test".into()),
        );
        let (_state, envelopes) = run_one(&sampler, ts(1970, 1), 42);
        assert_eq!(envelopes.len(), 6);
    }

    #[test]
    fn cad_usd_level_co_moves_with_equity_via_shared_hist_idx() {
        // bead 1th: the FX leg is sampled by the SAME `hist_idx` as the
        // equity leg, so the stocks return and the FX level emitted in a
        // given turn come from the SAME historical month — never a mix of two
        // months. This is the "co-movement for free" property: a crash-month
        // index draws the equity drawdown AND that month's flight-to-USD FX
        // level together. We build a series with a DISTINCT (stocks, fx) pair
        // per month and assert every emitted pair is one of the per-month
        // pairs the sampler stored (i.e. an exact row), never a cross-row mix.
        use domain::YearMonth;
        use market::MarketEvent;
        // The sampler stores stocks via the f32 reduction and fx via the
        // Decimal macro path; reproduce both reductions to get the exact
        // stored values, then check each emitted pair matches a SINGLE row.
        let raw: Vec<(f64, f64)> = (0..6)
            .map(|i| ((i as f64) / 100.0, 1.0 + (i as f64) / 10.0))
            .collect();
        let series: Vec<MarketObservation> = raw
            .iter()
            .enumerate()
            .map(|(i, &(stk, fx))| {
                MarketObservation::test_fixture_with_fx(
                    YearMonth::new(2026, 1 + i as u32).unwrap(),
                    stk,
                    0.0,
                    0.0,
                    0.0,
                    fx,
                )
            })
            .collect();
        // The exact (stocks, fx) ReturnRate pairs the sampler holds per row.
        let stored: Vec<(ReturnRate, ReturnRate)> = series
            .iter()
            .map(|obs| {
                let stocks_f32 = reduce_total_f32(obs, AssetId::Sp500Us);
                (
                    f32_to_return_rate(stocks_f32),
                    ReturnRate::new(obs.macros.cad_usd.value()),
                )
            })
            .collect();
        let sampler = BlockBootstrapSampler::new(
            series,
            /* block_size */ 3,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
        // A month opens at the level the month before closed at: the FX
        // level the NEXT month opens with is the level of the row THIS month
        // drew its stocks return from. Sample consecutive months across many
        // seeds; EVERY (this month's stocks, next month's opening fx) pair
        // must be EXACTLY one stored row — the two legs share one hist_idx,
        // and the level of a month is never known before it is drawn.
        let (log, portfolio, market, cashflow, preference, household, tax) = (
            EventLog::in_memory(),
            crate::portfolio_state::PortfolioState::default(),
            market::MarketState::empty(),
            cashflow::CashflowState::empty(),
            preference::PreferenceSnapshot::default(),
            crate::household_state::HouseholdSnapshot::empty(),
            crate::tax_state::TaxState::default(),
        );
        let horizon = domain::time::TimeRange::new(ts(2026, 1), 7);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let value = |env: &EventEnvelope| {
            let MarketEvent::ReturnsObserved { return_, .. } = market::codec::decode(env).unwrap();
            return_
        };
        for seed in 0..50u64 {
            let mut state = sampler.init_path(&view, seed);
            let mut counter = 0;
            let months: Vec<Vec<EventEnvelope>> = (0..7u32)
                .map(|off| {
                    month(
                        &sampler,
                        &view,
                        &mut state,
                        ts(2026, 1 + off),
                        seed,
                        &mut counter,
                    )
                })
                .collect();
            // The first month opens at the latest historical level.
            assert_eq!(value(&months[0][5]), stored.last().unwrap().1);
            for (off, pair) in months.windows(2).enumerate() {
                let (stocks, fx) = (value(&pair[0][0]), value(&pair[1][5]));
                assert!(
                    stored.iter().any(|&(s, f)| s == stocks && f == fx),
                    "(stocks={stocks:?}, next opening fx={fx:?}) is not a single stored row — \
                     the FX and equity legs must share one hist_idx; seed={seed} off={off}"
                );
            }
        }
    }

    #[test]
    fn cad_short_rate_is_seventh_sampled_leg_at_shared_hist_idx() {
        // bead s71e: `new_with_cad_short_rate` appends a 7th `Sampled` leg
        // (CAD_SHORT_RATE) read from `obs.macros.cad_short_rate` at the SAME
        // shared `hist_idx` as the stocks leg. We build a series with a
        // DISTINCT (stocks, cad_short_rate) pair per month and assert every
        // emitted pair is EXACTLY one stored row — proving the new leg shares
        // the equity leg's index (ADR 0029 coherence), the same property the
        // FX leg guards in `cad_usd_level_co_moves_with_equity_via_shared_hist_idx`.
        use domain::YearMonth;
        use market::MarketEvent;
        // Distinct stocks + cad_short_rate per month. cad_short_rate is set
        // directly on the macro leg (no helper); the loader path is covered
        // by market's own tests.
        let raw: Vec<(f64, f64)> = (0..6)
            .map(|i| ((i as f64) / 100.0, 0.01 + (i as f64) / 1000.0))
            .collect();
        let series: Vec<MarketObservation> = raw
            .iter()
            .enumerate()
            .map(|(i, &(stk, csr))| {
                let mut obs = MarketObservation::test_fixture(
                    YearMonth::new(2026, 1 + i as u32).unwrap(),
                    stk,
                    0.0,
                    0.0,
                    0.0,
                );
                obs.macros.cad_short_rate = domain::rate::InterestRate::new(
                    rust_decimal::Decimal::from_f64_retain(csr).unwrap(),
                );
                obs
            })
            .collect();
        // The exact (stocks, cad_short_rate) ReturnRate pairs the sampler holds
        // per row, reproducing both reductions (stocks via the f32 path,
        // cad_short_rate via the Decimal macro path).
        let stored: Vec<(ReturnRate, ReturnRate)> = series
            .iter()
            .map(|obs| {
                let stocks_f32 = reduce_total_f32(obs, AssetId::Sp500Us);
                (
                    f32_to_return_rate(stocks_f32),
                    ReturnRate::new(obs.macros.cad_short_rate.value()),
                )
            })
            .collect();
        let sampler = BlockBootstrapSampler::new_with_cad_short_rate(
            series,
            /* block_size */ 3,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            Symbol::new("CAD_SHORT_RATE"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
        // Sample many turns across many seeds; the leg count is 7 (the
        // canonical 6 + CAD_SHORT_RATE), the 7th symbol is CAD_SHORT_RATE, and
        // EVERY emitted (stocks, cad_short_rate) pair is EXACTLY one stored row.
        for seed in 0..50u64 {
            for month_off in 0..6u32 {
                let (_st, events) = run_one(&sampler, ts(2026, 1 + month_off), seed);
                assert_eq!(
                    events.len(),
                    7,
                    "7 emissions per turn (canonical 6 + CAD_SHORT_RATE)"
                );
                let MarketEvent::ReturnsObserved {
                    return_: stocks, ..
                } = market::codec::decode(&events[0]).unwrap();
                let MarketEvent::ReturnsObserved {
                    symbol: sym6,
                    return_: csr,
                } = market::codec::decode(&events[6]).unwrap();
                assert_eq!(
                    sym6.as_str(),
                    "CAD_SHORT_RATE",
                    "7th leg is the CAD short rate"
                );
                assert!(
                    stored.iter().any(|&(s, c)| s == stocks && c == csr),
                    "emitted (stocks={stocks:?}, cad_short_rate={csr:?}) is not a single stored \
                     row — the CAD short-rate and equity legs must share one hist_idx; \
                     seed={seed} off={month_off}"
                );
            }
        }
    }

    #[test]
    fn new_with_cad_short_rate_keeps_first_six_legs_identical_to_new() {
        // bead s71e: appending CAD_SHORT_RATE must NOT perturb the canonical
        // six legs — same symbols, same values, same order (the golden
        // invariant). Build both samplers from the SAME series + params and
        // assert the first six emitted events match event-for-event.
        use market::MarketEvent;
        let series = fixture_sampler_series();
        let canonical = BlockBootstrapSampler::new(
            series.clone(),
            2,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
        let extended = BlockBootstrapSampler::new_with_cad_short_rate(
            series,
            2,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            Symbol::new("CAD_SHORT_RATE"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
        for t in [ts(2026, 1), ts(2026, 2), ts(2026, 3)] {
            for seed in 0..20u64 {
                let (_sa, a) = run_one(&canonical, t, seed);
                let (_sb, b) = run_one(&extended, t, seed);
                assert_eq!(a.len(), 6, "canonical emits 6");
                assert_eq!(b.len(), 7, "extended emits 7");
                for i in 0..6 {
                    let MarketEvent::ReturnsObserved {
                        symbol: sa,
                        return_: ra,
                    } = market::codec::decode(&a[i]).unwrap();
                    let MarketEvent::ReturnsObserved {
                        symbol: sb,
                        return_: rb,
                    } = market::codec::decode(&b[i]).unwrap();
                    assert_eq!(sa.as_str(), sb.as_str(), "leg {i} symbol differs");
                    assert_eq!(ra, rb, "leg {i} value differs (seed={seed}, t={t:?})");
                }
            }
        }
    }

    #[test]
    fn cad_long_rate_is_seventh_sampled_leg_at_shared_hist_idx() {
        // bead eopk: `new_with_cad_long_rate` appends a 7th `Sampled` leg
        // (CAD_LONG_RATE) read from `obs.macros.cad_long_rate` at the SAME
        // shared `hist_idx` as the stocks leg. We build a series with a
        // DISTINCT (stocks, cad_long_rate) pair per month and assert every
        // emitted pair is EXACTLY one stored row — proving the new leg shares
        // the equity leg's index (ADR 0029 coherence), the same property the
        // FX leg guards in `cad_usd_level_co_moves_with_equity_via_shared_hist_idx`
        // and the CAD short-rate leg guards in
        // `cad_short_rate_is_seventh_sampled_leg_at_shared_hist_idx`.
        use domain::YearMonth;
        use market::MarketEvent;
        // Distinct stocks + cad_long_rate per month. cad_long_rate is set
        // directly on the macro leg (no helper); the loader path is covered
        // by market's own tests.
        let raw: Vec<(f64, f64)> = (0..6)
            .map(|i| ((i as f64) / 100.0, 0.02 + (i as f64) / 1000.0))
            .collect();
        let series: Vec<MarketObservation> = raw
            .iter()
            .enumerate()
            .map(|(i, &(stk, clr))| {
                let mut obs = MarketObservation::test_fixture(
                    YearMonth::new(2026, 1 + i as u32).unwrap(),
                    stk,
                    0.0,
                    0.0,
                    0.0,
                );
                obs.macros.cad_long_rate = domain::rate::InterestRate::new(
                    rust_decimal::Decimal::from_f64_retain(clr).unwrap(),
                );
                obs
            })
            .collect();
        // The exact (stocks, cad_long_rate) ReturnRate pairs the sampler holds
        // per row, reproducing both reductions (stocks via the f32 path,
        // cad_long_rate via the Decimal macro path).
        let stored: Vec<(ReturnRate, ReturnRate)> = series
            .iter()
            .map(|obs| {
                let stocks_f32 = reduce_total_f32(obs, AssetId::Sp500Us);
                (
                    f32_to_return_rate(stocks_f32),
                    ReturnRate::new(obs.macros.cad_long_rate.value()),
                )
            })
            .collect();
        let sampler = BlockBootstrapSampler::new_with_cad_long_rate(
            series,
            /* block_size */ 3,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            Symbol::new("CAD_LONG_RATE"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
        // Sample many turns across many seeds; the leg count is 7 (the
        // canonical 6 + CAD_LONG_RATE), the 7th symbol is CAD_LONG_RATE, and
        // EVERY emitted (stocks, cad_long_rate) pair is EXACTLY one stored row.
        for seed in 0..50u64 {
            for month_off in 0..6u32 {
                let (_st, events) = run_one(&sampler, ts(2026, 1 + month_off), seed);
                assert_eq!(
                    events.len(),
                    7,
                    "7 emissions per turn (canonical 6 + CAD_LONG_RATE)"
                );
                let MarketEvent::ReturnsObserved {
                    return_: stocks, ..
                } = market::codec::decode(&events[0]).unwrap();
                let MarketEvent::ReturnsObserved {
                    symbol: sym6,
                    return_: clr,
                } = market::codec::decode(&events[6]).unwrap();
                assert_eq!(
                    sym6.as_str(),
                    "CAD_LONG_RATE",
                    "7th leg is the CAD long rate"
                );
                assert!(
                    stored.iter().any(|&(s, c)| s == stocks && c == clr),
                    "emitted (stocks={stocks:?}, cad_long_rate={clr:?}) is not a single stored \
                     row — the CAD long-rate and equity legs must share one hist_idx; \
                     seed={seed} off={month_off}"
                );
            }
        }
    }

    #[test]
    fn new_with_cad_long_rate_keeps_first_six_legs_identical_to_new() {
        // bead eopk: appending CAD_LONG_RATE must NOT perturb the canonical
        // six legs — same symbols, same values, same order (the golden
        // invariant). Build both samplers from the SAME series + params and
        // assert the first six emitted events match event-for-event.
        use market::MarketEvent;
        let series = fixture_sampler_series();
        let canonical = BlockBootstrapSampler::new(
            series.clone(),
            2,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
        let extended = BlockBootstrapSampler::new_with_cad_long_rate(
            series,
            2,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            Symbol::new("CAD_LONG_RATE"),
            ts(2026, 1),
            SamplerId("test".into()),
        );
        for t in [ts(2026, 1), ts(2026, 2), ts(2026, 3)] {
            for seed in 0..20u64 {
                let (_sa, a) = run_one(&canonical, t, seed);
                let (_sb, b) = run_one(&extended, t, seed);
                assert_eq!(a.len(), 6, "canonical emits 6");
                assert_eq!(b.len(), 7, "extended emits 7");
                for i in 0..6 {
                    let MarketEvent::ReturnsObserved {
                        symbol: sa,
                        return_: ra,
                    } = market::codec::decode(&a[i]).unwrap();
                    let MarketEvent::ReturnsObserved {
                        symbol: sb,
                        return_: rb,
                    } = market::codec::decode(&b[i]).unwrap();
                    assert_eq!(sa.as_str(), sb.as_str(), "leg {i} symbol differs");
                    assert_eq!(ra, rb, "leg {i} value differs (seed={seed}, t={t:?})");
                }
            }
        }
    }

    #[test]
    fn prior_real_rate_updates_across_turns() {
        // Two-month series: real rate 2% then 3%, block_size=2 so turns 0
        // and 1 walk through indices [0, 1] deterministically (block start
        // pinned by seed; with series_len=2, the next block must restart
        // at month 0 → walk is 0,1 modulo any single block reroll).
        use domain::YearMonth;
        use market::MarketEvent;
        use rust_decimal::prelude::ToPrimitive;
        let series = vec![
            MarketObservation::test_fixture(YearMonth::new(2026, 1).unwrap(), 0.0, 0.0, 0.02, 0.0),
            MarketObservation::test_fixture(YearMonth::new(2026, 2).unwrap(), 0.0, 0.0, 0.03, 0.0),
        ];
        let sampler = BlockBootstrapSampler::new(
            series,
            /* block_size */ 2,
            /* stagger */ 0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("SYNTH_REAL_RATE"),
            Symbol::new("SYNTH_INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(2026, 1),
            SamplerId("test".into()),
        );

        let log = EventLog::in_memory();
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market_state = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market_state,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let mut state = sampler.init_path(&view, 1);
        assert!(
            state.prior.is_none(),
            "init_path leaves state.prior as None"
        );

        // Turn 0 (month 1): no prior → SYNTH_TIPS = 0; state advances to
        // Some(curr).
        let mut counter = 0u64;
        let envs_t0 = month(&sampler, &view, &mut state, ts(2026, 1), 1, &mut counter);
        let MarketEvent::ReturnsObserved {
            return_: synth_t0,
            symbol: sym_t0,
        } = market::codec::decode(&envs_t0[4]).unwrap();
        assert_eq!(sym_t0.as_str(), "SYNTH_TIPS");
        assert!(
            synth_t0.value().to_f64().unwrap().abs() < 1e-9,
            "t=0 SYNTH_TIPS should be zero (no prior); got {synth_t0:?}"
        );
        assert!(
            state.prior.is_some(),
            "state.prior should be Some after first sample()"
        );

        // Turn 1 (month 2): hist_idx walks to series[1] (real_rate=0.03);
        // prior = 0.02; carry = 0.02/12 ≈ 0.001667; capital loss =
        // -10 * (0.03 - 0.02) = -0.10 → synth ≈ -0.0983.
        let envs_t1 = month(&sampler, &view, &mut state, ts(2026, 2), 1, &mut counter);
        let MarketEvent::ReturnsObserved {
            return_: synth_t1, ..
        } = market::codec::decode(&envs_t1[4]).unwrap();
        let v = synth_t1.value().to_f64().unwrap();
        let expected = 0.02f64 / 12.0 - 10.0 * (0.03 - 0.02);
        assert!(
            (v - expected).abs() < 1e-6,
            "t=1 SYNTH_TIPS should be ~{expected} (carry minus 10*Δr); got {v}"
        );
    }

    #[test]
    fn same_seed_same_turn_emits_same_returns() {
        use market::MarketEvent;
        let s = fixture_sampler();
        let (_sa, a) = run_one(&s, ts(2026, 1), 42);
        let (_sb, b) = run_one(&s, ts(2026, 1), 42);
        let MarketEvent::ReturnsObserved { return_: ar, .. } =
            market::codec::decode(&a[0]).unwrap();
        let MarketEvent::ReturnsObserved { return_: br, .. } =
            market::codec::decode(&b[0]).unwrap();
        assert_eq!(ar, br);
    }

    fn sampler_with_full_v7() -> BlockBootstrapSampler {
        // Materializes the full 1871-2025 V7 series — the production
        // historical window. Used by the `historical_mean_*` accessor
        // band-tests to verify plausible empirical magnitudes.
        let series = market::V7_OBSERVATIONS.clone();
        BlockBootstrapSampler::new(
            series,
            12,
            0,
            Symbol::new("STOCKS"),
            Symbol::new("BONDS"),
            Symbol::new("REAL_RATE"),
            Symbol::new("INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(1970, 1),
            SamplerId("test".into()),
        )
    }

    #[test]
    fn historical_mean_real_rate_in_plausible_band() {
        use rust_decimal::prelude::ToPrimitive;
        let sampler = sampler_with_full_v7();
        let mean = sampler.historical_mean_real_rate();
        // 1871-2025 real rates: typically 0.5%–3% per various secular regimes.
        let v = mean.value().to_f64().unwrap();
        assert!(v > 0.005 && v < 0.05, "got {v}");
    }

    #[test]
    fn historical_mean_inflation_in_plausible_band() {
        use rust_decimal::prelude::ToPrimitive;
        let sampler = sampler_with_full_v7();
        let mean = sampler.historical_mean_inflation();
        let v = mean.value().to_f64().unwrap();
        // 1871-2025 monthly inflation: mean roughly 0.001–0.003 (~1.5–3.5%/yr).
        assert!(v > 0.0005 && v < 0.005, "got {v}");
    }

    #[test]
    fn pathstate_indices_grow_lazily_as_turns_advance() {
        let s = fixture_sampler();
        let log = EventLog::in_memory();
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let mut state = s.init_path(&view, 42);
        assert!(state.indices.is_empty(), "init_path produces empty indices");

        let mut counter = 0u64;
        let _ = month(&s, &view, &mut state, ts(2026, 1), 42, &mut counter);
        assert!(
            !state.indices.is_empty(),
            "first sample call materializes indices"
        );
        let len_after_month_1 = state.indices.len();

        let _ = month(&s, &view, &mut state, ts(2026, 6), 42, &mut counter);
        assert!(
            state.indices.len() >= 6,
            "sampling turn 6 grows state to cover at least 6 months"
        );
        assert!(state.indices.len() >= len_after_month_1);
    }

    // --- ADR 0053 general seam: arbitrary column lists --------------------

    /// `series` of `[a, b]` for a one-asset 2-month Sampled column.
    fn ret_series(vals: &[f64]) -> Vec<ReturnRate> {
        vals.iter()
            .map(|&v| ReturnRate::new(rust_decimal::Decimal::from_f64_retain(v).unwrap()))
            .collect()
    }

    fn run_columns(
        columns: Vec<Column>,
        block_size: u32,
        t: Timestamp,
        seed: u64,
    ) -> Vec<EventEnvelope> {
        let s = BlockBootstrapSampler::from_columns(
            columns,
            block_size,
            0,
            ts(2026, 1),
            SamplerId("from-columns".into()),
        );
        run_one(&s, t, seed).1
    }

    #[test]
    fn from_columns_emits_one_event_per_column_in_list_order() {
        use market::MarketEvent;
        // Three columns — NOT the frozen six — proving N is implicit. One
        // Derived leg sourcing the first Sampled column, sandwiched between two
        // Sampled columns to prove the two-pass + list-order emission handle an
        // interleaved (Sampled, Derived, Sampled) layout.
        let columns = vec![
            Column::Sampled {
                symbol: Symbol::new("A"),
                series: ret_series(&[0.10, 0.20]),
            },
            Column::Derived {
                symbol: Symbol::new("D_FROM_A"),
                source: Symbol::new("A"),
                // current minus prior, so the derivation visibly reads BOTH
                // (prior, current) of its source.
                derive: std::sync::Arc::new(|prior: ReturnRate, curr: ReturnRate| {
                    ReturnRate::new(curr.value() - prior.value())
                }),
            },
            Column::Sampled {
                symbol: Symbol::new("B"),
                series: ret_series(&[0.01, 0.02]),
            },
        ];
        let events = run_columns(columns, 2, ts(2026, 1), 7);
        assert_eq!(events.len(), 3, "one event per column");
        let symbols: Vec<String> = events
            .iter()
            .map(|e| {
                let MarketEvent::ReturnsObserved { symbol, .. } = market::codec::decode(e).unwrap();
                symbol.as_str().to_string()
            })
            .collect();
        assert_eq!(symbols, vec!["A", "D_FROM_A", "B"], "list-order emission");
    }

    #[test]
    fn from_columns_derived_is_zero_at_t0_then_reads_prior_source() {
        use market::MarketEvent;
        // block_size=2, series_len=2 → the index walk is 0,1, so turn 0 reads
        // A=0.10 and turn 1 reads A=0.20. The Derived leg = curr - prior of A:
        // zero at t=0 (no prior), then 0.20 - 0.10 = 0.10 at t=1.
        let cols = |()| {
            vec![
                Column::Sampled {
                    symbol: Symbol::new("A"),
                    series: ret_series(&[0.10, 0.20]),
                },
                Column::Derived {
                    symbol: Symbol::new("D"),
                    source: Symbol::new("A"),
                    derive: std::sync::Arc::new(|prior: ReturnRate, curr: ReturnRate| {
                        ReturnRate::new(curr.value() - prior.value())
                    }),
                },
            ]
        };
        let s = BlockBootstrapSampler::from_columns(
            cols(()),
            2,
            0,
            ts(2026, 1),
            SamplerId("derived-prior".into()),
        );
        let (mut state, ev0) = run_one(&s, ts(2026, 1), 1);
        // Persistence must retain the previous sampled level and original seed:
        // the next derived return and lazy extension cannot restart from zero.
        let bytes = serde_json::to_vec(&state).unwrap();
        state = serde_json::from_slice(&bytes).unwrap();
        s.validate_checkpoint(&state, 1, Some(ts(2026, 1))).unwrap();
        let decode_d = |e: &EventEnvelope| {
            let MarketEvent::ReturnsObserved { return_, .. } = market::codec::decode(e).unwrap();
            return_
        };
        assert_eq!(
            decode_d(&ev0[1]),
            ReturnRate::zero(),
            "Derived is zero at t=0"
        );
        let mut counter = 1u64;
        // Reuse the same path state so `prior` carries A's t=0 value forward.
        let log = EventLog::in_memory();
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let ev1 = month(&s, &view, &mut state, ts(2026, 2), 1, &mut counter);
        let expected = ReturnRate::new(
            rust_decimal::Decimal::from_f64_retain(0.20).unwrap()
                - rust_decimal::Decimal::from_f64_retain(0.10).unwrap(),
        );
        assert_eq!(
            decode_d(&ev1[1]),
            expected,
            "Derived reads prior+curr of source at t=1"
        );
    }

    /// Map a zero-based turn index to a `Timestamp`, walking calendar months
    /// from a `2026-01` base via `YearMonth::add_months` (so the horizon can
    /// cross year boundaries — `ts(y, m)` alone caps at month 12).
    fn turn_ts(turn: u32) -> Timestamp {
        let ym = domain::YearMonth::new(2026, 1)
            .unwrap()
            .add_months(turn as usize);
        ts(ym.year(), ym.month())
    }

    /// Drive `s` over a contiguous horizon `[turn 0, turn horizon)`, reusing
    /// one `PathState` so `prior` carries across turns (the production driver
    /// pattern). Returns, per turn, the decoded value of the single Derived
    /// leg at `derived_event_idx`.
    fn run_horizon_derived(
        s: &BlockBootstrapSampler,
        horizon: u32,
        seed: u64,
        derived_event_idx: usize,
    ) -> Vec<ReturnRate> {
        let log = EventLog::in_memory();
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let sim_horizon = domain::time::TimeRange::new(turn_ts(0), horizon);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &sim_horizon,
        );
        let mut state = s.init_path(&view, seed);
        let mut counter = 0u64;
        (0..horizon)
            .map(|m| {
                let events = month(s, &view, &mut state, turn_ts(m), seed, &mut counter);
                let market::MarketEvent::ReturnsObserved { return_, .. } =
                    market::codec::decode(&events[derived_event_idx]).unwrap();
                return_
            })
            .collect()
    }

    proptest::proptest! {
        /// SEAM INVARIANT (tk merrillfront-ya5h): no Derived/delta-r value
        /// spans a block boundary. Over a horizon covering ≥2 blocks at
        /// `block_size = 60`, the Derived leg (a `curr − prior` delta over its
        /// Sampled source, the SYNTH_TIPS shape) MUST equal the carry-only
        /// baseline `ReturnRate::zero()` at every seam turn `t > 0` where
        /// `t % block_size == 0` — the fresh `block_start` drawn there makes
        /// the cross-seam delta a spurious jump. Within-block turns are left
        /// untouched (a non-degenerate source series makes some of them
        /// nonzero, so the guard is not vacuously satisfied by an all-zero
        /// leg).
        #[test]
        fn derived_delta_r_never_spans_block_seam(seed in 0u64..256) {
            const BLOCK_SIZE: u32 = 60;
            // series_len = 2 * BLOCK_SIZE so within-block indices stay
            // contiguous (no wrap collapses distinct months to equal values).
            // A strictly-increasing source makes every within-block delta
            // nonzero, so an UNGUARDED seam would emit a nonzero jump — the
            // guard is what forces the seam value to zero.
            let series: Vec<f64> = (0..(2 * BLOCK_SIZE))
                .map(|i| (i as f64) / 1000.0)
                .collect();
            let columns = vec![
                Column::Sampled {
                    symbol: Symbol::new("SRC"),
                    series: ret_series(&series),
                },
                Column::Derived {
                    symbol: Symbol::new("DELTA"),
                    source: Symbol::new("SRC"),
                    // curr - prior: the delta-r shape `synth_tips_return`
                    // builds on (DURATION-amplified there; raw delta here).
                    derive: std::sync::Arc::new(|prior: ReturnRate, curr: ReturnRate| {
                        ReturnRate::new(curr.value() - prior.value())
                    }),
                },
            ];
            let s = BlockBootstrapSampler::from_columns(
                columns,
                BLOCK_SIZE,
                0,
                ts(2026, 1),
                SamplerId("seam-invariant".into()),
            );
            // ≥2 blocks: horizon spans turns 0..(2*BLOCK_SIZE), so turn
            // BLOCK_SIZE is a seam in range.
            let horizon = 2 * BLOCK_SIZE + 1;
            // DELTA is event index 1 (after SRC).
            let deltas = run_horizon_derived(&s, horizon, seed, 1);
            let mut saw_seam = false;
            for (t, d) in deltas.iter().enumerate() {
                let t = t as u32;
                if t % BLOCK_SIZE == 0 {
                    // Both t=0 (no prior) and every fresh-block seam: zero.
                    proptest::prop_assert_eq!(
                        *d,
                        ReturnRate::zero(),
                        "seam turn t={} must carry the zeroed delta-r (no delta-r spans a seam)",
                        t
                    );
                    if t > 0 {
                        saw_seam = true;
                    }
                }
            }
            proptest::prop_assert!(
                saw_seam,
                "horizon must cover ≥1 interior seam (t>0, t%block_size==0)"
            );
        }
    }

    #[test]
    #[should_panic(expected = "derived-on-derived is out of scope")]
    fn from_columns_rejects_derived_on_derived() {
        let noop: DeriveFn = std::sync::Arc::new(|_p, c| c);
        BlockBootstrapSampler::from_columns(
            vec![
                Column::Sampled {
                    symbol: Symbol::new("A"),
                    series: ret_series(&[0.1, 0.2]),
                },
                Column::Derived {
                    symbol: Symbol::new("D1"),
                    source: Symbol::new("A"),
                    derive: noop.clone(),
                },
                // D2 sources a Derived column — rejected at construction.
                Column::Derived {
                    symbol: Symbol::new("D2"),
                    source: Symbol::new("D1"),
                    derive: noop,
                },
            ],
            2,
            0,
            ts(2026, 1),
            SamplerId("bad".into()),
        );
    }

    #[test]
    #[should_panic(expected = "all Sampled columns must share one series length")]
    fn from_columns_rejects_mismatched_series_lengths() {
        BlockBootstrapSampler::from_columns(
            vec![
                Column::Sampled {
                    symbol: Symbol::new("A"),
                    series: ret_series(&[0.1, 0.2]),
                },
                Column::Sampled {
                    symbol: Symbol::new("B"),
                    series: ret_series(&[0.1, 0.2, 0.3]),
                },
            ],
            2,
            0,
            ts(2026, 1),
            SamplerId("bad".into()),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn produces_num_months_indices() {
        let out = block_bootstrap_indices(42, 5, 0, 12, 100);
        assert_eq!(out.len(), 12);
    }

    #[test]
    fn indices_in_range() {
        let out = block_bootstrap_indices(42, 5, 0, 24, 50);
        for &i in &out {
            assert!(i < 50, "index {i} out of range");
        }
    }

    #[test]
    fn deterministic_in_seed() {
        let a = block_bootstrap_indices(42, 5, 0, 24, 100);
        let b = block_bootstrap_indices(42, 5, 0, 24, 100);
        assert_eq!(a, b);
    }

    #[test]
    fn different_seed_produces_different_indices() {
        let a = block_bootstrap_indices(42, 5, 0, 24, 100);
        let b = block_bootstrap_indices(43, 5, 0, 24, 100);
        assert_ne!(a, b, "different seeds should diverge almost certainly");
    }

    #[test]
    fn block_structure_within_run() {
        // Within a run, consecutive months within a block share block_start.
        // i.e. for block_size = 5, months 0..5 should all be at consecutive
        // offsets from a single block_start. Check that
        // indices[1] = indices[0] + 1, indices[2] = indices[0] + 2, etc.
        let out = block_bootstrap_indices(7, 5, 0, 10, 100);
        for offset in 1..5u32 {
            assert_eq!(
                (out[offset as usize] + 100 - offset) % 100,
                out[0],
                "month {offset} should be {offset} ahead of month 0 within the first block"
            );
        }
    }
}
