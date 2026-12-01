//! `OptimizableStrategy` extension trait — concrete strategies declare
//! their BO search space and construct from sampled parameter vectors.
//!
//! Used by `tools/bo/` (Python BoTorch driver) via the JSON contract
//! emitted by `finplan score`.
//!
//! Phase 4 ships continuous-linear bounds only; add a `Log` variant on
//! `ParameterKind` when a consumer needs it. Strategies own their own
//! parameter space; preferences do not.
//!
//! Per docs/plans/2026-05-14-phase-4-design.md §"Strategy adapters".

use serde::de::DeserializeOwned;

#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct ParameterBound {
    pub name: String,
    pub min: f64,
    pub max: f64,
    pub kind: ParameterKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub enum ParameterKind {
    Continuous,
}

#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct ParameterSpace {
    pub dims: Vec<ParameterBound>,
}

impl ParameterSpace {
    pub fn new(dims: Vec<ParameterBound>) -> Self {
        Self { dims }
    }
}

#[derive(Debug, thiserror::Error)]
pub enum StrategyConstructionError {
    #[error("missing required preference: {0}")]
    MissingPreference(String),
    #[error("parameter out of bounds: {0}")]
    OutOfBounds(String),
    #[error("strategy build failed: {0}")]
    BuildFailed(String),
}

/// A Strategy with a declared BO-searchable parameter space + a
/// constructor from a sampled parameter vector.
///
/// `Params` is the serde-deserializable shape of one trial. Each
/// concrete strategy defines its own variant. The `finplan score`
/// binary dispatches on the JSON `strategy` field and pulls
/// `Self::Params` from the trial JSON, then calls `from_params(...)`.
pub trait OptimizableStrategy: crate::strategy::Strategy + Sized {
    type Params: DeserializeOwned + Send;

    /// The bounds BO searches over. Order of dims is significant:
    /// `parameter_space().dims[i]` corresponds to a fixed position
    /// in the Python-side acquisition vector.
    fn parameter_space() -> ParameterSpace;

    /// Construct a strategy from a sampled `Params`, the prior plan
    /// `EventLog`, and the elicited `PreferenceSnapshot`. The
    /// implementation typically injects the searched fields into a
    /// clone of `prefs` and then dispatches to the strategy's
    /// existing builder (e.g., `TpawStrategy::from_view`).
    fn from_params(
        params: Self::Params,
        plan: &events::EventLog,
        prefs: &preference::PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError>;
}
