//! `finplan score` subcommand: read plan-spec YAML + trial JSON,
//! dispatch on `trial.strategy` ("tpaw" → TPAW, "spawglide" → SPAW
//! with linear-glide allocation) to construct the strategy via
//! `OptimizableStrategy::from_params`, run `scoring::run_experiment`,
//! emit JSON to stdout. Deterministic for fixed `(plan, trial)`.
//!
//! ## stdout contract (two shapes)
//!
//! stdout is EITHER a bare `PolicyScore` object (no flags — the
//! golden-anchored shape, kept byte-identical) OR an envelope
//! `{policy_score, tax_summary?, per_path?}` when `--sequencer` and/or
//! `--emit_per_path` is set. The discriminator is the top-level
//! `policy_score` key, which a flat `PolicyScore` can never contain.
//! `tests/score_sequencer_flag.rs` pins both shapes here. (The Python
//! subprocess consumer + the ADR 0049 Rust↔Python seam were retired with
//! the BO harness per ADR 0082; `finplan` is now the whole pipeline.)

mod args;
pub(crate) mod conditional_accounting;
pub(crate) mod conditional_policies;
pub(crate) mod conditional_reference;
pub(crate) mod custody_source;
pub(crate) use crate::opening_trades;
pub(crate) mod household_runner;
pub(crate) mod housing_policy_probe;
mod model_scope;
mod output;
pub(crate) mod resource_policy;
mod run;

pub use args::ScoreArgs;
pub(crate) use args::{TaxMode, TrialJson};
pub(crate) use run::load_conditional_source_with_base;
pub(crate) use run::load_conditional_source_with_options;
pub use run::run;
pub(crate) use run::{deck_emits_contract_inflation, resolve_market_spec};
pub(crate) use run::{deck_emits_foreign_dividends, load_conditional_source, run_with_strategy};
