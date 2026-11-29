//! Simulation primitive: `Sampler` trait + `MockSampler` + `BlockBootstrapSampler` + `MCRunner`.
//!
//! `Sampler::init_path(prior, seed)` builds per-path state once; per turn,
//! `sample(prior, &mut state, t, seed)` emits events. Sampled paths share
//! the `EventLog` type with the lived log — same projections, same
//! downstream consumers, different provenance (see canonical doc §
//! Simulation primitive +
//! [ADR 0003](../../docs/architecture/decisions/0003-strategy-sampler-per-path-state.md)).
//!
//! Phase 1d.1 deliverable: per-path-state trait shape + single-sampler
//! `MCRunner<S>`. Multi-sampler chain composition lands in Phase 1d.3 via
//! `SamplerChain` (see [ADR 0005](../../docs/architecture/decisions/0005-compile-time-composition.md)).

pub mod account_ledger;
pub mod account_market;
pub mod account_routing;
pub mod action;
pub mod action_rewriter;
pub mod block_bootstrap;
pub mod canonical_chain;
pub mod consumption_accounting;
pub mod currency_accounting;
mod data_load;
pub mod dated_market;
pub mod disability;
pub mod forced_move;
pub mod foreign_dividend;
pub mod frozen_driver;
pub mod global_developed;
pub mod horizon;
pub mod household_state;
pub mod housing_accounting;
pub mod income_seam;
pub mod inflation;
pub mod joint_mc;
pub mod kernel;
pub mod lot_selection;
pub mod mock;
pub mod mock_strategy;
pub mod mortality;
pub mod mortgage;
pub mod opening_sales;
pub mod optimizable;
pub mod portfolio_state;
pub mod realization;
pub mod rebalance;
pub mod rng_mix;
pub mod runner;
pub mod sampler;
pub mod sampler_chain;
mod sampler_util;
pub mod strategy;
pub mod strategy_view;
pub mod synth_tips;
pub mod tax_state;
pub mod unemployment;
pub mod view;
pub mod withdrawal_sourcing;

pub use account_routing::proportional_by_balance;
pub use action::{
    Action, ActionKind, AllocationDecision, AllocationWeights, WithdrawalDecision, materialize,
};
pub use action_rewriter::{ActionRewriter, IdentityRewriter};
pub use block_bootstrap::{
    BlockBootstrapPathState, BlockBootstrapSampler, Column, DeriveFn, block_bootstrap_indices,
};
pub use canonical_chain::{
    CanonicalChainConfig, CanonicalChainError, MarketSpec, MortalitySpec, canonical_v3_chain,
};
pub use disability::{
    DISABILITY_CARE_CATEGORY, DisabilityData, DisabilityEpisode, DisabilityError,
    DisabilityMortalityCoupling, DisabilityPathState, DisabilitySampler, MemberOccupation,
    ResidualLossMixture,
};
pub use frozen_driver::{DriverOrLive, FrozenDriver, ReplayChain};
pub use household_state::HouseholdSnapshot;
pub use income_seam::{LiveSalaryRead, SalaryStream, member_salary_streams};
pub use joint_mc::{JointMCPathState, JointMCSamplerChain};
pub use kernel::{KernelRunner, KernelView};
pub use mock::MockSampler;
pub use mock_strategy::MockStrategy;
pub use mortality::{
    MortalityError, MortalityMetadata, MortalityPathState, MortalitySampler, MortalityTable,
    PerSexQx,
};
pub use portfolio_state::{HousingPosition, PortfolioState};
pub use runner::{CompletedPathScratch, MCRunner, PathResult, PathSession};
pub use sampler::Sampler;
pub use sampler_chain::SamplerChain;
pub use strategy::{DecoratesStrategy, NoStrategy, Strategy, StrategySeams};
pub use strategy_view::StrategyView;
pub use tax_state::{TaxState, TaxView};
pub use unemployment::{
    EquityDrawdownTracker, OccupationClass, UnemploymentData, UnemploymentError,
    UnemploymentPathState, UnemploymentSampler,
};
pub use view::{CashflowView, MarketView, PortfolioView, PreferenceView, SimView};

/// Paired empirical security-return overlays for household trade evaluation.
pub mod security_risk;

pub mod forecast_source;
pub mod market_forecast;

pub mod reference_world;
