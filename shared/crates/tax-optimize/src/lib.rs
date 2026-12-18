//! Tax-aware optimization layer wrapping strategy emissions.
//!
//! Middleware that sits between strategy decisions and the runner:
//!
//! - `WithdrawalSequencer` rewrites per-account attribution on
//!   `WithdrawalDecision` for tax-efficiency (e.g. tax-deferred-first
//!   in low-income years; Roth-last in high-income years).
//! - `AssetLocator` rewrites allocation trades for tax-efficient
//!   placement (bonds → tax-deferred; growth → Roth/taxable).
//!
//! See ADR 0038 (forthcoming — beads `merrillfront-9zk.47`) for
//! design rationale (middleware vs strategy-internal).
//!
//! Public re-exports land alongside the real implementations in
//! later Sub-epic D tasks.

pub mod asset_location;
pub mod chained_rewriter;
pub mod composition;
pub mod composition_economic;
pub mod composition_optimizer;
pub mod composition_paper;
pub mod composition_scenario;
pub mod fx_settlement;
pub mod nominal_cache;
pub mod nominal_report;
pub mod returns;
pub mod rewriter;
mod sequencer_cache;
#[cfg(test)]
mod sequencer_cache_parity;
pub mod sequencing;
pub mod settle;
mod settlement_cache;
#[cfg(test)]
mod settlement_cache_parity;
mod settlement_payments;
pub mod settlement_rewriter;
pub mod terminal;
pub mod threader;

pub use chained_rewriter::ChainedRewriter;
pub use fx_settlement::{fx_rate_at, fx_rate_from_level};
pub use returns::{
    per_member_returns, per_member_returns_at_fx, per_member_returns_by_year_at_fx,
    per_member_returns_for_year, per_member_returns_for_year_at_fx,
};
pub use rewriter::SequencerRewriter;
pub use settle::{
    SettleOutcome, SurvivorFilingState, YearSettlement, filing_status_for_year, settle_year,
    settle_year_terminal,
};
pub use settlement_rewriter::{TaxSettlementRewriter, settled_year};
pub use terminal::{
    all_deaths, first_death, household_empty, household_from_log, last_death,
    terminal_members_in_year,
};
pub use threader::YearThreader;

pub mod rebalance_warnings;
