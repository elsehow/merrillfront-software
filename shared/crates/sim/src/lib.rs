//! Scheduled account simulation, and the household state and opening trades the command line
//! reads.

pub mod account_ledger;
pub(crate) mod account_market;
pub(crate) mod account_routing;
pub(crate) mod action;
pub mod block_bootstrap;
pub(crate) mod foreign_dividend;
pub mod horizon;
pub mod household_state;
pub(crate) mod housing_accounting;
pub(crate) mod inflation;
pub(crate) mod lot_selection;
pub(crate) mod mortgage;
pub mod opening_sales;
pub mod portfolio_state;
pub mod realization;
pub mod runner;
pub(crate) mod unpaid_spending;
pub(crate) mod withdrawal_sourcing;

pub use account_routing::proportional_by_balance;
pub use block_bootstrap::block_bootstrap_indices;
pub use portfolio_state::PortfolioState;
