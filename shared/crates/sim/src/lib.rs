//! Scheduled account simulation and the account state it runs on.
//!
//! - `account_ledger` — the scheduled account ledger: holdings, lot index and
//!   the dated cash, withdrawal and tax-settlement steps.
//! - `runner` — the monthly turn that drives the ledger.
//! - `portfolio_state` — per-account live state: sleeves, lots, cash books,
//!   purchase policies, cost books and wash-sale bookkeeping.
//! - `opening_sales` — the opening portfolio state and the opening trades.
//! - `realization` — realized gains and the tax lines they produce.
//! - `household_state`, `horizon` — household membership and the simulation
//!   horizon derived from it.
//! - `block_bootstrap` — block-bootstrap index draws.
//! - `account_routing`, `account_market`, `inflation`, `lot_selection` —
//!   crate-private helpers.

pub mod account_ledger;
pub(crate) mod account_market;
pub(crate) mod account_routing;
pub mod block_bootstrap;
pub mod horizon;
pub mod household_state;
pub(crate) mod inflation;
pub(crate) mod lot_selection;
pub mod opening_sales;
pub mod portfolio_state;
pub mod realization;
pub mod runner;

pub use account_routing::proportional_by_balance;
pub use portfolio_state::PortfolioState;
