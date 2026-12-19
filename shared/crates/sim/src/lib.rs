//! Scheduled account simulation and the account state it runs on.
//!
//! - `account_ledger` — the scheduled account ledger: holdings, lot index and
//!   the dated cash, withdrawal and tax-settlement steps.
//! - `runner` — the monthly turn that drives the ledger.
//! - `portfolio_state` — the units and rounding the ledger shares with the
//!   proved books.
//! - `realization` — the holding-period rule and the step-up at a death.
//! - `block_bootstrap` — block-bootstrap index draws.

pub mod account_ledger;
pub mod block_bootstrap;
pub(crate) mod portfolio_state;
pub mod realization;
pub mod runner;
