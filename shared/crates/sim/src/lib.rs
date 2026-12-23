//! Scheduled account simulation and the account state it runs on.
//!
//! - `account_ledger` — the scheduled account ledger: holdings, lot index and
//!   the dated cash, withdrawal and tax-settlement steps.
//! - `runner` — the monthly turn that drives the ledger.
//! - `portfolio_state` — the units and rounding the ledger shares with the
//!   proved books.
//! - `block_bootstrap` — block-bootstrap index draws.

pub mod account_ledger;
pub mod block_bootstrap;
pub(crate) mod portfolio_state;
pub mod runner;
