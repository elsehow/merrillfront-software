//! Portfolio: `AccountEvent` + `TradeEvent` families, `Account` + `Lot`
//! projection state, `Holdings` projection.
//!
//! Mirrors `crates/plan/`: events.rs, builder.rs, codec/, projection.rs,
//! state.rs, tests/worked_example_*.rs.
//!
//! See `docs/architecture/2026-05-10-rust-monorepo-design.md`
//! § Portfolio + Accounts and `docs/plans/2026-05-22-portfolio-multi-account-design.md`.

pub mod acquisition_history;
pub mod band;
pub mod broker_cash;
pub mod builder;
pub mod codec;
pub mod error;
pub mod events;
pub mod projection;
pub mod replacement;
pub mod shelters;
pub mod state;
pub mod units;

pub use builder::{build_account_event, build_trade_event};
pub use error::PortfolioError;
pub use events::{AccountEvent, PortfolioEvent, TaxCountry, TradeEvent};
pub use projection::{
    AccountProjection, Books, HoldingsProjection, OpeningLotSourcesProjection, Pool,
    project_holdings,
};
pub use state::{Account, AccountHoldings, Holdings, Lot, LotBasis};
