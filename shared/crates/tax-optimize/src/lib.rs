//! Tax-aware optimization: the household composition search, rebalance warnings and
//! the annual tax settlement they and the read model share.

pub mod asset_location;
pub mod composition;
pub(crate) mod composition_economic;
pub mod composition_optimizer;
pub mod composition_paper;
pub mod composition_scenario;
pub(crate) mod returns;
pub mod settle;
pub(crate) mod terminal;
pub mod threader;

pub use returns::per_member_returns_for_year;
pub use settle::settle_year;
pub use terminal::household_from_log;
pub use threader::YearThreader;

pub use settle::{
    SettleOutcome, SurvivorFilingState, YearSettlement, filing_status_for_year,
    settle_year_terminal,
};

pub mod rebalance_warnings;
