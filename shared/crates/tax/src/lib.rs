//! Dual-jurisdiction tax engine (US federal + CA federal + BC provincial +
//! US-CA Treaty). Event-sourced projections fold the EventLog into
//! AnnualReturn line items per jurisdiction; TreatyProjection reconciles
//! via FTC + treaty articles.
//!
//! See arch doc § Tax Engine and ADR 0035 (forthcoming — see beads
//! merrillfront-9zk.44) for design rationale.
//!
//! Public re-exports land alongside their implementations in later
//! sub-epic tasks.

pub mod annual;
pub mod arithmetic;
pub mod brackets;
pub mod bridge;
pub mod income;
pub mod quantity;

pub use annual::{AnnualReturn, Jurisdiction, TaxLineKey, TaxYear};
pub use brackets::{Bracket, BracketTable};
pub mod ca;
pub mod currency_exchange;
pub mod custody;
pub mod custody_identity;
pub mod engine;
pub mod facet;
pub mod foreign_equity;
pub mod fx;
pub mod lines;
pub mod numeraire;
pub mod projection;
pub mod replacement_window;
pub mod rules;
pub mod state;
pub mod treatment;
pub mod treaty;
pub mod us;
pub mod wash_sale;

pub use facet::{BcResolver, CaResolver, TaxFacetResolver, UsResolver};
pub use foreign_equity::{
    FOREIGN_EQUITY_TAX_TABLE, ForeignEquityTableError, ForeignEquityTaxProfile,
    ForeignEquityTaxTable, load_foreign_equity_tax_table,
};
pub use projection::TaxReturnProjection;

// `oracle` is a test-utility module: naive-from-the-pub reimplementations
// used as a cross-check reference in property tests under `crates/tax/tests/`.
// Exposed unconditionally because integration tests cannot see `#[cfg(test)]`
// items in lib.rs.
pub mod oracle;

// `test_macros` exposes the `boundary_cases!` declarative macro used by
// integration tests under `crates/tax/tests/boundaries_*.rs`. The macro
// uses `#[macro_export]`, so it lands at the crate root as
// `tax::boundary_cases!`; `pub mod` keeps the macro's doc comments
// reachable via `cargo doc`.
pub mod test_macros;
