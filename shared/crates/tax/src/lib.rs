//! Dual-jurisdiction tax engine (US federal + CA federal + BC provincial +
//! US-CA Treaty). Event-sourced projections fold the EventLog into
//! AnnualReturn line items per jurisdiction; TreatyProjection reconciles
//! via FTC + treaty articles.
//!
//! See the design rationale in the module docs.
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
pub mod custody;
pub mod custody_identity;
pub mod engine;
pub mod facet;
pub mod fx;
pub mod lines;
pub mod numeraire;
pub mod projection;
pub mod replacement_window;
pub mod treatment;
pub mod us;
pub mod wash_sale;

pub use facet::{BcResolver, CaResolver, TaxFacetResolver, UsResolver};
pub use projection::TaxReturnProjection;
