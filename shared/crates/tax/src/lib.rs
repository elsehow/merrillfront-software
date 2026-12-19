//! Dual-jurisdiction tax engine (US federal + CA federal + BC provincial +
//! US-CA Treaty): the annual return of each country, reconciled through the
//! foreign tax credit and the treaty articles.

pub mod annual;
pub mod arithmetic;
pub mod brackets;
pub mod bridge;
pub mod income;
pub mod quantity;

pub use annual::{AnnualReturn, Jurisdiction, TaxLineKey, TaxYear};
pub use brackets::{Bracket, BracketTable};
pub mod ca;
pub mod engine;
pub mod numeraire;
pub mod replacement_window;
pub mod treatment;
pub mod us;
