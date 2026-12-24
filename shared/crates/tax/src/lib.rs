//! Dual-jurisdiction tax engine (US federal + CA federal + BC provincial +
//! US-CA Treaty): the annual return of each country, reconciled through the
//! foreign tax credit and the treaty articles.

pub mod brackets;
pub mod income;

pub use brackets::{Bracket, BracketTable};
pub mod ca;
pub mod engine;
pub mod us;
