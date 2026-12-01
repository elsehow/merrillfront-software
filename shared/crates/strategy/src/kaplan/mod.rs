//! Kaplan net-worth-amortization strategy family (ADR 0122, tk 7q3vr8).
//!
//! The Idzorek–Kaplan lifecycle model's consumption + allocation rule as a
//! budget-mode arm: `CD(t) = (F + H − L_ess)/Δ(t)` offered to the flex
//! schedule as the month's budget, and the balance-sheet allocation
//! `θ·W − β_HC·H + β_L·L` on the two-asset deck. θ is enumerated as three
//! registry variants (`kaplan-b-t55` / `-t75` / `-t100`), never searched.
//!
//! - [`math`] — the pure workbook-derived math (SDF, covariance-adjusted
//!   discounting, amortization divisor), pinned to the Python reference
//!   port at `~/Projects/kaplan-lifecycle` by `tests/kaplan_cross_check.rs`.
//! - [`strategy`] — `KaplanBudgetStrategy` (the `Strategy` impl).
//! - [`variants`] — the fixed-θ arm newtypes.
//! - [`with_housing`] — the θ arms wearing the housing overlay
//!   (`kaplan-h-t*`), so they run on plans carrying the buy catalogue.

pub mod math;
pub mod strategy;
pub mod variants;
pub mod with_housing;

pub use strategy::{KaplanBudgetStrategy, KaplanParams};
pub use variants::{KaplanBudgetT55, KaplanBudgetT75, KaplanBudgetT100};
pub use with_housing::{
    KaplanHousingT55, KaplanHousingT75, KaplanHousingT100, KaplanWithHousingParams,
};
