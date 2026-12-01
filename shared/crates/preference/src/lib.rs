//! Preference values — γ, spending floor/ceiling, time-preference
//! (Merton ρ), additive spending-tilt override.
//!
//! Direct value struct (`PreferenceSnapshot`), not event-sourced. The
//! original `PreferenceEvent` vocabulary was deleted as unused
//! infrastructure (no producer existed outside tests). v1.1 will revisit
//! whether preferences need a real event family — designed from real
//! producer requirements, not from architectural symmetry with
//! `MarketEvent` / `CashflowEvent`.

pub mod snapshot;
pub mod view;

pub use snapshot::{Gamma, PreferenceSnapshot, SpendingTilt, TimePreference};
pub use view::PreferenceView;
