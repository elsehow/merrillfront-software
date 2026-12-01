//! `PreferenceSnapshot` — the user's plan-level preference values.
//!
//! Direct value struct, not event-sourced. The original `PreferenceEvent`
//! vocabulary was deleted as unused infrastructure (no producer existed
//! outside tests); v1.1 will revisit whether preferences need a real event
//! family from real producer requirements.
//!
//! Every field is `Option<T>`. "Never set" is a legitimate state; whether
//! it's an error or a usable default is the consuming strategy's call.

use domain::currency::{Currency, USD};
use serde::{Deserialize, Serialize};

/// Risk aversion (γ). Range: (0, ∞]. γ=∞ encodes maximum risk aversion.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct Gamma(pub f64);

/// Pure rate of time preference (ρ, Merton's subjective discount rate).
/// Annual. Any real; 0.0 = no impatience. Higher = more impatient.
/// Maps to TPAW upstream's protobuf `time_preference` field. Consumed
/// by TPAW (enters Merton's optimal spending tilt formula); Phase 3
/// scoring also reads it as β = exp(-ρ·Δt) for utility discount.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct TimePreference(pub f64);

/// Additive override on top of Merton's optimal spending tilt. Annual.
/// Any real; 0.0 = use Merton's optimal tilt without override. Maps to
/// TPAW upstream's protobuf `additional_annual_spending_tilt`.
/// Strategy-side knob (TPAW + SPAW); not consumed by scoring.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct SpendingTilt(pub f64);

#[derive(Debug, Clone, Default, PartialEq)]
pub struct PreferenceSnapshot {
    pub gamma: Option<Gamma>,
    pub discretionary_spending_floor: Option<Currency<USD>>,
    pub discretionary_spending_ceiling: Option<Currency<USD>>,
    /// Pure time preference (Merton ρ). Preference-side; consumed by
    /// both TPAW (Merton's optimal tilt) and Phase 3 scoring (β for
    /// intertemporal discount).
    pub time_preference: Option<TimePreference>,
    /// Additive override on Merton-optimal spending tilt. Strategy-side
    /// knob (TPAW + SPAW); not consumed by scoring.
    pub additional_spending_tilt: Option<SpendingTilt>,
}
