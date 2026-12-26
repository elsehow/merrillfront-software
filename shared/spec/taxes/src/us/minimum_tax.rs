//! The minimum tax (`Law/US/MinimumTax.lean`): §55.

use crate::schedule::{owed_all, rate_of, Schedule};
use crate::us::capital_gains::stacked;
use crate::us::rates::Exemption;
use crate::{min, sub};

/// The exemption allowed at `amti` (`Exemption.allowed`).
pub fn allowed(e: &Exemption, rate: u128, amti: u128) -> u128 {
    sub(e.amount, rate_of(rate, sub(amti, e.phase_out_from)))
}

/// The tentative minimum tax on an excess with a gain in it
/// (`US.tentative`).
pub fn tentative(m: &Schedule, c: &Schedule, excess: u128, gain: u128, regular_base: u128) -> u128 {
    let g = min(gain, excess);
    min(
        owed_all(m, excess),
        stacked(m, c, sub(excess, g), g, regular_base),
    ) / 1000000
}
