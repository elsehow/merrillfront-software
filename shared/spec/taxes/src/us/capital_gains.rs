//! The tax with a gain in it (`Law/US/CapitalGains.lean`): §1(h).

use crate::schedule::{owed_all, Schedule};
use crate::{min, sub};

/// §1(h)'s stacking (`US.stacked`).
pub fn stacked(s: &Schedule, c: &Schedule, base: u128, gain: u128, gain_base: u128) -> u128 {
    owed_all(s, base) + sub(owed_all(c, gain_base + gain), owed_all(c, gain_base))
}

/// The regular tax on taxable income with a gain in it (`US.gainsTax`).
pub fn gains_tax(s: &Schedule, c: &Schedule, taxable: u128, gain: u128) -> u128 {
    let g = min(gain, taxable);
    min(
        owed_all(s, taxable),
        stacked(s, c, sub(taxable, g), g, sub(taxable, g)),
    ) / 1000000
}
