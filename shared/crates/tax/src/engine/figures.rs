//! A year's figures at the year's exchange rate, and amounts in whole cents.
//!
//! The engine has one unit of account. Production's runs settle in US
//! dollars, so every Canadian dollar figure is converted at the year's
//! exchange rate: a schedule's tax is homogeneous in its thresholds and the
//! income it taxes, so Canadian tax on US-dollar income under converted
//! thresholds is the Canadian-dollar tax, converted, up to a cent's rounding.

use super::EngineError;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use taxes::canada::at_rate::canada_at;
use taxes::canada::income_tax::Rates;
use taxes::enacted::{self, FIRST, LAST};
use taxes::us::rates::Figures;

/// What each country has enacted for `year`, Canada's in US cents at
/// `usd_per_cad`. A return is assessed on its own year's law or not at all.
pub fn enacted(year: i32, usd_per_cad: Decimal) -> Result<(Figures, Rates), EngineError> {
    let known = u32::try_from(year).ok();
    let known = known.filter(|year| (FIRST..=LAST).contains(year));
    let known = known.ok_or(EngineError::NoTables(year))?;
    let (num, den) = quote(usd_per_cad)?;
    let canada = canada_at(&enacted::canada(known), num, den);
    Ok((enacted::us(known), canada))
}

/// A positive quote as a fraction: its digits over a power of ten, held to 18
/// significant digits (the reciprocal of a published rate has 28), so that
/// every figure times it fits.
fn quote(rate: Decimal) -> Result<(u128, u128), EngineError> {
    if rate <= Decimal::ZERO {
        return Err(EngineError::Currency);
    }
    let rate = rate.round_sf(18).ok_or(EngineError::Currency)?.normalize();
    let num = u128::try_from(rate.mantissa()).map_err(|_| EngineError::Currency)?;
    if num >= 1 << 64 {
        return Err(EngineError::Currency);
    }
    Ok((num, 10_u128.pow(rate.scale())))
}

/// Whole cents of `dollars`, rounded to the nearest cent; nothing below zero.
pub(super) fn cents(dollars: Decimal) -> u128 {
    signed_cents(dollars).max(0).unsigned_abs()
}

/// Signed whole cents of `dollars`, rounded to the nearest cent.
pub fn signed_cents(dollars: Decimal) -> i128 {
    (dollars * Decimal::ONE_HUNDRED)
        .round()
        .to_i128()
        .unwrap_or(0)
}

/// Dollars of `cents`.
pub fn dollars(cents: u128) -> Decimal {
    Decimal::from_i128_with_scale(cents as i128, 2)
}
