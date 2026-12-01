//! Money / decimal literals for test inputs.

use domain::currency::{CAD, Currency, USD};
use rust_decimal::Decimal;

/// Integer decimal literal: `dec(5_000)` → `Decimal` 5000 (scale 0).
pub fn dec(n: i64) -> Decimal {
    Decimal::from(n)
}

/// USD money literal from whole dollars: `usd(5_000)`.
pub fn usd(n: i64) -> Currency<USD> {
    Currency::new(dec(n))
}

/// CAD money literal from whole dollars: `cad(5_000)`.
pub fn cad(n: i64) -> Currency<CAD> {
    Currency::new(dec(n))
}
