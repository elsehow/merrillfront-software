//! Phantom-typed currency. Mixing currencies is a compile error.
//!
//! `Currency<USD> + Currency<CAD>` does not typecheck. Cross-currency conversion
//! is explicit.

use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::marker::PhantomData;
use std::ops::{Add, Mul, Sub};

/// United States Dollar tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct USD;

/// Canadian Dollar tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct CAD;

/// Amount of money in currency `C`. Exact decimal arithmetic; no floats.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(transparent, bound = "")]
pub struct Currency<C>(
    #[serde(with = "crate::decimal_serde")] Decimal,
    PhantomData<C>,
);

impl<C> Currency<C> {
    pub fn new(amount: Decimal) -> Self {
        Self(amount, PhantomData)
    }

    pub fn zero() -> Self {
        Self::new(Decimal::ZERO)
    }

    pub fn amount(&self) -> Decimal {
        self.0
    }
}

impl<C> Add for Currency<C> {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self::new(self.0 + other.0)
    }
}

impl<C> Sub for Currency<C> {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        Self::new(self.0 - other.0)
    }
}

/// Money times a number that is not money.
impl<C> Mul<Decimal> for Currency<C> {
    type Output = Self;
    fn mul(self, times: Decimal) -> Self {
        Self::new(self.0 * times)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn money_is_read_and_written_as_text_only() {
        let read: Currency<USD> = serde_json::from_str("\"123.450\"").unwrap();
        assert_eq!(read.amount(), Decimal::new(123_450, 3));
        assert_eq!(serde_json::to_string(&read).unwrap(), "\"123.450\"");
        assert!(serde_json::from_str::<Currency<USD>>("123.45").is_err());
    }
}
