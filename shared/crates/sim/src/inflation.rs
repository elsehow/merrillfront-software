//! One observed US-dollar price history for nominal contracts, tax basis and
//! cashflow valuation. Both deck names refer to that same numeraire. This reads
//! the already sampled market row; it never draws another inflation path.
use rust_decimal::Decimal;

/// The price level of a particular accounting state, which can precede the
/// latest sampled month until that state's growth/basis step is applied.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct AccountingPriceLevel(f64);

impl Default for AccountingPriceLevel {
    fn default() -> Self {
        Self(1.)
    }
}

impl AccountingPriceLevel {
    pub(crate) fn from_checkpoint(value: f64) -> Result<Self, &'static str> {
        if !value.is_finite() || value <= 0. {
            return Err("invalid archived accounting price level");
        }
        Ok(Self(value))
    }
    pub(crate) fn value(self) -> f64 {
        self.0
    }
    pub(crate) fn advance(&mut self, inflation: f64) {
        advance_price_level(&mut self.0, inflation);
    }
}

pub(crate) fn advance_price_level(level: &mut f64, inflation: f64) -> Decimal {
    assert!(
        inflation.is_finite() && inflation > -1.,
        "invalid observed inflation"
    );
    *level *= 1. + inflation;
    assert!(
        level.is_finite() && *level > 0.,
        "invalid accumulated price level"
    );
    Decimal::from_f64_retain(*level)
        .filter(|p| *p > Decimal::ZERO)
        .expect("price level cannot be represented without losing its value")
}
