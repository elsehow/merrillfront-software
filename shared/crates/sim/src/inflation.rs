//! One observed US-dollar price history for nominal contracts, tax basis and
//! cashflow valuation. Both deck names refer to that same numeraire. This reads
//! the already sampled market row; it never draws another inflation path.
use domain::symbol::Symbol;
use market::MarketProjection;
use rust_decimal::{Decimal, prelude::ToPrimitive};

pub const US_CONTRACT: &str = "SYNTH_US_CONTRACT_INFLATION";
/// Canadian contract inflation, sampled on the same core historical calendar.
pub const CA_CONTRACT: &str = "SYNTH_CA_CONTRACT_INFLATION";
pub const LEGACY: &str = "SYNTH_INFLATION";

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

pub(crate) fn selected_symbol(market: &MarketProjection) -> Option<Symbol> {
    let contract = Symbol::new(US_CONTRACT);
    let legacy = Symbol::new(LEGACY);
    match (market.latest(&contract), market.latest(&legacy)) {
        (Some(a), Some(b)) => {
            assert_eq!(a, b, "conflicting observed inflation series");
            assert_eq!(
                market.latest_at(&contract),
                market.latest_at(&legacy),
                "inflation series have different observation dates"
            );
            Some(contract)
        }
        (Some(_), None) => Some(contract),
        (None, Some(_)) => Some(legacy),
        (None, None) => None,
    }
}

pub fn observed_monthly(market: &MarketProjection) -> Option<f64> {
    let symbol = selected_symbol(market)?;
    let rate = market
        .latest(&symbol)
        .unwrap()
        .value()
        .to_f64()
        .expect("observed inflation must be representable");
    assert!(rate.is_finite() && rate > -1., "invalid observed inflation");
    Some(rate)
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

/// Cashflows are credited/consumed before this month's growth. Keep the
/// closing history for assets and resource export; use the preceding closing
/// price (initially one) for cashflows in this month. No resampling occurs.
pub(crate) fn cashflow_opening_levels(
    closing: &std::collections::BTreeMap<cashflow::YearMonth, Decimal>,
) -> std::collections::BTreeMap<cashflow::YearMonth, Decimal> {
    let mut previous = Decimal::ONE;
    closing
        .iter()
        .map(|(month, level)| {
            assert!(*level > Decimal::ZERO, "invalid closing price level");
            let opening = previous;
            previous = *level;
            (*month, opening)
        })
        .collect()
}
