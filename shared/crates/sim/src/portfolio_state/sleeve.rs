use super::{RuntimeLot, quotes};
use domain::symbol::Symbol;
use std::collections::BTreeMap;

/// One asset-class sleeve within an account: a market value plus the lot
/// ledger backing it. Common prices originate in `value / Σ(quantity · price_weight)`
/// and are retained across priced custody changes (ADR 0041, applied per sleeve). The pre-0043 single-pool account is the
/// degenerate one-sleeve case.
#[derive(Debug, Clone, PartialEq, Default, serde::Serialize, serde::Deserialize)]
pub struct Sleeve {
    value: f64,
    pub lots: Vec<RuntimeLot>,
    /// Modeled quotes retained after the last units leave; never phantom lots.
    pub(crate) unheld_quotes: BTreeMap<Symbol, f64>,
    /// A source quote retained across a priced custody change. The coordinate
    /// snapshot prevents reuse after an unrelated direct value/unit mutation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) quote_anchor: Option<quotes::QuoteAnchor>,
}

impl Sleeve {
    pub fn new(value: f64, lots: Vec<RuntimeLot>) -> Self {
        let mut sleeve = Self {
            lots,
            ..Self::default()
        };
        sleeve.set_value(value);
        sleeve
    }

    pub fn value(&self) -> f64 {
        self.value
    }

    pub(crate) fn set_value(&mut self, value: f64) {
        debug_assert!(
            value.is_finite() && value >= 0.0,
            "sleeve value must be finite and not negative, got {value}"
        );
        self.value = value;
    }
}

#[cfg(all(test, debug_assertions))]
mod tests {
    use super::Sleeve;

    #[test]
    #[should_panic(expected = "sleeve value must be finite and not negative")]
    fn a_negative_residual_cannot_become_a_sleeve_value() {
        let total: f64 = 0.3;
        Sleeve::default().set_value(total - total.next_up());
    }

    #[test]
    #[should_panic(expected = "sleeve value must be finite and not negative")]
    fn an_undefined_price_cannot_become_a_sleeve_value() {
        Sleeve::new(f64::NAN, Vec::new());
    }
}
