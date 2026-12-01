//! Market event payload family.
//!
//! `ReturnsObserved` — one event per (symbol, turn). Carries a monthly
//! non-log return as a typed `ReturnRate`. Single-symbol shape (vs.
//! multi-symbol-per-event) so the variant composes cleanly when the symbol
//! universe grows past Phase 1c's two synthetic symbols.

use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use serde::{Deserialize, Serialize};

/// Facts about market behavior, emitted by `Sampler` impls in `crates/sim/`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MarketEvent {
    /// A single symbol's monthly return for the turn at which this event's
    /// envelope `occurred_at` lands. Non-log; matches the convention of
    /// `bengmathew/tpaw`'s `HistoricalReturnEntry { stocks: f32, bonds: f32 }`.
    ReturnsObserved { symbol: Symbol, return_: ReturnRate },
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    #[test]
    fn returns_observed_serde_roundtrip() {
        let ev = MarketEvent::ReturnsObserved {
            symbol: Symbol::new("SYNTH_STOCKS"),
            return_: ReturnRate::new(Decimal::new(73, 4)), // 0.0073
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: MarketEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }
}
