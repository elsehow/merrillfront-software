//! The FX-at-settlement convention — the single source of truth both the
//! in-path DEBIT (`settlement_rewriter.rs`) and the REPORT (`report.rs`) share
//! for deriving the CAD→USD rate the tax seam settles at (merrillfront-xdrz).
//!
//! Both orchestrations read the path's `SYNTH_CADUSD` leg and map its level to
//! a CAD→USD [`ExchangeRate`] via [`tax::fx::cad_to_usd_rate_from_level`], with
//! the `None → tax::fx::pinned_cad_usd()` fallback for a market sampler without
//! an FX leg (byte-identical to v2.0.0). Lifting that mapping here is what keeps
//! the two from diverging again: before, the debit re-derived the rate each
//! settlement turn from `view.market().latest_return` while the report derived
//! ONE rate from the latest whole-path level and applied it to every year —
//! so on a live-FX path the reported tax was wrong on its own terms (year-Y
//! income converted at the final-year rate). Now both call the SAME convention,
//! and the report derives a PER-SETTLEMENT-YEAR rate from a market projection
//! cut off at that year's settlement turn (see `report::path_tax_totals`).
//!
//! Pure-functional: a level → rate map, no I/O, no clock, no globals.

use domain::currency::{CAD, ExchangeRate, USD};
use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use market::MarketProjection;

/// The `SYNTH_CADUSD` symbol — the bootstrap FX leg (level is USD/CAD; the
/// CAD→USD rate is its reciprocal). Named once so the debit and the report
/// can never read a different symbol.
pub const SYNTH_CADUSD: &str = "SYNTH_CADUSD";

/// Map a `SYNTH_CADUSD` level read (the `latest`/`latest_return` result) to the
/// CAD→USD rate the tax seam settles at. `Some(level)` → its reciprocal via
/// [`tax::fx::cad_to_usd_rate_from_level`]; `None` (no FX leg) → the pinned
/// constant, so a sampler without FX settles byte-identically to v2.0.0.
///
/// This is the convention both the DEBIT (`view.market().latest_return`) and
/// the REPORT (`MarketProjection::latest`) feed their lookup result into.
pub fn fx_rate_from_level(level: Option<ReturnRate>) -> ExchangeRate<CAD, USD> {
    match level {
        Some(level) => tax::fx::cad_to_usd_rate_from_level(level.value()),
        None => tax::fx::pinned_cad_usd(),
    }
}

/// Derive the CAD→USD settlement rate from a `MarketProjection` by reading its
/// latest `SYNTH_CADUSD` level and mapping it via [`fx_rate_from_level`]. The
/// REPORT side builds a projection cut off at each settlement turn (via
/// `events::project(log, &MarketProjector, Some(turn))`) and calls this, so the
/// year's reported rate matches the rate the debit read at that turn.
pub fn fx_rate_at(market: &MarketProjection) -> ExchangeRate<CAD, USD> {
    fx_rate_from_level(market.latest(&Symbol::new(SYNTH_CADUSD)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    #[test]
    fn none_level_is_the_pinned_rate() {
        assert_eq!(
            fx_rate_from_level(None).rate(),
            tax::fx::pinned_cad_usd().rate(),
            "no FX leg → the pinned v2.0.0 constant"
        );
    }

    #[test]
    fn some_level_is_its_reciprocal() {
        // level 1.25 (USD/CAD) → CAD→USD = 1/1.25 = 0.80.
        let level = ReturnRate::new(Decimal::new(125, 2));
        assert_eq!(
            fx_rate_from_level(Some(level)).rate(),
            tax::fx::cad_to_usd_rate_from_level(Decimal::new(125, 2)).rate(),
        );
    }
}
