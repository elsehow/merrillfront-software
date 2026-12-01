//! Market events: `MarketEvent` variants + codec.
//!
//! Owns the vocabulary for facts about prices and returns — the payload
//! family that samplers in `crates/sim/` emit. Symmetric to `crates/plan/`
//! owning Household/Person events.
//!
//! Phase 1c subset: `ReturnsObserved` only. `PriceObserved` / `FxObserved` /
//! `MarketDataUpdated` land when their downstream consumers need them.

pub mod asset_return;
pub mod bond;
pub mod calibration;
pub mod codec;
pub mod events;
pub mod historical;
pub mod observation;
pub mod projection;
pub mod state;
pub mod vendored;

// Vendored V7 historical-monthly-returns data files. Physically separated from
// `src/` because they're upstream-vendored constants, not merrillfront code.
// See `tools/drift_check_calibration/check.sh` for upstream-diff detection.
pub mod annualized_stats {
    include!(concat!(env!("OUT_DIR"), "/annualized_stats.rs"));
}
pub mod cape_regression_coefficients {
    include!(concat!(env!("OUT_DIR"), "/cape_regression_coefficients.rs"));
}

// The per-block-size empirical-stats tables (merrillfront-mf8) load their f32
// entries from CSV data files rather than living as literal arrays, so the
// loader is `src/` code while the data stays under `data/`.
pub mod empirical_stats_bonds;
mod empirical_stats_loader;
pub mod empirical_stats_stocks;

pub use asset_return::AssetReturn;
pub use events::MarketEvent;
pub use historical::V7_OBSERVATIONS;
pub use observation::{AssetId, MacroIndicators, MarketObservation};
pub use projection::{MarketProjection, MarketProjector};
pub use state::MarketState;

// `::events` is the extern crate, disambiguated from the local `mod events`
// declared above. The codec error is shared across all event families;
// re-exported here so `market::CodecError` / `crate::CodecError` stay stable.
pub use ::events::CodecError;

/// Compiled observation profile, bound independently of runtime household input.
pub const DATA_PROFILE: &str = if cfg!(feature = "synthetic-data") {
    "invented-development-observations-v2"
} else {
    "historical-with-licensed-gfd"
};

pub const SYNTHETIC_DATA: bool = cfg!(feature = "synthetic-data");
