//! Hazard toggle config + canonical joint-chain construction.

use domain::id::MemberId;
use sim::canonical_chain::{CanonicalChainConfig, MarketSpec, MortalitySpec, canonical_v3_chain};
use sim::disability::{MemberOccupation, ResidualLossMixture};
use sim::joint_mc::JointMCSamplerChain;

use crate::market_fixtures::{flat_market_series, flat_market_series_with_fx};
use crate::mortality::{bare_table_path, high_hazard_table};
use crate::time::ts;
use crate::{NON_PARITY_FX, START};

/// Per-hazard activation for a chain. Each toggle defaults to INERT; flip one
/// at a time for the P1 attribution probes.
#[derive(Clone)]
pub struct HazardToggles {
    /// Disability: `false` ⇒ incidence_multiplier 0.0 (inert, never onsets);
    /// `true` ⇒ 1000.0 (forced onset — matches disability.rs fixtures).
    pub disability_active: bool,
    /// Unemployment: `false` ⇒ separation pin 0.0 (inert); `true` ⇒ pin 1.0
    /// (forced separation). ABSOLUTE pin, so the market path is held identical
    /// across arms and the separation is the only difference (clean P1).
    pub unemployment_active: bool,
    /// FX: `false` ⇒ parity series (1 CAD = 1 USD); `true` ⇒ a non-parity level.
    pub fx_active: bool,
}

impl HazardToggles {
    /// All hazards inert — the P0 baseline.
    pub fn all_inert() -> Self {
        Self {
            disability_active: false,
            unemployment_active: false,
            fx_active: false,
        }
    }

    /// Disability + unemployment both forced (FX parity) — for P2, where all
    /// hazard classes must fire on one path.
    pub fn disability_and_unemployment() -> Self {
        Self {
            disability_active: true,
            unemployment_active: true,
            fx_active: false,
        }
    }
    pub fn disability_only() -> Self {
        Self {
            disability_active: true,
            ..Self::all_inert()
        }
    }
    pub fn unemployment_only() -> Self {
        Self {
            unemployment_active: true,
            ..Self::all_inert()
        }
    }
    pub fn fx_only() -> Self {
        Self {
            fx_active: true,
            ..Self::all_inert()
        }
    }
}

/// Build a four-sampler chain for the salaried household with the given hazard
/// toggles, routed through the canonical constructor. Flat zero-return market
/// (so unemployment's market term is inert and the absolute pin is the sole
/// separation driver; FX leg set by `toggles.fx_active`). `force_death` swaps in
/// the high-hazard mortality table. Flat ZERO-return market (delegates to
/// [`chain_with_toggles_and_market`] with a zero-return series so the income
/// hazards' market term is inert and the absolute pin / pre-draw is the sole
/// driver). Callers that need a non-zero constant return (the annuity longevity
/// arm, the P3 closed-form market-once check) use
/// [`chain_with_toggles_and_market`] directly.
pub fn chain_with_toggles(
    member: MemberId,
    toggles: &HazardToggles,
    force_death: bool,
) -> JointMCSamplerChain {
    chain_with_toggles_and_market(member, toggles, force_death, 0.0)
}

/// As [`chain_with_toggles`] but with an explicit flat stock return `stock_ret`.
/// The FX leg still tracks `toggles.fx_active` (parity vs `NON_PARITY_FX`); only
/// the equity return is parameterized. `chain_with_toggles` is the zero-return
/// specialization. Extracted for gr9g: the annuity longevity property needs a
/// positive return so the bare (un-annuitized) arm genuinely compounds, and the
/// P3 market-applied-once check needs a known constant `r` for the closed form.
pub fn chain_with_toggles_and_market(
    member: MemberId,
    toggles: &HazardToggles,
    force_death: bool,
    stock_ret: f64,
) -> JointMCSamplerChain {
    let series = if toggles.fx_active {
        flat_market_series_with_fx(stock_ret, NON_PARITY_FX)
    } else {
        flat_market_series(stock_ret)
    };

    let disability_overrides = if toggles.disability_active {
        vec![(member, forced_disability_occupation())]
    } else {
        vec![(member, inert_disability_occupation())]
    };

    let unemployment_separation_pin = Some(if toggles.unemployment_active {
        1.0
    } else {
        0.0
    });

    let table_path = bare_table_path();
    let mortality = if force_death {
        MortalitySpec::InMemory(Box::new(high_hazard_table()))
    } else {
        MortalitySpec::BareTableFile(&table_path)
    };

    canonical_v3_chain(CanonicalChainConfig {
        market: MarketSpec::Synthetic {
            series,
            block_size: 1,
        },
        mortality,
        anchor: ts(START.0, START.1),
        id_prefix: "hazard-pipeline",
        disability_overrides,
        unemployment_separation_pin,
        fx_level_pin: None,
        equity_real_drift_pin: None,
        house_real_drift_pin: None,
        forced_move_annual_prob: 0.0,
        block_size_override: None,
    })
    .expect("build canonical hazard-pipeline chain")
}

/// The {market, mortality}-only equivalent for P0: disability + unemployment
/// both inert. Per ADR 0059/0052 an inert added sampler is byte-identical, so
/// this is the baseline the all-inert four-sampler chain must reproduce
/// bit-for-bit. Built the SAME way (same series, ids, table) so the only
/// question is whether the inert hazards perturb the draw.
pub fn market_mortality_only(member: MemberId) -> JointMCSamplerChain {
    chain_with_toggles(member, &HazardToggles::all_inert(), false)
}

/// Forced-onset disability occupation (`incidence_multiplier: 1000.0` clamps to
/// the table's high bound → near-certain onset; matches disability.rs).
pub fn forced_disability_occupation() -> MemberOccupation {
    MemberOccupation {
        incidence_multiplier: 1000.0,
        residual_loss: ResidualLossMixture::resilient_white_collar_default(),
    }
}

/// Inert disability occupation (`incidence_multiplier: 0.0` → onset hazard
/// clamps to 0; pre-drawn at init_path, market-independent).
pub fn inert_disability_occupation() -> MemberOccupation {
    MemberOccupation {
        incidence_multiplier: 0.0,
        residual_loss: ResidualLossMixture::resilient_white_collar_default(),
    }
}
