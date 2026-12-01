//! `canonical_v3_chain` — the ONE source of truth for the v3.0.0
//! [`JointMCSamplerChain`] `{market, disability, unemployment, mortality}`
//! (incl. the `SYNTH_CADUSD` FX leg). Bead `merrillfront-rygi`.
//!
//! Before this module, four sites hand-built the same four-sampler chain:
//!   1. the `finplan score` binary's private `build_joint_mc_chain`
//!      (`crates/cli/src/bin/finplan/score.rs`) — PRODUCTION,
//!   2. `crates/scoring/tests/integration.rs::build_joint_chain`,
//!   3. the `crates/sim/src/joint_mc.rs` test module's four `build_*_sampler`
//!      fns,
//!   4. (new) `crates/scoring/tests/hazard_pipeline.rs`.
//!
//! All four now route through [`canonical_v3_chain`]. The production path is
//! reproduced byte-for-byte by [`CanonicalChainConfig::production`] — same four
//! samplers, same fire order (fixed by [`JointMCSamplerChain`]'s field order),
//! same `SamplerId` strings (`"finplan-score-*"`), same `V7_OBSERVATIONS` series
//! at block 60, same default-overlay mortality, same vendored disability /
//! unemployment data, same default occupation class. The `cli` score-golden
//! suite (which diffs the binary's JSON output byte-for-byte) is the empirical
//! lock; the structural equivalence above is the reasoning.
//!
//! The test fixtures flip individual knobs off this same constructor:
//! - disability inert / forced via per-member [`MemberOccupation`]
//!   (`incidence_multiplier` 0.0 / 1000.0),
//! - unemployment inert / forced via the absolute separation pin (ADR 0060 seam;
//!   see [`UnemploymentSampler::with_separation_probability_pin`]),
//! - market series (incl. the `SYNTH_CADUSD` FX level) and block size,
//! - mortality table (a bare file, the default-overlay file, or an in-memory
//!   high-hazard table that forces a death within the horizon).

use std::path::Path;

use domain::id::MemberId;
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::SamplerId;
use market::MarketObservation;

use crate::block_bootstrap::BlockBootstrapSampler;
use crate::disability::{DisabilityData, DisabilitySampler, MemberOccupation};
use crate::forced_move::{ForcedMoveParams, ForcedMoveSampler};
use crate::joint_mc::JointMCSamplerChain;
use crate::mortality::{MortalitySampler, MortalityTable};
use crate::unemployment::{UnemploymentData, UnemploymentSampler};

/// Error building the canonical chain. Wraps the underlying per-sampler load
/// errors; the binary maps this into `anyhow` at its call site.
#[derive(Debug, thiserror::Error)]
pub enum CanonicalChainError {
    #[error("market: {0}")]
    Market(String),
    #[error("mortality: {0}")]
    Mortality(#[from] crate::mortality::MortalityError),
    #[error("disability: {0}")]
    Disability(#[from] crate::disability::DisabilityError),
    #[error("unemployment: {0}")]
    Unemployment(#[from] crate::unemployment::UnemploymentError),
}

/// How to source the block-bootstrap market series.
pub enum MarketSpec {
    /// Explicit date-aligned market and fund columns, constructed and validated
    /// before sampling. The same core block indices drive every column. This
    /// transports observations; source/tax admission is a separate requirement.
    Dated {
        deck: std::sync::Arc<crate::dated_market::DatedMarket>,
        block_size: u32,
    },
    /// PRODUCTION: the vendored TPAW V7 historical observations (1871–2025),
    /// stationary block of 60 months ≈ a business cycle. The `SYNTH_CADUSD` FX
    /// leg comes from the vendored CAD/USD series inside V7.
    V7Historical,
    /// TEST: caller-supplied observations + block size. The FX leg is whatever
    /// the supplied [`MarketObservation`]s carry (parity from
    /// `MarketObservation::test_fixture`, non-parity from
    /// `MarketObservation::test_fixture_with_fx`).
    Synthetic {
        series: Vec<MarketObservation>,
        block_size: u32,
    },
    /// ADR 0090: the GFD global developed-market panel as a whole-panel
    /// **time-block** bootstrap (each sampled month deals out every country's
    /// real-equity return + investable-cap proxy from the same real calendar
    /// month). Built directly from
    /// [`crate::global_developed::global_developed_columns`] via
    /// [`BlockBootstrapSampler::from_columns`] — `MarketObservation` is NOT
    /// involved (see that module's as-built note). Additive: `V7Historical`
    /// stays default + byte-identical. ADR §2 motivates `block_size ≈ 120`
    /// (multi-decade regimes), with sensitivity at 60 / 240.
    ///
    /// `equity` selects what the deck's `SYNTH_STOCKS` leg carries (inc3): the
    /// global cap-weight basket or the US home-tilt control. Both are built from
    /// the SAME panel + bootstrapped by the SAME index stream, so at a fixed seed
    /// the two arms are CRN-paired (the inc4 dominance substrate). Every strategy
    /// reads `SYNTH_STOCKS` / `SYNTH_BONDS` unchanged. `safe_asset` selects the
    /// `SYNTH_BONDS` leg (inc5/inc6): the inflation-risky US nominal bill or an
    /// inflation-protected (TIPS) constant-real asset.
    GlobalDeveloped {
        block_size: u32,
        equity: crate::global_developed::GlobalEquity,
        safe_asset: crate::global_developed::GlobalSafeAsset,
    },
    /// ADR 0074 inc2a: [`GlobalDeveloped`](Self::GlobalDeveloped) **plus the two
    /// global-developed housing legs** (`SYNTH_HOUSE_CAPGAIN` +
    /// `SYNTH_HOUSE_YIELD`, from the JST Macrohistory panel), drawn in the SAME
    /// shared block index as equities/macro/FX (so housing↔portfolio correlation
    /// is the historical one). Because JST housing ends in 2020, this deck samples
    /// only the OVERLAP calendar (1956–2020) where the full cross-section incl.
    /// housing was observed — a strictly different, shorter corpus than the
    /// equity-only `GlobalDeveloped` (1956–2026). A separate variant (not a flag on
    /// `GlobalDeveloped`) keeps every existing `GlobalDeveloped` site — and its
    /// goldens — byte-identical; selecting this deck is an explicit choice made
    /// only for plans that model housing (inc3+). The housing legs are *emitted*
    /// here; the real-property asset that *consumes* them lands in inc3.
    GlobalDevelopedWithHousing {
        block_size: u32,
        equity: crate::global_developed::GlobalEquity,
        safe_asset: crate::global_developed::GlobalSafeAsset,
    },
}

/// How to source the mortality table.
pub enum MortalitySpec<'a> {
    /// PRODUCTION: load the table WITH the default cohort-improvement + select
    /// overlays (bead f62s). `path = None` resolves the default vendored table.
    DefaultOverlays { path: Option<&'a Path> },
    /// TEST: load a bare period table from a file (no overlays) — the shape the
    /// `integration.rs` and `joint_mc.rs` test sites use.
    BareTableFile(&'a Path),
    /// TEST: a pre-built in-memory table (e.g. a high-hazard table that forces a
    /// `MemberDeceased` within the horizon for the fire-order property). Boxed —
    /// `MortalityTable` is large (per-age q_x maps), so an unboxed variant would
    /// bloat every `MortalitySpec` (clippy `large_enum_variant`).
    InMemory(Box<MortalityTable>),
}

/// Configuration for [`canonical_v3_chain`]. [`CanonicalChainConfig::production`]
/// reproduces the binary's chain exactly; the test fixtures flip one knob at a
/// time.
///
/// Occupation classes are NOT a field: production assigns none (every member
/// uses the sampler's default research/tech class via `load_default`), and no
/// production code derives a class from household state. Tests that need the
/// EI-eligible planner class set it on the returned chain's sampler directly
/// (the `with_member_class` builder is public) — keeping this config minimal.
pub struct CanonicalChainConfig<'a> {
    /// Market series source.
    pub market: MarketSpec,
    /// Mortality table source.
    pub mortality: MortalitySpec<'a>,
    /// Horizon-start anchor — drives the bootstrap and the default-table
    /// resolution. (Mortality resolution ignores it; it is the market anchor.)
    pub anchor: Timestamp,
    /// `SamplerId` prefix. Production uses `"finplan-score"`, yielding
    /// `"finplan-score-market"`, `"finplan-score-mortality"`, etc. — identical
    /// to the pre-extraction binary.
    pub id_prefix: &'a str,
    /// Per-member disability occupation overrides. Empty ⇒ the vendored
    /// resilient-white-collar default for every member (production). Tests pass
    /// `incidence_multiplier: 0.0` (inert) or `1000.0` (forced).
    pub disability_overrides: Vec<(MemberId, MemberOccupation)>,
    /// Absolute per-turn unemployment separation-probability pin (ADR 0060
    /// seam). `None` ⇒ market-conditioned (production). `Some(0.0)` ⇒ inert,
    /// `Some(1.0)` ⇒ forced.
    pub unemployment_separation_pin: Option<f64>,
    /// CAD/USD real-FX **level** pin (the `--fx_risk off` seam). `None` ⇒ the
    /// FX hazard is LIVE: the `SYNTH_CADUSD` leg carries each bootstrapped
    /// month's realized level, so FX variance + crash-time flight-to-USD
    /// co-movement flow into the spending numéraire and the tax seam (ADR 0054,
    /// production). `Some(level)` ⇒ every observation's `cad_usd` leg is
    /// flattened to that constant USD/CAD level BEFORE the sampler is built, so
    /// the leg emits one fixed rate every turn (no FX variance) — the FX hazard
    /// is OFF while the column stays present (so emission order / EventId
    /// sequence are unchanged; both seams just see a constant rate). The level
    /// is USD/CAD (≈1.37 = USD 1 → CAD 1.37); the tax seam's CAD→USD rate is its
    /// reciprocal (`tax::fx::cad_to_usd_rate_from_level`).
    pub fx_level_pin: Option<rust_decimal::Decimal>,
    /// STRESS-TEST seam: pin the selected equity basket's annual real geometric
    /// drift before sampling, preserving monthly log-return volatility and
    /// crash ordering. V7/Synthetic absorb the shift into price appreciation;
    /// global decks apply the same gross-return multiplier to SYNTH_STOCKS and
    /// every country return, preserving their weighted-basket identity.
    /// Dividends/tax character, bonds, FX, housing and weights are unchanged.
    /// The target must exceed -1. None leaves the production deck byte-identical.
    pub equity_real_drift_pin: Option<rust_decimal::Decimal>,
    /// STUDY seam (ADR 0074 v4 inc4 Step F, the "appreciation pin"): pin the
    /// `SYNTH_HOUSE_CAPGAIN` leg's **real geometric drift** to this annual rate
    /// BEFORE the housing sampler is built, preserving the deck's monthly
    /// volatility. Only the `GlobalDevelopedWithHousing` deck carries that leg, so
    /// this is a no-op on every other deck. `Some(0.0)` ⇒ flat-real house prices
    /// (the headline rent-vs-buy arm: a buy wins on rent-dividend / tax / leverage
    /// mechanics, not on an extrapolated JST appreciation premium). `None`
    /// (production) leaves the deck byte-identical. See
    /// [`pin_house_capgain_real_drift`](crate::global_developed::pin_house_capgain_real_drift).
    pub house_real_drift_pin: Option<rust_decimal::Decimal>,
    /// Annual forced-move (housing rent-risk) hazard probability (ADR 0074
    /// inc2b, tk 6rjdxt). `0.0` (production / every current site) ⇒ no moves are
    /// pre-drawn, so the renter's `housing_*` rent streams are byte-identical to
    /// inc1 (no re-strike events) and goldens are unmoved. A positive value is
    /// **bracketed in studies, not tuned** (ADR 0074 Dec 7); it only bites a plan
    /// that actually carries `housing_*` streams (the `housing_needs` cutover is
    /// inc4) paired with a deck that emits `SYNTH_HOUSE_CAPGAIN` (inc2a's
    /// `GlobalDevelopedWithHousing`).
    pub forced_move_annual_prob: f64,
    /// STRESS-TEST seam (tk gh566z): override the V7 deck's block-bootstrap block
    /// length. Production is a fixed 60-month block (≈ a business cycle).
    /// `Some(n)` ⇒ the V7 deck draws `n`-month blocks instead, exercising
    /// ACO-style longer-run persistence (Anarkulova–Cederburg–O'Doherty, JFE
    /// 2022, use ~120-month average blocks to keep multi-decade malaise/recovery
    /// runs intact). Applies to the `V7Historical` arm ONLY: `GlobalDeveloped`
    /// carries its own `block_size` field and `Synthetic` is caller-supplied.
    /// `None` (production) leaves the deck byte-identical (60).
    pub block_size_override: Option<u32>,
}

impl<'a> CanonicalChainConfig<'a> {
    /// The EXACT production configuration the `finplan score` binary uses:
    /// V7-historical market at block 60, default-overlay mortality (optionally
    /// at a `--mortality-table` override path), vendored disability +
    /// unemployment data with no overrides, market-conditioned unemployment,
    /// and the `"finplan-score"` id prefix.
    pub fn production(
        anchor: Timestamp,
        mortality_table_path: Option<&'a Path>,
    ) -> CanonicalChainConfig<'a> {
        CanonicalChainConfig {
            market: MarketSpec::V7Historical,
            mortality: MortalitySpec::DefaultOverlays {
                path: mortality_table_path,
            },
            anchor,
            id_prefix: "finplan-score",
            disability_overrides: Vec::new(),
            unemployment_separation_pin: None,
            fx_level_pin: None,
            equity_real_drift_pin: None,
            house_real_drift_pin: None,
            forced_move_annual_prob: 0.0,
            block_size_override: None,
        }
    }
}

/// The single canonical constructor for the v3.0.0 four-sampler chain.
///
/// Field order in the returned [`JointMCSamplerChain`] fixes the fire order
/// `market -> disability -> unemployment -> mortality` (ADR 0052/0053); this
/// function only constructs the samplers, it does not re-specify order.
pub fn canonical_v3_chain(
    cfg: CanonicalChainConfig<'_>,
) -> Result<JointMCSamplerChain, CanonicalChainError> {
    let market = build_market(&cfg)?;
    let mortality = build_mortality(&cfg)?;
    let disability = build_disability(&cfg)?;
    let unemployment = build_unemployment(&cfg)?;
    let forced_move = ForcedMoveSampler::new(
        ForcedMoveParams {
            annual_move_prob: cfg.forced_move_annual_prob,
        },
        cfg.id_prefix,
    );
    Ok(JointMCSamplerChain {
        market,
        disability,
        unemployment,
        forced_move,
        mortality,
    })
}

fn sampler_id(prefix: &str, leg: &str) -> SamplerId {
    SamplerId(format!("{prefix}-{leg}").into())
}

fn build_market(
    cfg: &CanonicalChainConfig<'_>,
) -> Result<BlockBootstrapSampler, CanonicalChainError> {
    if cfg
        .equity_real_drift_pin
        .is_some_and(|r| r <= -rust_decimal::Decimal::ONE)
    {
        return Err(CanonicalChainError::Market(
            "equity drift must exceed -100%".into(),
        ));
    }
    // Production uses SYNTH_-prefixed macro symbols; the synthetic test series
    // carry their own returns and the FX leg, so we use the production symbol
    // names uniformly (the `joint_mc.rs` test site already used SYNTH_REAL_RATE
    // / SYNTH_INFLATION; `integration.rs` used bare names but its assertions do
    // not key on macro symbol identity). The equity + FX symbols
    // (SYNTH_STOCKS / SYNTH_CADUSD) are what downstream samplers + the tax seam
    // read, and those are identical across all sites.
    let (mut series, block_size) = match &cfg.market {
        MarketSpec::Dated { deck, block_size } => {
            if *block_size == 0 {
                return Err(CanonicalChainError::Market(
                    "block_size must be positive".into(),
                ));
            }
            // The receipt binds the actual columns. Do not silently transform
            // them using legacy deck pins after that identity was established.
            if cfg.equity_real_drift_pin.is_some()
                || cfg.house_real_drift_pin.is_some()
                || cfg.fx_level_pin.is_some()
                || cfg.block_size_override.is_some()
            {
                return Err(CanonicalChainError::Market(
                    "dated markets require transformations to be bound before sampling".into(),
                ));
            }
            return Ok(BlockBootstrapSampler::from_columns(
                deck.columns().to_vec(),
                *block_size,
                0,
                cfg.anchor,
                sampler_id(cfg.id_prefix, "market"),
            ));
        }
        MarketSpec::V7Historical => (
            market::V7_OBSERVATIONS.clone(),
            cfg.block_size_override.unwrap_or(60),
        ),
        MarketSpec::Synthetic { series, block_size } => (series.clone(), *block_size),
        // The GlobalDeveloped deck builds its columns straight from the GFD
        // panel (no `MarketObservation`), so its equity stress acts directly
        // on the return columns. This arm
        // returns early via the `from_columns` seam. Reusing the same
        // `block_bootstrap_indices` kernel: only the column list is wider.
        MarketSpec::GlobalDeveloped {
            block_size,
            equity,
            safe_asset,
        } => {
            if *block_size == 0 {
                return Err(CanonicalChainError::Market(
                    "block_size must be positive".into(),
                ));
            }
            let mut columns =
                crate::global_developed::global_developed_columns(*equity, *safe_asset);
            if let Some(target) = cfg.equity_real_drift_pin {
                use rust_decimal::prelude::ToPrimitive;
                crate::global_developed::pin_global_equity_real_drift(
                    &mut columns,
                    target.to_f64().unwrap(),
                );
            }
            return Ok(BlockBootstrapSampler::from_columns(
                columns,
                *block_size,
                0,
                cfg.anchor,
                sampler_id(cfg.id_prefix, "market"),
            ));
        }
        // Same as GlobalDeveloped, plus the two housing legs over the trimmed
        // overlap calendar (ADR 0074 inc2a). Also a column-list deck → returns
        // early via the `from_columns` seam (no `MarketObservation`).
        MarketSpec::GlobalDevelopedWithHousing {
            block_size,
            equity,
            safe_asset,
        } => {
            if *block_size == 0 {
                return Err(CanonicalChainError::Market(
                    "block_size must be positive".into(),
                ));
            }
            let mut columns = crate::global_developed::global_developed_columns_with_housing(
                *equity,
                *safe_asset,
            );
            if let Some(target) = cfg.equity_real_drift_pin {
                use rust_decimal::prelude::ToPrimitive;
                crate::global_developed::pin_global_equity_real_drift(
                    &mut columns,
                    target.to_f64().unwrap(),
                );
            }
            // STUDY pin (ADR 0074 inc4 Step F): shift the SYNTH_HOUSE_CAPGAIN
            // leg's real geometric drift to the target, leaving the rent-yield
            // leg + volatility intact. `None` ⇒ byte-identical raw JST deck.
            if let Some(target) = cfg.house_real_drift_pin {
                use rust_decimal::prelude::ToPrimitive;
                crate::global_developed::pin_house_capgain_real_drift(
                    &mut columns,
                    target.to_f64().unwrap_or(0.0),
                );
            }
            return Ok(BlockBootstrapSampler::from_columns(
                columns,
                *block_size,
                0,
                cfg.anchor,
                sampler_id(cfg.id_prefix, "market"),
            ));
        }
    };
    // `--fx_risk off`: flatten the CAD/USD leg to a constant level BEFORE the
    // sampler reduces the series, so the `SYNTH_CADUSD` column emits one fixed
    // rate every turn (no FX variance, no crash-time flight-to-USD co-movement).
    // The column stays present, so emission order / EventId sequence — and thus
    // every OTHER sampler's draws — are byte-identical to the live path; only the
    // FX level differs. `None` (production) leaves the realized levels untouched.
    if let Some(level) = cfg.fx_level_pin {
        for obs in &mut series {
            obs.macros.cad_usd = domain::rate::InterestRate::new(level);
        }
    }
    // STRESS TEST (tk 6w81nr): pin the equity leg's real geometric drift to the
    // requested annual rate, preserving the deck's monthly volatility. Applied
    // here (before the sampler reduces the series) for the same reason as the FX
    // pin — the column stays present and every other sampler's draws are
    // untouched; only the equity returns shift. `None` leaves the deck as-is.
    if let Some(target_real_annual) = cfg.equity_real_drift_pin {
        pin_equity_real_drift(&mut series, target_real_annual);
    }
    // Translate `BlockBootstrapSampler::new`'s two preconditions (non-empty
    // series, positive block) into `CanonicalChainError::Market` so the canonical
    // constructor's failure mode is UNIFORM for test callers — a degenerate
    // `MarketSpec::Synthetic { series: [], block_size: 0 }` returns an `Err` here
    // instead of panicking inside the sampler. The sampler keeps its own
    // `assert!` + `#[should_panic]` contract (it is reachable directly elsewhere);
    // this only guards the canonical-chain path.
    if series.is_empty() {
        return Err(CanonicalChainError::Market(
            "historical observations must be non-empty".into(),
        ));
    }
    if block_size == 0 {
        return Err(CanonicalChainError::Market(
            "block_size must be positive".into(),
        ));
    }
    Ok(BlockBootstrapSampler::new(
        series,
        block_size,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("SYNTH_REAL_RATE"),
        Symbol::new("SYNTH_INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        cfg.anchor,
        sampler_id(cfg.id_prefix, "market"),
    ))
}

/// Pin the equity (`Sp500Us`) leg's **real geometric drift** to
/// `target_real_annual` (annual rate) across the whole deck, preserving the
/// empirical monthly log-return volatility (a constant shift in log space). The
/// stress seam for tk 6w81nr (Japanification): block-bootstrapping the US deck
/// cannot draw a permanent multi-decade real drawdown, so we instead remove the
/// equity drift and let EVERY bootstrapped path inhabit a flat-real-equity world
/// with US-style swings.
///
/// Mechanics: for each month compute the total equity return
/// `r = div + int + price_appreciation`. The V7 equity leg is **already real**
/// (upstream TPAW's `v7_raw_data.csv` columns are literally "stock real
/// return"; the global deck's `SYNTH_STOCKS` is likewise local-real), so the
/// monthly log-real return is `ln(1+r)` directly — the sampled inflation leg
/// must NOT be subtracted (tk 0atf43: the pre-fix version subtracted it,
/// double-deflating and under-shifting the pin by the deck's mean inflation,
/// ≈2.1%/yr on V7 — "flat-real" actually left ≈+2.1%/yr of real drift). The
/// current mean monthly log-real return `μ` is shifted to the target
/// `ln(1+target_real_annual)/12` by subtracting the constant
/// `shift = μ − target` from each month's log-return; the resulting return
/// delta is absorbed into `price_appreciation` so dividends (and their
/// qualified-dividend tax character) are left intact. Inflation, bonds,
/// real_rate, and FX are untouched, so the new equity real geometric drift is
/// exactly the target and the log-return variance is preserved.
fn pin_equity_real_drift(
    series: &mut [MarketObservation],
    target_real_annual: rust_decimal::Decimal,
) {
    use market::observation::AssetId;
    use rust_decimal::prelude::ToPrimitive;

    let target_real_annual = target_real_annual.to_f64().unwrap_or(0.0);

    // Pass 1: current mean monthly log-real equity return (the equity leg is
    // already real — see the doc comment; do NOT subtract the inflation leg).
    let mut sum_log_real = 0.0_f64;
    let mut n = 0usize;
    for obs in series.iter() {
        if let Some(a) = obs.assets.get(&AssetId::Sp500Us) {
            let r = a.dividend_yield + a.interest_yield + a.price_appreciation;
            sum_log_real += (1.0 + r).ln();
            n += 1;
        }
    }
    if n == 0 {
        return;
    }
    let mu_real = sum_log_real / n as f64;
    let target_monthly = (1.0 + target_real_annual).ln() / 12.0;
    let shift = mu_real - target_monthly;

    // Pass 2: subtract `shift` from each month's log-nominal equity return,
    // absorbing the delta into price_appreciation.
    for obs in series.iter_mut() {
        if let Some(a) = obs.assets.get_mut(&AssetId::Sp500Us) {
            let r = a.dividend_yield + a.interest_yield + a.price_appreciation;
            let new_r = ((1.0 + r).ln() - shift).exp() - 1.0;
            a.price_appreciation += new_r - r;
        }
    }
}

fn build_mortality(
    cfg: &CanonicalChainConfig<'_>,
) -> Result<MortalitySampler, CanonicalChainError> {
    let id = sampler_id(cfg.id_prefix, "mortality");
    let table = match &cfg.mortality {
        MortalitySpec::DefaultOverlays { path } => {
            let table_path = match path {
                Some(p) => p.to_path_buf(),
                None => MortalitySampler::default_table_path()?,
            };
            MortalityTable::load_default_overlays(&table_path)?
        }
        MortalitySpec::BareTableFile(p) => MortalityTable::load_from_file(p)?,
        MortalitySpec::InMemory(t) => (**t).clone(),
    };
    Ok(MortalitySampler::new(table, id))
}

fn build_disability(
    cfg: &CanonicalChainConfig<'_>,
) -> Result<DisabilitySampler, CanonicalChainError> {
    let id = sampler_id(cfg.id_prefix, "disability");
    let mut sampler = DisabilitySampler::new(DisabilityData::load_default()?, id);
    for (member, occ) in &cfg.disability_overrides {
        sampler = sampler.with_member_occupation(*member, occ.clone());
    }
    Ok(sampler)
}

fn build_unemployment(
    cfg: &CanonicalChainConfig<'_>,
) -> Result<UnemploymentSampler, CanonicalChainError> {
    let id = sampler_id(cfg.id_prefix, "unemployment");
    let mut sampler = UnemploymentSampler::new(UnemploymentData::load_default()?, id);
    if let Some(p) = cfg.unemployment_separation_pin {
        sampler = sampler.with_separation_probability_pin(p);
    }
    Ok(sampler)
}

#[cfg(test)]
mod equity_drift_tests {
    //! Math tests for the Japanification stress seam `pin_equity_real_drift`
    //! (tk 6w81nr) on synthetic decks — NOT the canonical household.

    use super::pin_equity_real_drift;
    use domain::YearMonth;
    use market::MarketObservation;
    use market::observation::AssetId;

    /// Build a synthetic deck whose equity (price-appreciation) leg follows a
    /// known monthly sequence with a real upward drift, against a flat inflation.
    fn deck(stock_months: &[f64], inflation: f64) -> Vec<MarketObservation> {
        stock_months
            .iter()
            .enumerate()
            .map(|(i, &s)| {
                MarketObservation::test_fixture(
                    YearMonth::new(2026, 1 + i as u32).unwrap(),
                    s,
                    0.0,
                    0.0,
                    inflation,
                )
            })
            .collect()
    }

    fn equity_total(obs: &MarketObservation) -> f64 {
        let a = obs.assets.get(&AssetId::Sp500Us).unwrap();
        a.dividend_yield + a.interest_yield + a.price_appreciation
    }

    /// Mean monthly log-real equity return across a deck. The equity leg is
    /// already real (see `pin_equity_real_drift`'s doc comment), so this is
    /// `mean ln(1+r)` with no inflation subtraction.
    fn mean_log_real(series: &[MarketObservation]) -> f64 {
        let n = series.len() as f64;
        series
            .iter()
            .map(|o| (1.0 + equity_total(o)).ln())
            .sum::<f64>()
            / n
    }

    /// Sample variance of monthly log-nominal equity returns (the volatility we
    /// must preserve under a constant log-space shift).
    fn var_log_nominal(series: &[MarketObservation]) -> f64 {
        let logs: Vec<f64> = series
            .iter()
            .map(|o| (1.0 + equity_total(o)).ln())
            .collect();
        let n = logs.len() as f64;
        let mean = logs.iter().sum::<f64>() / n;
        logs.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / (n - 1.0)
    }

    #[test]
    fn pins_real_geometric_drift_to_zero() {
        let inflation = 0.002; // ~2.4%/yr — present on the deck, ignored by the pin
        let mut series = deck(&[0.03, -0.05, 0.07, 0.01, -0.02, 0.04], inflation);
        pin_equity_real_drift(&mut series, rust_decimal::Decimal::ZERO);
        // Target monthly log-real = ln(1+0)/12 = 0.
        let achieved = mean_log_real(&series);
        assert!(
            achieved.abs() < 1e-12,
            "real geometric drift not pinned to 0: mean monthly log-real = {achieved}"
        );
    }

    #[test]
    fn pins_real_geometric_drift_to_target() {
        let inflation = 0.001;
        let target_annual = 0.02_f64;
        let mut series = deck(&[0.03, -0.05, 0.07, 0.01, -0.02, 0.04], inflation);
        pin_equity_real_drift(
            &mut series,
            rust_decimal::Decimal::from_f64_retain(target_annual).unwrap(),
        );
        let achieved_monthly = mean_log_real(&series);
        let achieved_annual = (achieved_monthly * 12.0).exp() - 1.0;
        assert!(
            (achieved_annual - target_annual).abs() < 1e-9,
            "real geometric drift not pinned: got {achieved_annual}, want {target_annual}"
        );
    }

    #[test]
    fn pin_is_independent_of_the_inflation_leg() {
        // Regression for tk 0atf43: the equity leg is already real, so the
        // sampled inflation column must not enter the pin. Two decks identical
        // except for their inflation legs must pin to bit-identical equity.
        let months = [0.03, -0.05, 0.07, 0.01, -0.02, 0.04];
        let mut low_infl = deck(&months, 0.0);
        let mut high_infl = deck(&months, 0.005); // ~6.2%/yr
        pin_equity_real_drift(&mut low_infl, rust_decimal::Decimal::ZERO);
        pin_equity_real_drift(&mut high_infl, rust_decimal::Decimal::ZERO);
        for (a, b) in low_infl.iter().zip(&high_infl) {
            assert_eq!(
                equity_total(a).to_bits(),
                equity_total(b).to_bits(),
                "pinned equity must not depend on the inflation leg"
            );
        }
    }

    #[test]
    fn preserves_log_return_variance() {
        let inflation = 0.002;
        let raw = deck(&[0.03, -0.05, 0.07, 0.01, -0.02, 0.04], inflation);
        let mut shifted = raw.clone();
        pin_equity_real_drift(&mut shifted, rust_decimal::Decimal::ZERO);
        let v0 = var_log_nominal(&raw);
        let v1 = var_log_nominal(&shifted);
        assert!(
            (v0 - v1).abs() < 1e-12,
            "constant log-space shift must preserve variance: {v0} vs {v1}"
        );
    }

    #[test]
    fn dividends_untouched_delta_absorbed_into_price_appreciation() {
        // Give the equity leg a dividend component; the shift must land entirely
        // in price_appreciation, leaving dividend_yield (and its tax character)
        // intact.
        let inflation = 0.002;
        let mut series = deck(&[0.03, -0.05, 0.07], inflation);
        for o in &mut series {
            let a = o.assets.get_mut(&AssetId::Sp500Us).unwrap();
            a.dividend_yield = 0.001;
            a.price_appreciation -= 0.001; // keep the total identical to the deck
        }
        let before_div: Vec<f64> = series
            .iter()
            .map(|o| o.assets.get(&AssetId::Sp500Us).unwrap().dividend_yield)
            .collect();
        pin_equity_real_drift(&mut series, rust_decimal::Decimal::ZERO);
        for (o, d0) in series.iter().zip(before_div) {
            let a = o.assets.get(&AssetId::Sp500Us).unwrap();
            assert_eq!(a.dividend_yield, d0, "dividend_yield must be untouched");
        }
    }

    #[test]
    fn empty_equity_leg_is_a_noop() {
        // A deck with no Sp500Us leg must not panic or divide by zero.
        let mut series: Vec<MarketObservation> = vec![];
        pin_equity_real_drift(&mut series, rust_decimal::Decimal::ZERO);
        assert!(series.is_empty());
    }
}

#[cfg(test)]
mod global_developed_wiring_tests {
    //! `build_market` routes `MarketSpec::GlobalDeveloped` through the
    //! `from_columns` seam (ADR 0090 inc2). Emission/coherence is covered by
    //! `crates/sim/tests/global_developed_emission.rs`; this only guards the
    //! canonical-chain wiring + the `block_size` precondition.
    use super::*;
    use crate::global_developed::{GlobalEquity, GlobalSafeAsset};
    use domain::time::{Date, Timestamp};

    fn cfg(market: MarketSpec) -> CanonicalChainConfig<'static> {
        CanonicalChainConfig {
            market,
            // No-I/O variant — `build_market` never touches mortality.
            mortality: MortalitySpec::DefaultOverlays { path: None },
            anchor: Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            id_prefix: "test-gd",
            disability_overrides: vec![],
            unemployment_separation_pin: None,
            fx_level_pin: None,
            equity_real_drift_pin: None,
            house_real_drift_pin: None,
            forced_move_annual_prob: 0.0,
            block_size_override: None,
        }
    }

    #[test]
    fn global_developed_builds_market_sampler() {
        // The GFD panel deck builds without touching MarketObservation or the
        // V7/Synthetic pin path — for BOTH equity compositions × BOTH safe assets.
        for equity in [GlobalEquity::CapWeight, GlobalEquity::UsTilt] {
            for safe_asset in [GlobalSafeAsset::NominalBill, GlobalSafeAsset::RealTips] {
                assert!(
                    build_market(&cfg(MarketSpec::GlobalDeveloped {
                        block_size: 120,
                        equity,
                        safe_asset
                    }))
                    .is_ok()
                );
                // Sensitivity block sizes (ADR §2) also build.
                for bs in [60, 240] {
                    assert!(
                        build_market(&cfg(MarketSpec::GlobalDeveloped {
                            block_size: bs,
                            equity,
                            safe_asset
                        }))
                        .is_ok()
                    );
                }
            }
        }
    }

    #[test]
    fn global_developed_zero_block_errors() {
        assert!(matches!(
            build_market(&cfg(MarketSpec::GlobalDeveloped {
                block_size: 0,
                equity: GlobalEquity::CapWeight,
                safe_asset: GlobalSafeAsset::NominalBill
            })),
            Err(CanonicalChainError::Market(_))
        ));
    }

    #[test]
    fn dated_deck_cannot_silently_change_its_bound_returns_or_block_specification() {
        let forecast = crate::market_forecast::GlobalForecast::household();
        let deck = std::sync::Arc::new(crate::dated_market::DatedMarket::global(forecast).unwrap());
        let before = serde_json::to_value(deck.receipt()).unwrap();
        let configuration = || {
            cfg(MarketSpec::Dated {
                deck: deck.clone(),
                block_size: 120,
            })
        };
        assert!(build_market(&configuration()).is_ok());
        // A dated deck needs its own forecast admission; a declaration naming
        // only the old global panel must not certify an arbitrary clipped deck.
        assert!(!forecast.matches_market(&configuration().market));
        for kind in 0..4 {
            let mut c = configuration();
            match kind {
                0 => c.equity_real_drift_pin = Some(rust_decimal::Decimal::ZERO),
                1 => c.house_real_drift_pin = Some(rust_decimal::Decimal::ZERO),
                2 => c.fx_level_pin = Some(rust_decimal::Decimal::ONE),
                _ => c.block_size_override = Some(60),
            }
            assert!(matches!(
                build_market(&c),
                Err(CanonicalChainError::Market(_))
            ));
        }
        assert!(
            build_market(&cfg(MarketSpec::Dated {
                deck: deck.clone(),
                block_size: 0
            }))
            .is_err()
        );
        assert_eq!(before, serde_json::to_value(deck.receipt()).unwrap());
    }

    #[test]
    fn global_developed_with_housing_builds_market_sampler() {
        // ADR 0074 inc2a: the housing-inclusive deck builds through the same
        // `from_columns` seam, for both equity compositions × both safe assets.
        for equity in [GlobalEquity::CapWeight, GlobalEquity::UsTilt] {
            for safe_asset in [GlobalSafeAsset::NominalBill, GlobalSafeAsset::RealTips] {
                assert!(
                    build_market(&cfg(MarketSpec::GlobalDevelopedWithHousing {
                        block_size: 120,
                        equity,
                        safe_asset
                    }))
                    .is_ok()
                );
            }
        }
    }

    #[test]
    fn global_developed_with_housing_zero_block_errors() {
        assert!(matches!(
            build_market(&cfg(MarketSpec::GlobalDevelopedWithHousing {
                block_size: 0,
                equity: GlobalEquity::CapWeight,
                safe_asset: GlobalSafeAsset::NominalBill
            })),
            Err(CanonicalChainError::Market(_))
        ));
    }
}
