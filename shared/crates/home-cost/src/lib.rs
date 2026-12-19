//! `home-cost` — translate a home *spec* into a current market `(price, rent)`
//! pair, so housing dollars in the plan config are *derived* and auditable
//! instead of hand-estimated.
//!
//! Since [ADR 0116] the source is an **empirical vendor stratum snapshot**
//! (`data/snapshot.toml`, captured from Houski `/aggregate` server-side stats): per-(neighbourhood × type × bedrooms)
//! quantile curves of the *real stock's* sale-price and rent estimates. A spec's
//! niceness [`Percentile`] reads both curves directly — p70 literally means
//! "worth more than 70% of the actual matching stock" — so there are **no fitted
//! parameters** here: no benchmark multipliers, no secondary-market lift, no
//! cross-type yield gradient (all retired by ADR 0116).
//!
//! ## Two things this is NOT
//!
//! 1. **Not a forecast.** It emits *today's* cross-sectional price/rent for a
//!    spec. Pricing-today and return-over-time are separate objects — the
//!    housing *return* process is a global-deck leg (`SYNTH_HOUSE_CAPGAIN`),
//!    firewalled from this crate (ADR 0116 § 6).
//! 2. **Not a free "niceness" dial.** Quality enters as a [`Percentile`] within
//!    the real `(neighbourhood × type × bedrooms)` distribution — *where* in the
//!    actual market a home sits — anchored to data, not a taste-as-number knob.
//!
//! ## Rent semantics (ADR 0116 § 5 + the 2026-07-07 adjudication note)
//!
//! - [`AnchorTable::rent`] prices a **rental spec** from its typed stratum.
//!   Detached-type rent strata are absent **by design** (the vendor's House rent
//!   is a per-unit figure, not a whole-house lease), so a detached *rental* spec
//!   surfaces the **World-B** signal ([`HomeCostError::NoRentAnchor`]): there is
//!   no honest whole-house lease comp.
//! - [`AnchorTable::spec_rent`] prices the **rental counterfactual of an owned
//!   home**: the (neighbourhood × bedrooms) stratum pooled across residential
//!   dwelling types — per the household ruling, the alternative to buying is
//!   renting *whatever delivers the bedroom spec*, not leasing a whole detached
//!   structure.
//! - [`AnchorTable::whole_house_rent`] (ADR 0117) prices the one object the
//!   vendor cannot: an **entire-house lease**. Source is a separate committed,
//!   listings-derived band (`data/whole_house_rent.toml`) — purely empirical
//!   but thin, so it returns a wide `{low, mid, high}` band with **no niceness
//!   resolution**; consumers must bracket verdicts across it (ADR 0117 § 4).
//!   It feeds exactly two things, symmetrically: a `whole_house: true` rent
//!   rung and the imputed-rent dividend of an owned house-form home.

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;
use serde::Deserialize;
use smol_str::SmolStr;

/// Money in Canadian dollars — every dollar this crate emits is type-tagged
/// CAD (the source data is CAD); no naked floats escape the API.
pub type Cad = Currency<CAD>;

/// Errors from loading the snapshot or estimating costs.
#[derive(Debug, thiserror::Error)]
pub enum HomeCostError {
    /// No price stratum for this `(neighbourhood, type, bedrooms)`.
    #[error("no price stratum for `{0}` + `{1}` + {2}-bedroom")]
    NoPriceAnchor(String, String, u8),
    /// No rent stratum for this `(neighbourhood, scope, bedrooms)` — the
    /// **World-B** signal: no honest rent comp exists (thin market, or a
    /// detached rental spec, whose whole-house lease market has no clean data).
    #[error(
        "no rent stratum for `{0}` + `{1}` + {2}-bedroom \
         (thin/absent rental comp — 'World B' signal: this spec may not be rentable)"
    )]
    NoRentAnchor(String, String, u8),
    /// The neighbourhood key appears in NO stratum — a config typo, not a thin
    /// market. Distinct from the World-B signal (callers fail loud on this).
    #[error("unknown neighbourhood `{0}` (not in the snapshot's closed set)")]
    UnknownNeighbourhood(String),
    /// Percentile outside the valid `1..=99` range.
    #[error("percentile must be 1..=99, got {0}")]
    BadPercentile(u16),
    /// The matched stratum has an empty quantile curve.
    #[error("stratum for `{0}` + `{1}` has an empty quantile curve")]
    EmptyCurve(String, String),
    /// The whole-house listings file declares no `[anchor]` — yield-imputed
    /// house rent (ADR 0121) has no calibration spec.
    #[error(
        "whole-house listings file declares no [anchor] — cannot derive the \
         house rent yield (ADR 0121)"
    )]
    NoYieldAnchor,
    /// TOML parse failure.
    #[error(transparent)]
    Toml(#[from] toml::de::Error),
    /// I/O failure reading the snapshot file.
    #[error(transparent)]
    Io(#[from] std::io::Error),
}

/// Property type — collapsed to the three classes a household cares about.
/// (The vendor taxonomy maps House→`Detached`, Apartment→`Condo` at capture.)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PropertyType {
    /// Detached single-family house.
    Detached,
    /// Townhouse / row / attached.
    Townhouse,
    /// Apartment / condominium.
    Condo,
}

impl std::fmt::Display for PropertyType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let s = match self {
            PropertyType::Detached => "detached",
            PropertyType::Townhouse => "townhouse",
            PropertyType::Condo => "condo",
        };
        f.write_str(s)
    }
}

/// A quality percentile within a `(neighbourhood × type × bedrooms)`
/// distribution. This is the data-anchored stand-in for "niceness": p50 is the
/// stratum's median home, higher is nicer/bigger, lower is more modest.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Percentile(u8);

impl Percentile {
    /// Construct a percentile, validating the `1..=99` range.
    pub fn new(p: u16) -> Result<Self, HomeCostError> {
        if (1..=99).contains(&p) {
            Ok(Self(p as u8))
        } else {
            Err(HomeCostError::BadPercentile(p))
        }
    }

    /// The percentile as an integer `1..=99`.
    pub fn get(self) -> u8 {
        self.0
    }
}

/// A `low / mid / high` money estimate. `mid` is the point estimate; `low` and
/// `high` bound it by the snapshot's stated vendor-model uncertainty (commit
/// `mid`, keep the band for sensitivity).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Estimate {
    /// Low bound (`mid * (1 - uncertainty)`).
    pub low: Cad,
    /// Point estimate.
    pub mid: Cad,
    /// High bound (`mid * (1 + uncertainty)`).
    pub high: Cad,
}

impl Estimate {
    /// Read one edge of the estimate (the whole-house bracket selector,
    /// ADR 0117 § 4).
    pub fn at(&self, edge: BandEdge) -> Cad {
        match edge {
            BandEdge::Low => self.low,
            BandEdge::Mid => self.mid,
            BandEdge::High => self.high,
        }
    }
}

/// A single point on a per-stratum percentile→CAD quantile curve.
#[derive(Debug, Clone, Copy, Deserialize)]
pub struct QuantilePoint {
    /// Percentile (`1..=99`).
    pub p: u8,
    /// The stratum's empirical value at this percentile, in CAD.
    pub cad: f64,
}

/// Provenance + uncertainty metadata for a snapshot. Full query recipe and
/// sanity bands live in the sibling `PROVENANCE.toml`.
#[derive(Debug, Deserialize)]
pub struct Meta {
    /// Human label for the data source (vendor + endpoint).
    pub source: String,
    /// URL for the data source.
    pub source_url: String,
    /// Human-readable price vintage.
    pub price_vintage: String,
    /// Human-readable rent vintage.
    pub rent_vintage: String,
    /// Machine-readable price vintage as `"YYYY-MM"`, for staleness checks.
    /// Absent ⇒ unknown vintage (treated as "do not trust").
    #[serde(default)]
    pub price_vintage_ym: Option<String>,
    /// Machine-readable rent vintage as `"YYYY-MM"`, for staleness checks.
    #[serde(default)]
    pub rent_vintage_ym: Option<String>,
    /// StatCan WDS vector for the Vancouver "rented accommodation" CPI — the
    /// data-based rent drift signal (`scripts/rent_drift.sh`).
    #[serde(default)]
    pub rent_cpi_vector: Option<u64>,
    /// The CPI index value at the rent vintage (drift baseline).
    #[serde(default)]
    pub rent_cpi_baseline_value: Option<f64>,
    /// The period (`"YYYY-MM"`) of [`Self::rent_cpi_baseline_value`].
    #[serde(default)]
    pub rent_cpi_baseline_ym: Option<String>,
    /// A vintage older than this many months is reported STALE (default 6 —
    /// a capture run costs a few dollars; refresh at least semi-annually).
    #[serde(default = "default_max_age_months")]
    pub max_age_months: i64,
    /// Fractional uncertainty band on price (vendor sale-model error).
    #[serde(default = "default_uncertainty")]
    pub price_uncertainty_pct: f64,
    /// Fractional uncertainty band on rent (vendor rent-model error).
    #[serde(default = "default_uncertainty")]
    pub rent_uncertainty_pct: f64,
}

fn default_uncertainty() -> f64 {
    0.10
}

fn default_max_age_months() -> i64 {
    6
}

/// A price stratum: the empirical sale-price quantile curve of the real
/// `(neighbourhood × type × bedrooms)` stock.
#[derive(Debug, Deserialize)]
pub struct PriceStratum {
    /// Neighbourhood key (closed set; validated at plan compile).
    pub neighbourhood: SmolStr,
    /// Property type.
    pub property_type: PropertyType,
    /// Exact bedroom count of the stratum (`bedroom_eq` at capture).
    pub bedrooms: u8,
    /// Number of properties in the stratum (thin strata are omitted at capture).
    pub n: u32,
    /// Empirical percentile→CAD curve (q10/25/50/75/90 at capture).
    pub quantiles: Vec<QuantilePoint>,
}

/// A typed rent stratum: the empirical rent quantile curve of the real
/// `(neighbourhood × type × bedrooms)` stock. Detached-type rows are absent by
/// design (per-unit artifact — see the module docs).
#[derive(Debug, Deserialize)]
pub struct RentStratum {
    /// Neighbourhood key.
    pub neighbourhood: SmolStr,
    /// Property type.
    pub property_type: PropertyType,
    /// Exact bedroom count of the stratum (0 = studio).
    pub bedrooms: u8,
    /// Number of properties in the stratum.
    pub n: u32,
    /// Empirical percentile→CAD/month curve.
    pub quantiles: Vec<QuantilePoint>,
    /// Marks a thin/absent rental market — treated as no comp (World-B signal).
    #[serde(default)]
    pub thin_market: bool,
}

/// A spec-rent stratum: the rental counterfactual of an owned home — the
/// `(neighbourhood × bedrooms)` rent curve pooled across residential dwelling
/// types (House units included: renting the main floor of a house delivers the
/// spec — household framing ruling, ADR 0116 § 5).
#[derive(Debug, Deserialize)]
pub struct SpecRentStratum {
    /// Neighbourhood key.
    pub neighbourhood: SmolStr,
    /// Exact bedroom count of the stratum.
    pub bedrooms: u8,
    /// Number of properties in the pooled stratum.
    pub n: u32,
    /// Empirical percentile→CAD/month curve.
    pub quantiles: Vec<QuantilePoint>,
    /// Marks a thin/absent pooled market — treated as no comp (World-B signal).
    #[serde(default)]
    pub thin_market: bool,
}

/// Which edge of the whole-house band a consumer reads (ADR 0117 § 4). The
/// stratum is too thin to trust a point, so every whole-house-priced object
/// slides to the same edge and verdicts must be invariant `Low..High`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BandEdge {
    /// The lowest included ask.
    Low,
    /// The median included ask (the default point).
    #[default]
    Mid,
    /// The highest included ask.
    High,
}

/// A whole-house asking-rent band for `(neighbourhood, beds_min)` — a lookup
/// for `beds` resolves to the row with the largest `beds_min <= beds`
/// (listings are too thin for exact-bed strata; 4BR and 5BR pool).
#[derive(Debug, Deserialize)]
pub struct WholeHouseStratum {
    /// Neighbourhood key.
    pub neighbourhood: SmolStr,
    /// Minimum bedroom count this band covers.
    pub beds_min: u8,
    /// Number of included listings behind the band.
    pub n: u32,
    /// Lowest included ask, CAD/month.
    pub low: f64,
    /// Median included ask, CAD/month.
    pub mid: f64,
    /// Highest included ask, CAD/month.
    pub high: f64,
}

/// The calibration anchor for yield-imputed house-form rent (ADR 0121): the
/// ONE spec whose whole-house band ask fixes the gross rent yield — every
/// house-form rent then derives as `price(spec) × yield / 12`, so the PRICE
/// distribution (which the vendor resolves by beds × type × percentile)
/// carries the structure the listings band (n≈6, no niceness resolution)
/// cannot. Declared in the listings file beside the band it calibrates
/// against — the anchor choice is DATA, recorded with its recipe, never a
/// code-side tunable.
#[derive(Debug, Clone, Deserialize)]
pub struct HouseYieldAnchor {
    /// Neighbourhood key of the anchor spec.
    pub neighbourhood: SmolStr,
    /// Property type of the anchor spec.
    pub property_type: PropertyType,
    /// Bedrooms of the anchor spec.
    pub bedrooms: u8,
    /// Niceness percentile of the anchor spec.
    pub niceness_percentile: u16,
}

/// Provenance metadata for the whole-house listings file.
#[derive(Debug, Deserialize)]
pub struct WholeHouseMeta {
    /// Human label for the listings sweep.
    pub source: String,
    /// Human-readable vintage.
    pub vintage: String,
    /// Machine-readable vintage as `"YYYY-MM"`.
    #[serde(default)]
    pub vintage_ym: Option<String>,
    /// Staleness horizon in months.
    #[serde(default = "default_max_age_months")]
    pub max_age_months: i64,
}

/// The committed whole-house listings file: meta + bands + yield anchor.
/// (`[[listings]]` observation rows are provenance-only — the loader ignores
/// them.)
#[derive(Debug, Deserialize)]
struct WholeHouseFile {
    meta: WholeHouseMeta,
    #[serde(default)]
    anchor: Option<HouseYieldAnchor>,
    #[serde(default)]
    whole_house: Vec<WholeHouseStratum>,
}

/// A loaded valuation snapshot: provenance + per-stratum quantile curves.
#[derive(Debug, Deserialize)]
pub struct AnchorTable {
    /// Provenance + uncertainty metadata.
    pub meta: Meta,
    /// Price strata.
    #[serde(default)]
    pub price: Vec<PriceStratum>,
    /// Typed rent strata (rental specs).
    #[serde(default)]
    pub rent: Vec<RentStratum>,
    /// Pooled spec-rent strata (owned-home rental counterfactual).
    #[serde(default)]
    pub spec_rent: Vec<SpecRentStratum>,
    /// Whole-house asking-rent bands (ADR 0117; separate committed file).
    #[serde(default)]
    pub whole_house: Vec<WholeHouseStratum>,
    /// Whole-house listings provenance (absent when no whole-house file was
    /// merged — e.g. a bare test snapshot).
    #[serde(default)]
    pub whole_house_meta: Option<WholeHouseMeta>,
    /// The yield-calibration anchor spec (ADR 0121; rides the whole-house
    /// listings file).
    #[serde(default)]
    pub whole_house_anchor: Option<HouseYieldAnchor>,
}

/// Whether embedded housing inputs are invented development observations.
pub const SYNTHETIC_DATA: bool = cfg!(feature = "synthetic-data");

impl AnchorTable {
    /// Parse a snapshot from a TOML string.
    pub fn from_toml_str(s: &str) -> Result<Self, HomeCostError> {
        Ok(toml::from_str(s)?)
    }

    /// The snapshot bundled with this crate, embedded at build time. This is
    /// the canonical t=0 source the plan-loader derives housing dollars from
    /// (ADR 0074 Decision 1, data source per ADR 0116) — no filesystem path
    /// needed, so it resolves from any working directory. Includes the
    /// whole-house listings bands (ADR 0117).
    pub fn embedded() -> Result<Self, HomeCostError> {
        let mut t = Self::from_toml_str(include_str!(concat!(env!("OUT_DIR"), "/snapshot.toml")))?;
        t.merge_whole_house_str(include_str!(concat!(
            env!("OUT_DIR"),
            "/whole_house_rent.toml"
        )))?;
        Ok(t)
    }

    /// Merge a whole-house listings file (ADR 0117) into this table, replacing
    /// any prior whole-house bands.
    pub fn merge_whole_house_str(&mut self, s: &str) -> Result<(), HomeCostError> {
        let f: WholeHouseFile = toml::from_str(s)?;
        self.whole_house = f.whole_house;
        self.whole_house_meta = Some(f.meta);
        self.whole_house_anchor = f.anchor;
        Ok(())
    }

    /// Estimate the market price of `(neighbourhood, type, bedrooms)` at
    /// `percentile` — the empirical percentile of the real stratum.
    pub fn price(
        &self,
        neighbourhood: &str,
        property_type: PropertyType,
        bedrooms: u8,
        percentile: Percentile,
    ) -> Result<Estimate, HomeCostError> {
        let stratum = self
            .price
            .iter()
            .find(|s| {
                s.neighbourhood == neighbourhood
                    && s.property_type == property_type
                    && s.bedrooms == bedrooms
            })
            .ok_or_else(|| {
                HomeCostError::NoPriceAnchor(
                    neighbourhood.to_owned(),
                    property_type.to_string(),
                    bedrooms,
                )
            })?;
        let mid = interp(&stratum.quantiles, percentile.get()).ok_or_else(|| {
            HomeCostError::EmptyCurve(neighbourhood.to_owned(), property_type.to_string())
        })?;
        Ok(band(
            Decimal::from_f64(mid).unwrap_or_default(),
            self.meta.price_uncertainty_pct,
        ))
    }

    /// Estimate the market rent of a **rental spec** `(neighbourhood, type,
    /// bedrooms)` at `percentile`. A missing or `thin_market` stratum yields
    /// [`HomeCostError::NoRentAnchor`] — the World-B signal. Detached rental
    /// specs are World-B by design (no honest whole-house lease comp).
    pub fn rent(
        &self,
        neighbourhood: &str,
        property_type: PropertyType,
        bedrooms: u8,
        percentile: Percentile,
    ) -> Result<Estimate, HomeCostError> {
        let stratum = self
            .rent
            .iter()
            .find(|s| {
                s.neighbourhood == neighbourhood
                    && s.property_type == property_type
                    && s.bedrooms == bedrooms
                    && !s.thin_market
            })
            .ok_or_else(|| {
                HomeCostError::NoRentAnchor(
                    neighbourhood.to_owned(),
                    property_type.to_string(),
                    bedrooms,
                )
            })?;
        let mid = interp(&stratum.quantiles, percentile.get()).ok_or_else(|| {
            HomeCostError::EmptyCurve(neighbourhood.to_owned(), property_type.to_string())
        })?;
        Ok(band(
            Decimal::from_f64(mid).unwrap_or_default(),
            self.meta.rent_uncertainty_pct,
        ))
    }

    /// Estimate the **rental counterfactual of an owned home**: the rent of the
    /// `(neighbourhood × bedrooms)` stratum pooled across residential dwelling
    /// types, at `percentile`. This is the imputed-rent object for owned specs
    /// (household framing ruling, ADR 0116 § 5); a missing/thin pooled stratum
    /// is the World-B signal.
    pub fn spec_rent(
        &self,
        neighbourhood: &str,
        bedrooms: u8,
        percentile: Percentile,
    ) -> Result<Estimate, HomeCostError> {
        let stratum = self
            .spec_rent
            .iter()
            .find(|s| s.neighbourhood == neighbourhood && s.bedrooms == bedrooms && !s.thin_market)
            .ok_or_else(|| {
                HomeCostError::NoRentAnchor(neighbourhood.to_owned(), "any".to_owned(), bedrooms)
            })?;
        let mid = interp(&stratum.quantiles, percentile.get())
            .ok_or_else(|| HomeCostError::EmptyCurve(neighbourhood.to_owned(), "any".to_owned()))?;
        Ok(band(
            Decimal::from_f64(mid).unwrap_or_default(),
            self.meta.rent_uncertainty_pct,
        ))
    }

    /// The **whole-house lease** band for `(neighbourhood, beds)` — the row
    /// with the largest `beds_min <= beds` (ADR 0117: listings are too thin
    /// for exact-bed strata). The returned [`Estimate`] IS the committed band
    /// (not an uncertainty spread around a model point); read one edge with
    /// [`Estimate::at`] and bracket verdicts across `Low..High`. There is no
    /// niceness resolution. A missing band is the World-B signal.
    pub fn whole_house_rent(
        &self,
        neighbourhood: &str,
        bedrooms: u8,
    ) -> Result<Estimate, HomeCostError> {
        let stratum = self
            .whole_house
            .iter()
            .filter(|s| s.neighbourhood == neighbourhood && s.beds_min <= bedrooms)
            .max_by_key(|s| s.beds_min)
            .ok_or_else(|| {
                HomeCostError::NoRentAnchor(
                    neighbourhood.to_owned(),
                    "whole-house".to_owned(),
                    bedrooms,
                )
            })?;
        let cad = |v: f64| Cad::new(Decimal::from_f64(v).unwrap_or_default().round_dp(0));
        Ok(Estimate {
            low: cad(stratum.low),
            mid: cad(stratum.mid),
            high: cad(stratum.high),
        })
    }

    /// The whole-house gross rent yield at `edge` (ADR 0121): the anchor
    /// spec's listings-band ask × 12 / its snapshot price. The band fixes the
    /// LEVEL; the price distribution carries the beds × type × niceness
    /// structure. Bracket verdicts across `Low..High` exactly as with the raw
    /// band (ADR 0117 § 4). A missing anchor is a data-file error, never a
    /// silent fallback.
    pub fn house_rent_yield(&self, edge: BandEdge) -> Result<Decimal, HomeCostError> {
        let a = self
            .whole_house_anchor
            .as_ref()
            .ok_or(HomeCostError::NoYieldAnchor)?;
        let band = self.whole_house_rent(&a.neighbourhood, a.bedrooms)?;
        let price = self
            .price(
                &a.neighbourhood,
                a.property_type,
                a.bedrooms,
                Percentile::new(a.niceness_percentile)?,
            )?
            .mid
            .amount();
        if price <= Decimal::ZERO {
            return Err(HomeCostError::NoPriceAnchor(
                a.neighbourhood.to_string(),
                a.property_type.to_string(),
                a.bedrooms,
            ));
        }
        Ok(band.at(edge).amount() * Decimal::from(12) / price)
    }

    /// Yield-imputed rent (CAD/month) for a HOUSE-FORM spec (ADR 0121):
    /// `price(spec) × house_rent_yield(edge) / 12`. This is the honest price
    /// of "this entire home to ourselves" — the vendor's per-unit rents
    /// cannot say it, and the listings band alone has no beds/niceness
    /// resolution; the spec's own price supplies both.
    pub fn imputed_house_rent(
        &self,
        neighbourhood: &str,
        property_type: PropertyType,
        bedrooms: u8,
        percentile: Percentile,
        edge: BandEdge,
    ) -> Result<Cad, HomeCostError> {
        let y = self.house_rent_yield(edge)?;
        let price = self
            .price(neighbourhood, property_type, bedrooms, percentile)?
            .mid
            .amount();
        Ok(Cad::new((price * y / Decimal::from(12)).round_dp(0)))
    }

    /// Comparable rent for an owned dwelling. This values delivered shelter;
    /// it is not cash income and is distinct from the renter's avoided debit.
    pub fn owned_home_rent(
        &self,
        neighbourhood: &str,
        property_type: PropertyType,
        bedrooms: u8,
        percentile: Percentile,
        edge: BandEdge,
    ) -> Result<Cad, HomeCostError> {
        match property_type {
            PropertyType::Detached => {
                self.imputed_house_rent(neighbourhood, property_type, bedrooms, percentile, edge)
            }
            _ => self
                .spec_rent(neighbourhood, bedrooms, percentile)
                .map(|estimate| estimate.mid),
        }
    }

    /// Whether the neighbourhood key appears in any stratum. The key set is
    /// closed (ADR 0074 Decision 1): callers validate specs against this and
    /// fail LOUD on an unknown key — a missing *stratum* under a known key is
    /// the thin-market / World-B signal instead.
    pub fn knows_neighbourhood(&self, neighbourhood: &str) -> bool {
        self.price.iter().any(|s| s.neighbourhood == neighbourhood)
            || self.rent.iter().any(|s| s.neighbourhood == neighbourhood)
            || self
                .spec_rent
                .iter()
                .any(|s| s.neighbourhood == neighbourhood)
            || self
                .whole_house
                .iter()
                .any(|s| s.neighbourhood == neighbourhood)
    }
}

/// Linear interpolation of the stratum value at percentile `p`, clamping flat
/// outside the curve's endpoints. Returns `None` only for an empty curve.
fn interp(curve: &[QuantilePoint], p: u8) -> Option<f64> {
    if curve.is_empty() {
        return None;
    }
    let mut pts: Vec<QuantilePoint> = curve.to_vec();
    pts.sort_by_key(|c| c.p);
    let first = pts[0];
    let last = pts[pts.len() - 1];
    if p <= first.p {
        return Some(first.cad);
    }
    if p >= last.p {
        return Some(last.cad);
    }
    for w in pts.windows(2) {
        let (lo, hi) = (w[0], w[1]);
        if p >= lo.p && p <= hi.p {
            let frac = f64::from(p - lo.p) / f64::from(hi.p - lo.p);
            return Some(lo.cad + frac * (hi.cad - lo.cad));
        }
    }
    None
}

/// Build a `low/mid/high` estimate from a point and a fractional band, rounding
/// to whole dollars.
fn band(mid: Decimal, uncertainty: f64) -> Estimate {
    let u = Decimal::from_f64(uncertainty).unwrap_or_default();
    let low = mid * (Decimal::ONE - u);
    let high = mid * (Decimal::ONE + u);
    Estimate {
        low: Cad::new(low.round_dp(0)),
        mid: Cad::new(mid.round_dp(0)),
        high: Cad::new(high.round_dp(0)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Synthetic snapshot — tests assert code properties on made-up inputs,
    // NOT on the real data file (cf "tests are math tests"). One embedded-data
    // invariant test is the exception, marked below.
    const SYNTH: &str = r#"
        [meta]
        source = "TEST"
        source_url = "test://source"
        price_vintage = "TEST"
        rent_vintage = "TEST"
        price_uncertainty_pct = 0.10
        rent_uncertainty_pct = 0.05

        [[price]]
        neighbourhood = "testville"
        property_type = "detached"
        bedrooms = 4
        n = 500
        quantiles = [ {p=25, cad=800000.0}, {p=50, cad=1000000.0}, {p=75, cad=1400000.0} ]

        [[price]]
        neighbourhood = "testville"
        property_type = "condo"
        bedrooms = 2
        n = 300
        quantiles = [ {p=25, cad=425000.0}, {p=50, cad=500000.0}, {p=75, cad=650000.0} ]

        [[rent]]
        neighbourhood = "testville"
        property_type = "condo"
        bedrooms = 2
        n = 300
        quantiles = [ {p=25, cad=1800.0}, {p=50, cad=2000.0}, {p=75, cad=2300.0} ]

        [[rent]]
        neighbourhood = "testville"
        property_type = "townhouse"
        bedrooms = 5
        n = 40
        quantiles = [ {p=50, cad=9000.0} ]
        thin_market = true

        [[spec_rent]]
        neighbourhood = "testville"
        bedrooms = 4
        n = 900
        quantiles = [ {p=25, cad=2900.0}, {p=50, cad=3100.0}, {p=75, cad=3400.0} ]
    "#;

    const SYNTH_WHOLE_HOUSE: &str = r#"
        [meta]
        source = "TEST listings"
        vintage = "TEST"
        vintage_ym = "2026-07"

        [[whole_house]]
        neighbourhood = "testville"
        beds_min = 3
        n = 6
        low = 3000.0
        mid = 4000.0
        high = 4500.0

        [anchor]
        neighbourhood = "testville"
        property_type = "detached"
        bedrooms = 4
        niceness_percentile = 50

        [[whole_house]]
        neighbourhood = "testville"
        beds_min = 4
        n = 5
        low = 4200.0
        mid = 5000.0
        high = 6900.0

        [[listings]]
        area = "somewhere"
        beds = 3
        ask = 4000.0
        source = "test"
        included = true
    "#;

    fn table() -> AnchorTable {
        AnchorTable::from_toml_str(SYNTH).expect("synthetic snapshot parses")
    }

    fn table_with_whole_house() -> AnchorTable {
        let mut t = table();
        t.merge_whole_house_str(SYNTH_WHOLE_HOUSE)
            .expect("synthetic whole-house file parses");
        t
    }

    fn p(v: u16) -> Percentile {
        Percentile::new(v).unwrap()
    }

    #[test]
    fn percentile_50_is_the_stratum_median() {
        let est = table()
            .price("testville", PropertyType::Detached, 4, p(50))
            .unwrap();
        assert_eq!(est.mid, Cad::new(Decimal::from(1_000_000)));
    }

    #[test]
    fn higher_percentile_costs_more() {
        let t = table();
        let lo = t
            .price("testville", PropertyType::Detached, 4, p(25))
            .unwrap();
        let hi = t
            .price("testville", PropertyType::Detached, 4, p(75))
            .unwrap();
        assert!(lo.mid < hi.mid, "p25 {lo:?} should be < p75 {hi:?}");
    }

    #[test]
    fn curve_interpolates_between_quantiles() {
        // halfway between p50 (1.0M) and p75 (1.4M) at p62.5 ≈ p62 → 1.192M
        let est = table()
            .price("testville", PropertyType::Detached, 4, p(62))
            .unwrap();
        let expected = 1_000_000.0 + (12.0 / 25.0) * 400_000.0;
        assert_eq!(
            est.mid,
            Cad::new(Decimal::from_f64(expected).unwrap().round_dp(0))
        );
    }

    #[test]
    fn curve_clamps_flat_outside_endpoints() {
        let t = table();
        let p10 = t
            .price("testville", PropertyType::Detached, 4, p(10))
            .unwrap();
        assert_eq!(p10.mid, Cad::new(Decimal::from(800_000)));
        let p99 = t
            .price("testville", PropertyType::Detached, 4, p(99))
            .unwrap();
        assert_eq!(p99.mid, Cad::new(Decimal::from(1_400_000)));
    }

    #[test]
    fn band_orders_low_mid_high() {
        let est = table()
            .price("testville", PropertyType::Detached, 4, p(50))
            .unwrap();
        assert!(est.low < est.mid && est.mid < est.high);
        assert_eq!(est.low, Cad::new(Decimal::from(900_000))); // 1.0M * 0.90
        assert_eq!(est.high, Cad::new(Decimal::from(1_100_000))); // 1.0M * 1.10
    }

    #[test]
    fn missing_price_stratum_errors_with_bedrooms() {
        let t = table();
        let err = t
            .price("nowhere", PropertyType::Condo, 2, p(50))
            .unwrap_err();
        assert!(matches!(err, HomeCostError::NoPriceAnchor(_, _, 2)));
        // Right neighbourhood + type, wrong bedroom count → still no stratum.
        let err = t
            .price("testville", PropertyType::Detached, 3, p(50))
            .unwrap_err();
        assert!(matches!(err, HomeCostError::NoPriceAnchor(_, _, 3)));
    }

    #[test]
    fn rent_reads_the_stratum_at_the_percentile() {
        let t = table();
        let est = t.rent("testville", PropertyType::Condo, 2, p(50)).unwrap();
        assert_eq!(est.mid, Cad::new(Decimal::from(2000)));
        // Nicer spec rents higher — the empirical replacement for the retired
        // niceness-multiplier shaping.
        let nicer = t.rent("testville", PropertyType::Condo, 2, p(75)).unwrap();
        assert!(nicer.mid > est.mid);
        // Rent band uses the rent uncertainty (0.05): 2000 → [1900, 2100].
        assert_eq!(est.low, Cad::new(Decimal::from(1900)));
        assert_eq!(est.high, Cad::new(Decimal::from(2100)));
    }

    #[test]
    fn thin_market_rent_is_the_world_b_signal() {
        let err = table()
            .rent("testville", PropertyType::Townhouse, 5, p(50))
            .unwrap_err();
        assert!(
            matches!(err, HomeCostError::NoRentAnchor(_, _, 5)),
            "thin_market stratum must surface as NoRentAnchor"
        );
    }

    #[test]
    fn detached_rental_spec_is_world_b_by_design() {
        // The synthetic snapshot mirrors the real capture: NO detached rent rows.
        let err = table()
            .rent("testville", PropertyType::Detached, 4, p(50))
            .unwrap_err();
        assert!(matches!(err, HomeCostError::NoRentAnchor(_, _, 4)));
    }

    #[test]
    fn spec_rent_is_the_owned_home_counterfactual() {
        let t = table();
        // The pooled stratum answers even though detached has no typed rent.
        let est = t.spec_rent("testville", 4, p(50)).unwrap();
        assert_eq!(est.mid, Cad::new(Decimal::from(3100)));
        // Missing pooled stratum → World-B.
        let err = t.spec_rent("testville", 2, p(50)).unwrap_err();
        assert!(matches!(err, HomeCostError::NoRentAnchor(_, _, 2)));
    }

    #[test]
    fn knows_neighbourhood_is_the_closed_set_gate() {
        let t = table();
        assert!(t.knows_neighbourhood("testville"));
        assert!(!t.knows_neighbourhood("nowhere"));
    }

    #[test]
    fn whole_house_band_is_returned_verbatim_and_pools_beds() {
        let t = table_with_whole_house();
        // Exact beds_min match.
        let b3 = t.whole_house_rent("testville", 3).unwrap();
        assert_eq!(b3.mid, Cad::new(Decimal::from(4000)));
        assert_eq!(b3.low, Cad::new(Decimal::from(3000)));
        assert_eq!(b3.high, Cad::new(Decimal::from(4500)));
        // 5BR resolves to the largest beds_min <= 5 (the pooled 4+ band).
        let b5 = t.whole_house_rent("testville", 5).unwrap();
        assert_eq!(b5.mid, Cad::new(Decimal::from(5000)));
        // Below every band → World-B (no whole-house comp).
        let err = t.whole_house_rent("testville", 2).unwrap_err();
        assert!(matches!(err, HomeCostError::NoRentAnchor(_, _, 2)));
        // Unmerged table has no bands at all.
        let err = table().whole_house_rent("testville", 4).unwrap_err();
        assert!(matches!(err, HomeCostError::NoRentAnchor(_, _, 4)));
    }

    #[test]
    fn house_rent_yield_derives_from_the_anchor_and_prices_carry_structure() {
        // ADR 0121: yield = band.mid × 12 / price(anchor) — anchor is the
        // detached 4BR p50 ($1.0M) against the 4+ band mid ($5,000/mo) ⇒ 6%/yr.
        let t = table_with_whole_house();
        let y = t.house_rent_yield(BandEdge::Mid).unwrap();
        assert_eq!(y, Decimal::from_f64(0.06).unwrap());
        // The anchor spec's own imputed rent reproduces the band mid...
        let r50 = t
            .imputed_house_rent(
                "testville",
                PropertyType::Detached,
                4,
                Percentile::new(50).unwrap(),
                BandEdge::Mid,
            )
            .unwrap();
        assert_eq!(r50, Cad::new(Decimal::from(5000)));
        // ...and a nicer home's rent scales with ITS price (p75 $1.4M ⇒ $7,000):
        // the niceness resolution the raw band cannot express.
        let r75 = t
            .imputed_house_rent(
                "testville",
                PropertyType::Detached,
                4,
                Percentile::new(75).unwrap(),
                BandEdge::Mid,
            )
            .unwrap();
        assert_eq!(r75, Cad::new(Decimal::from(7000)));
        // Edge selection moves the LEVEL (bracket protocol, ADR 0117 § 4).
        let r50_low = t
            .imputed_house_rent(
                "testville",
                PropertyType::Detached,
                4,
                Percentile::new(50).unwrap(),
                BandEdge::Low,
            )
            .unwrap();
        assert_eq!(r50_low, Cad::new(Decimal::from(4200)));
        // A band file with no [anchor] fails loud.
        let bare = table();
        assert!(matches!(
            bare.house_rent_yield(BandEdge::Mid),
            Err(HomeCostError::NoYieldAnchor)
        ));
    }

    #[test]
    fn estimate_at_reads_the_selected_edge() {
        let t = table_with_whole_house();
        let b = t.whole_house_rent("testville", 4).unwrap();
        assert_eq!(b.at(BandEdge::Low), b.low);
        assert_eq!(b.at(BandEdge::Mid), b.mid);
        assert_eq!(b.at(BandEdge::High), b.high);
        assert_eq!(BandEdge::default(), BandEdge::Mid);
    }

    #[test]
    fn percentile_range_is_validated() {
        assert!(Percentile::new(0).is_err());
        assert!(Percentile::new(100).is_err());
        assert!(Percentile::new(1).is_ok());
        assert!(Percentile::new(99).is_ok());
    }

    #[test]
    fn rent_cpi_baseline_fields_parse() {
        let toml = r#"
            [meta]
            source = "S"
            source_url = "u"
            price_vintage = "v"
            rent_vintage = "v"
            rent_cpi_vector = 41692932
            rent_cpi_baseline_value = 163.5
            rent_cpi_baseline_ym = "2025-10"
        "#;
        let m = AnchorTable::from_toml_str(toml).unwrap().meta;
        assert_eq!(m.rent_cpi_vector, Some(41_692_932));
        assert_eq!(m.rent_cpi_baseline_value, Some(163.5));
        assert_eq!(m.rent_cpi_baseline_ym.as_deref(), Some("2025-10"));
    }

    /// EMBEDDED-DATA invariant gate (the one deliberate exception to
    /// synthetic-only tests): a corrupt or non-monotone committed snapshot must
    /// fail HERE, loudly, not downstream in a compiled plan. This is vendored
    /// market data (like the layer-1 parity fixtures), not household config.
    #[test]
    fn embedded_snapshot_parses_and_curves_are_monotone() {
        let t = AnchorTable::embedded().expect("committed snapshot parses");
        assert!(!t.price.is_empty() && !t.rent.is_empty() && !t.spec_rent.is_empty());
        let check = |label: &str, q: &[QuantilePoint]| {
            assert!(!q.is_empty(), "{label}: empty curve");
            let mut sorted = q.to_vec();
            sorted.sort_by_key(|c| c.p);
            for w in sorted.windows(2) {
                assert!(
                    w[1].cad >= w[0].cad,
                    "{label}: quantile curve not non-decreasing at p{}..p{}",
                    w[0].p,
                    w[1].p
                );
            }
            assert!(
                sorted.iter().all(|c| c.cad > 0.0),
                "{label}: non-positive CAD"
            );
        };
        for s in &t.price {
            check(
                &format!(
                    "price {}/{}/{}br",
                    s.neighbourhood, s.property_type, s.bedrooms
                ),
                &s.quantiles,
            );
        }
        for s in &t.rent {
            assert!(
                s.property_type != PropertyType::Detached,
                "detached rent rows are omitted by design (adjudication 2026-07-07)"
            );
            check(
                &format!(
                    "rent {}/{}/{}br",
                    s.neighbourhood, s.property_type, s.bedrooms
                ),
                &s.quantiles,
            );
        }
        for s in &t.spec_rent {
            check(
                &format!("spec_rent {}/{}br", s.neighbourhood, s.bedrooms),
                &s.quantiles,
            );
        }
        // Whole-house bands (ADR 0117): merged, ordered, positive, and n>0.
        assert!(
            !t.whole_house.is_empty(),
            "embedded table must merge the whole-house listings file"
        );
        assert!(t.whole_house_meta.is_some());
        for s in &t.whole_house {
            assert!(
                s.low > 0.0 && s.low <= s.mid && s.mid <= s.high,
                "whole_house {}/{}+br: band not ordered ({}/{}/{})",
                s.neighbourhood,
                s.beds_min,
                s.low,
                s.mid,
                s.high
            );
            assert!(s.n > 0, "whole_house {}: n must be > 0", s.neighbourhood);
        }
    }
}
