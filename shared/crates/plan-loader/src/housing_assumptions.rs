//! Carrying-cost + financing assumptions for the buy-side housing catalogue
//! (ADR 0074 v4 inc4 Step B) — the inputs `home-cost` deliberately does NOT
//! carry (it is price + comparable-rent only). Two families:
//!
//! - **Carrying cost** (ADR 0074 Decision 2): the owned home's holding-cost
//!   streams — property tax + maintenance + insurance + (condo) strata. Modeled
//!   as an annual fraction of price, by property type (strata makes a condo's
//!   profile differ from a detached's).
//! - **Financing** (ADR 0074 Decision 3): the mortgage terms — down-payment
//!   fraction (LTV), amortization, the Canadian renewal term, the rate spread
//!   over the sampled government rate, and the purchase-side transaction cost.
//!
//! These are **data quantities with provenance, not tuned knobs**. The carrying
//! rate especially is verdict-driving, so it is an EXPLICIT, bracketed input —
//! finalized with Vancouver sourcing at the config cutover (inc4 Step E) and
//! reported as a robustness axis (ADR 0074 Decision 7), never a fitted point
//! estimate (the no-tunable-params discipline). The values in [`Default`] are
//! documented mid-points; the tests that exercise the catalogue mechanism use
//! SYNTHETIC assumptions (ADR 0078), so they do not depend on these numbers.
//!
//! LTV is a within-plan sensitivity sweep (ADR 0074 Decision 4), not a search
//! dim: a sweep re-derives the catalogue at a different `down_payment_fraction`.

use home_cost::PropertyType;

/// The buy-side carrying + financing assumptions applied to every
/// `housing_needs` phase when the plan-loader builds the buyable-home catalogue.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct HousingAssumptions {
    /// Annual carrying cost as a fraction of price, for a **detached** house:
    /// property tax + maintenance + insurance, no strata.
    pub carrying_rate_detached: f64,
    /// Annual carrying cost as a fraction of price, for a **townhouse**:
    /// tax + maintenance + insurance + modest strata.
    pub carrying_rate_townhouse: f64,
    /// Annual carrying cost as a fraction of price, for a **condo**:
    /// tax + strata + insurance + low maintenance.
    pub carrying_rate_condo: f64,
    /// Down-payment fraction in `(0, 1]` (LTV = 1 − this). Conventional 20%.
    pub down_payment_fraction: f64,
    /// Mortgage amortization (months). 300 = 25 years.
    pub amortization_months: u32,
    /// Canadian renewal term (months). 60 = the 5-year fixed term; the payment
    /// re-strikes at each renewal from the sampled rate (ADR 0074 Decision 3).
    pub term_months: u32,
    /// Annual spread over the sampled government rate (empirical, ADR 0074
    /// Decision 3).
    pub rate_spread_annual: f64,
    /// Purchase-side round-trip transaction cost as a fraction of price (BC
    /// property transfer tax + legal + closing), charged once at purchase.
    pub transaction_cost_fraction: f64,
    /// Sale-side transaction cost as a fraction of the SALE price (realtor
    /// commission + legal on disposition, ADR 0074 inc5). Charged at the sale
    /// of a non-terminal owned phase (the downsize); the terminal home is held
    /// to death and never sold.
    pub selling_cost_fraction: f64,
    /// Niceness-percentile bump for the `Upgrade` tier over the schedule's
    /// `Floor` percentile (ADR 0074 Decision 4), capped at 99. The old
    /// `family_home` (75) vs `family_home_luxe` (90) pair = a +15 bump.
    pub upgrade_percentile_delta: u16,
}

impl HousingAssumptions {
    /// The annual carrying-cost rate (fraction of price) for `property_type`.
    pub fn carrying_rate(&self, property_type: PropertyType) -> f64 {
        match property_type {
            PropertyType::Detached => self.carrying_rate_detached,
            PropertyType::Townhouse => self.carrying_rate_townhouse,
            PropertyType::Condo => self.carrying_rate_condo,
        }
    }
}

impl Default for HousingAssumptions {
    /// Documented Vancouver mid-point placeholders (inc4 Step B). Finalized with
    /// proper sourcing + a reported bracket at the config cutover (Step E / ADR
    /// 0074 Decision 7); the mechanism does not depend on the exact values.
    ///
    /// Carrying rates: Vancouver residential property tax ≈0.28% of value
    /// (City of Vancouver mill rate); maintenance ≈0.85% (detached) down to
    /// ≈0.15% (condo, exterior covered by strata); homeowner/strata insurance
    /// ≈0.1–0.2%; condo strata ≈0.55% of value/yr. Financing: 20% down, 25-yr
    /// amortization, 5-yr Canadian fixed term, ~1.5pp spread, ~3% purchase
    /// transaction cost.
    fn default() -> Self {
        Self {
            carrying_rate_detached: 0.013,
            carrying_rate_townhouse: 0.0125,
            carrying_rate_condo: 0.0105,
            down_payment_fraction: 0.20,
            amortization_months: 300,
            term_months: 60,
            rate_spread_annual: 0.015,
            transaction_cost_fraction: 0.03,
            // Realtor commission (~3–5% in BC, tiered) + legal/discharge on
            // sale; ~5% round-trip mid-point.
            selling_cost_fraction: 0.05,
            upgrade_percentile_delta: 15,
        }
    }
}
