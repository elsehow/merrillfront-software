//! Shared construction of the optional [`AnnuityPolicy`] from BO params + the
//! plan log (n7b). Used by every `{Tpaw,Spaw}…And{Nom,Graded}Ann` composition's
//! `from_params` so the annuity-build logic lives in ONE place.
//!
//! Sources the pricing inputs the strategy `from_params(plan, prefs)` signature
//! does not pass directly:
//! - **annuitants**: the household members projected from `plan`
//!   (`HouseholdSnapshot`), with sex + dob; the per-member q_x multiplier uses
//!   the household select default (the mortality sampler's documented default).
//! - **λ**: `Calibration::active().annuity_loading_lambda` (global swappable
//!   constant; honors `--calibration_toml`).
//! - **r̄_nom / π̄**: the bootstrap-mean real rate + inflation over the SAME
//!   vendored `V7_OBSERVATIONS` series the runner's market sampler uses, so the
//!   pricing discount is bootstrap-coherent (ADR 0029).
//! - **mortality**: `MortalitySampler::load_default` (cohort + select overlays,
//!   the v3.0.0 default), shared via `Arc` for `conditional_survival`.

use std::sync::Arc;

use domain::symbol::Symbol;
use events::{EventLog, SamplerId};
use rust_decimal::prelude::ToPrimitive;
use sim::BlockBootstrapSampler;
use sim::HouseholdSnapshot;
use sim::horizon::horizon_from_log;
use sim::mortality::MortalitySampler;
use sim::optimizable::StrategyConstructionError;

use super::policy::{AnnuitantMember, AnnuityPolicy};
use super::product::SpiaProduct;

/// The annuity's BO axes, shared by every `+ann` composition: when to buy and
/// how much to annuitize. Flattened into each composition's `Params` next to
/// the base strategy's own params.
#[derive(Debug, Clone, Copy, serde::Deserialize)]
pub struct AnnuityParams {
    /// Purchase month as a (continuous, BO-searched) offset from the plan start;
    /// rounded to the nearest integer month at construction. Range `[0, horizon]`.
    pub purchase_month_offset: f64,
    /// Fraction of investable wealth annuitized at `t*`. Range `[0, 1]`; `0` =
    /// never (no `AnnuityPolicy` constructed → byte-identical to the bare base).
    pub annuitization_fraction: f64,
    /// Settlement currency of the SPIA contract (7l0y / ADR 0068 §5). NOT a
    /// BO-searched axis — a plan/study selection (`Usd` | `Cad`).
    /// `#[serde(default)]` ⇒ `Usd` when absent, so every existing BO param set
    /// (and every golden) stays byte-identical until a study opts into `Cad`.
    #[serde(default)]
    pub currency: domain::currency::CurrencyFacet,
    /// Floor-responsiveness coefficient `k` for the annuity-AWARENESS PROBE
    /// (merrillfront-4bnu). When `k > 0`, the composition adds a dynamic term to
    /// the base's realized savings-portfolio stock fraction each turn after
    /// purchase: `α ← clamp(α + k · floor_pv/portfolio_balance, 0, 1)`, where
    /// `floor_pv` is the PV of the remaining guaranteed annuity payouts (a
    /// bond-like backing that should free the liquid portfolio to hold more
    /// equity as the realized floor/portfolio ratio rises along the path). This
    /// is the DYNAMIC residual `4bnu` measures — the value a constant γ cannot
    /// express. `#[serde(default)]` ⇒ `0.0` ⇒ the awareness term is inert and the
    /// composition is byte-identical. Dormant infrastructure: every annuity
    /// STRATEGY was retired (the fraction-dial family in c3z8; annuitize-the-floor
    /// in tzfe3v as an informative null) — `WithAnnuity` is now library-only,
    /// exercised by the kernel-parity tests, so no live arm searches `k`. Kept for
    /// a future awareness probe. NB: a measurement probe, not the production
    /// awareness layer (tuem); gated on `4bnu`'s verdict (ADR 0051 §5).
    #[serde(default)]
    pub floor_responsiveness_k: f64,
}

/// Build the optional annuity component for a composition. Returns `Ok(None)`
/// when `annuitization_fraction <= 0` (the bit-identity short-circuit: no
/// policy, hence no `Action`, hence byte-identical to the bare base) OR when the
/// household has no annuitants (degenerate). Otherwise prices off the household
/// mortality + the bootstrap-coherent `r̄_nom` + the global λ.
pub fn annuity_from_params(
    product: SpiaProduct,
    params: AnnuityParams,
    plan: &EventLog,
) -> Result<Option<AnnuityPolicy>, StrategyConstructionError> {
    // Short-circuit: fraction 0 (or negative) → no annuity at all.
    if params.annuitization_fraction <= 0.0 {
        return Ok(None);
    }

    let horizon = horizon_from_log(plan);
    let start_at = horizon.start_at;
    let horizon_months = horizon.len_months;

    // Round the (continuous) purchase offset to an integer month, clamped into
    // the horizon.
    let purchase_month_offset =
        (params.purchase_month_offset.round().max(0.0) as u32).min(horizon_months);

    // Annuitants: every household member projected from the plan, with sex+dob.
    let household = HouseholdSnapshot::from_log(plan).map_err(|e| {
        StrategyConstructionError::BuildFailed(format!("household projection: {e:?}"))
    })?;
    let mortality = Arc::new(
        MortalitySampler::load_default(SamplerId("annuity-pricing".into())).map_err(|e| {
            StrategyConstructionError::BuildFailed(format!("mortality sampler: {e:?}"))
        })?,
    );
    // Household select multiplier as the per-member q_x scalar (the sampler's
    // documented default; idiosyncratic per-member overrides are out of scope
    // for the cash-mechanics cut).
    let multiplier = mortality.household_select_multiplier();
    // DETERMINISM: `all_member_ids()` iterates a `HashMap`, so its order is
    // hash-randomized PER PROCESS. The annuity tags `members[0]` as the J&S
    // truncation / survivor-re-registration key (`policy.rs::registration`), so
    // a non-deterministic order silently flips WHICH spouse anchors the income
    // stream between otherwise-identical runs — a ~0.7% score swing on the
    // canonical two-adult household. Sort by `MemberId` so `members[0]` is
    // stable, mirroring `HouseholdSnapshot::alive_member_ids`'s documented sort.
    let mut member_ids: Vec<_> = household.all_member_ids().collect();
    member_ids.sort();
    let members: Vec<AnnuitantMember> = member_ids
        .into_iter()
        .filter_map(|id| {
            let sex = household.sex_of(id)?;
            let dob = household.dob_of(id)?;
            Some(AnnuitantMember {
                id,
                sex,
                dob,
                multiplier,
            })
        })
        .collect();
    if members.is_empty() {
        // No annuitants with mortality metadata → cannot price a life annuity.
        return Ok(None);
    }

    // λ — the global swappable loading constant (honors --calibration_toml).
    let lambda = market::calibration::Calibration::active().annuity_loading_lambda as f64;

    // r̄_nom = r̄_real + π̄, both bootstrap-mean over the SAME V7 series the
    // runner samples (one throwaway sampler to read the two means).
    let market_sampler = BlockBootstrapSampler::new(
        market::V7_OBSERVATIONS.clone(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("SYNTH_REAL_RATE"),
        Symbol::new("SYNTH_INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        start_at,
        SamplerId("annuity-pricing-market".into()),
    );
    let r_real = market_sampler
        .historical_mean_real_rate()
        .value()
        .to_f64()
        .unwrap_or(0.0);
    // SYNTH_INFLATION is a MONTHLY leg; annualize it before forming the annual
    // nominal rate and before carrying it as the policy's expected-inflation
    // field (yq8k.5 — the raw monthly leg under-counted inflation ~12×).
    let pi_monthly = market_sampler
        .historical_mean_inflation()
        .value()
        .to_f64()
        .unwrap_or(0.0);
    let pi_annual = annualize_monthly(pi_monthly);
    let r_nom = annual_nominal_rate(r_real, pi_monthly);

    Ok(Some(AnnuityPolicy::new(
        members,
        params.annuitization_fraction,
        purchase_month_offset,
        product,
        lambda,
        r_nom,
        pi_annual,
        mortality,
        start_at,
        horizon_months,
        // 7l0y / ADR 0068 §5: contract settlement currency. Sourced from the
        // annuity params (a plan/study selection), defaulting `Usd` when absent,
        // so the default build is byte-identical. TODO(7l0y follow-on): the
        // CAD-annuity study/plan selects `Cad` here once the long-CAD-curve price
        // + foreign-annuity treaty tax land.
        params.currency,
        // 4bnu awareness probe: floor-responsiveness k (0.0 for the naive
        // composition ⇒ inert ⇒ byte-identical; the -aware composition searches it).
        params.floor_responsiveness_k,
    )))
}

/// Annualize a monthly rate: `(1 + m)^12 − 1`. `pub(crate)` so the policy can
/// reuse it when reading the path's inflation leg at `t*` (yq8k.2).
pub(crate) fn annualize_monthly(monthly: f64) -> f64 {
    (1.0 + monthly).powi(12) - 1.0
}

/// The annual nominal rate `r̄_nom` for SPIA pricing, from the (bootstrap-mean
/// at construction, or path-realized at `t*`) real-rate and inflation legs. The
/// legs are in DIFFERENT units: `SYNTH_REAL_RATE` is an ANNUAL rate;
/// `SYNTH_INFLATION` is a MONTHLY rate (see the block-bootstrap band tests). So
/// the annual nominal rate adds the real (annual) rate to the ANNUALIZED
/// inflation — adding the raw monthly leg under-counts inflation ~12×
/// (`merrillfront-yq8k.5`). `pub(crate)` so the policy can form the path nominal
/// rate at the purchase month (yq8k.2 / ADR 0061 §2).
pub(crate) fn annual_nominal_rate(real_rate_annual: f64, inflation_monthly: f64) -> f64 {
    real_rate_annual + annualize_monthly(inflation_monthly)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn annual_nominal_rate_annualizes_the_monthly_inflation_leg() {
        // SYNTH_REAL_RATE ≈ 2%/yr (annual); SYNTH_INFLATION ≈ 0.2%/mo (monthly,
        // ≈2.4%/yr). The annual nominal rate must add the ANNUALIZED inflation,
        // not the raw monthly leg (which under-counts inflation ~12×, yq8k.5).
        let got = annual_nominal_rate(0.02, 0.002);
        // 0.02 + ((1.002)^12 − 1) ≈ 0.02 + 0.0242655 = 0.0442655
        assert!(
            (got - 0.0442655).abs() < 1e-6,
            "annual nominal rate must annualize the monthly inflation leg: \
             got {got}, expected ≈ 0.0442655 (the raw-add bug gives 0.022)"
        );
    }
}
