//! Shared construction of the optional [`LifeInsurancePolicy`] from BO params +
//! the plan log (zrxu). Used by every `{tpaw,spaw,dasdp}-{term,perm}-life-{self,
//! partner}` composition's `from_params` so the life-build logic lives in ONE
//! place.
//!
//! Sources the pricing inputs the strategy `from_params(plan, prefs)` signature
//! does not pass directly:
//! - **insured**: selected by `HouseholdRole` (`InsureWhom`) from the household
//!   projected from `plan` — `Self_` or `Partner`. The per-member q_x multiplier
//!   uses the household select default (the mortality sampler's documented
//!   default).
//! - **factor**: `Calibration::active().{term,permanent}_life_factor`
//!   (product-specific global swappable constant; honors `--calibration_toml`).
//! - **r̄_nom**: the bootstrap-mean real rate + inflation over the SAME vendored
//!   `V7_OBSERVATIONS` the runner's market sampler uses, so the pricing discount
//!   is bootstrap-coherent (ADR 0029) — identical sourcing to the annuity.
//! - **mortality**: `MortalitySampler::load_default` (cohort + select overlays,
//!   the v3.0.0 default), shared via `Arc` for `conditional_survival`.

use std::sync::Arc;

use domain::household::HouseholdRole;
use domain::symbol::Symbol;
use events::{EventLog, SamplerId};
use rust_decimal::prelude::ToPrimitive;
use sim::BlockBootstrapSampler;
use sim::HouseholdSnapshot;
use sim::horizon::horizon_from_log;
use sim::mortality::MortalitySampler;
use sim::optimizable::StrategyConstructionError;

use super::policy::{InsuredMember, LifeInsurancePolicy};
use super::product::LifeProduct;

/// Which household role the policy insures. Ownership and individual loss
/// balances can make the modeled consequences differ between the two roles;
/// those facts come from the selected plan, never from software defaults.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InsureWhom {
    /// Insure the `HouseholdRole::Self_` member.
    SelfMember,
    /// Insure the `HouseholdRole::Partner` member.
    Partner,
}

impl InsureWhom {
    fn role(self) -> HouseholdRole {
        match self {
            InsureWhom::SelfMember => HouseholdRole::Self_,
            InsureWhom::Partner => HouseholdRole::Partner,
        }
    }

    /// Stable kebab label for composition / registry names.
    pub fn label(self) -> &'static str {
        match self {
            InsureWhom::SelfMember => "self",
            InsureWhom::Partner => "partner",
        }
    }
}

/// The life policy's BO axis, shared by every `+life` composition: the coverage
/// (death benefit). Flattened into each composition's `Params` next to the base
/// strategy's own params. `coverage == 0` ⇒ no policy (byte-identical to bare).
#[derive(Debug, Clone, Copy, serde::Deserialize)]
pub struct LifeParams {
    /// Coverage / death benefit in dollars. Range `[0, ∞)`; `0` = no policy
    /// (the bit-identity short-circuit). Default-of-record ~$1.5M/parent (set by
    /// the BO trial, not here).
    pub coverage: f64,
}

/// Build the optional life component for a composition. Returns `Ok(None)` when
/// `coverage <= 0` (the bit-identity short-circuit: no policy, hence no
/// `Action`, hence byte-identical to the bare base) OR when the insured role is
/// absent / lacks mortality metadata (degenerate). Otherwise prices off the
/// insured's mortality + the bootstrap-coherent `r̄_nom` + the product factor.
pub fn life_from_params(
    product: LifeProduct,
    insure_whom: InsureWhom,
    params: LifeParams,
    plan: &EventLog,
) -> Result<Option<LifeInsurancePolicy>, StrategyConstructionError> {
    // Short-circuit: coverage 0 (or negative) → no policy at all.
    if params.coverage <= 0.0 {
        return Ok(None);
    }

    let horizon = horizon_from_log(plan);
    let start_at = horizon.start_at;
    let horizon_months = horizon.len_months;

    // Insured: the member with the requested role, projected from the plan.
    let household = HouseholdSnapshot::from_log(plan).map_err(|e| {
        StrategyConstructionError::BuildFailed(format!("household projection: {e:?}"))
    })?;
    let mortality = Arc::new(
        MortalitySampler::load_default(SamplerId("life-pricing".into())).map_err(|e| {
            StrategyConstructionError::BuildFailed(format!("mortality sampler: {e:?}"))
        })?,
    );
    let multiplier = mortality.household_select_multiplier();
    let target_role = insure_whom.role();
    let insured = household.all_member_ids().find_map(|id| {
        if household.role_of(id) != Some(target_role) {
            return None;
        }
        let sex = household.sex_of(id)?;
        let dob = household.dob_of(id)?;
        Some(InsuredMember {
            id,
            sex,
            dob,
            multiplier,
        })
    });
    let Some(insured) = insured else {
        // No member with that role + mortality metadata → cannot price a life
        // policy (e.g. a single-member household has no Partner).
        return Ok(None);
    };

    // Product-specific calibration factor — the global swappable constant
    // (honors --calibration_toml). A bare multiplier (term < 1, perm > 1): see
    // `Calibration::{term,permanent}_life_factor`.
    let cal = market::calibration::Calibration::active();
    let factor = match product {
        LifeProduct::Term { .. } => cal.term_life_factor as f64,
        LifeProduct::Permanent { .. } => cal.permanent_life_factor as f64,
    };

    // r̄_nom = r̄_real + π̄, bootstrap-mean over the SAME V7 series the runner
    // samples (one throwaway sampler to read the two means) — identical sourcing
    // to the annuity, so the life + annuity discounts are bootstrap-coherent.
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
        SamplerId("life-pricing-market".into()),
    );
    let r_real = market_sampler
        .historical_mean_real_rate()
        .value()
        .to_f64()
        .unwrap_or(0.0);
    let pi_bar = market_sampler
        .historical_mean_inflation()
        .value()
        .to_f64()
        .unwrap_or(0.0);
    let r_nom = r_real + pi_bar;

    Ok(Some(LifeInsurancePolicy::new(
        insured,
        params.coverage,
        product,
        factor,
        r_nom,
        mortality,
        start_at,
        horizon_months,
    )))
}
