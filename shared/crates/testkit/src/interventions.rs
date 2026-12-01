//! Policy builders (gr9g) — construct the three interventions off the harness
//! household + the bare-overlay mortality sampler, so intervention_pipeline.rs
//! stays DRY across the matrix. Each mirrors the per-test builder in
//! `strategy/tests/{annuity,life,disability_insurance}_cash_mechanics.rs` but
//! sources the insured's dob/sex from the household projection (as the
//! production `*_from_params` builders do).

use domain::sex::Sex;
use domain::time::Date;

use crate::households::SalariedHousehold;
use crate::mortality::pricing_mortality_sampler;
use crate::time::ts;
use crate::{HORIZON, START};

/// Bootstrap-mean nominal discount over the flat zero-macro test series: real ==
/// nominal == 0 (the test fixtures carry zero real-rate + inflation). The annuity
/// and life pricing kernels are exercised at this rate; the DIRECTION of every
/// property is rate-independent (the cash-mechanics probes price at their own
/// flat-series means likewise).
pub const PRICING_R_NOM: f64 = 0.0;

/// npq0-calibrated life factors (bare multipliers, NOT 1+loading) — the same
/// values as `Calibration::{term,permanent}_life_factor`, mirrored from
/// `life_cash_mechanics.rs`.
pub const TERM_LIFE_FACTOR: f64 = 0.4168;
pub const PERM_LIFE_FACTOR: f64 = 1.3871;

/// The insured's (sex, dob) from the household projection — the production
/// sourcing (`HouseholdSnapshot::{sex_of,dob_of}`).
fn member_sex_dob(hh: &SalariedHousehold) -> (Sex, Date) {
    let snapshot = sim::HouseholdSnapshot::from_log(&hh.log).expect("household projection");
    let sex = snapshot.sex_of(hh.member).expect("member has sex");
    let dob = snapshot.dob_of(hh.member).expect("member has dob");
    (sex, dob)
}

/// Build an [`strategy::annuity::AnnuityPolicy`] on the household member
/// (single-life degenerate), priced over the harness `HORIZON` off the
/// default-overlay mortality + the flat series means. `fraction` is the
/// annuitized fraction of investable wealth at `t*`; `purchase_month_offset` is
/// the purchase month.
pub fn annuity_for(
    hh: &SalariedHousehold,
    product: strategy::annuity::SpiaProduct,
    fraction: f64,
    purchase_month_offset: u32,
) -> strategy::annuity::AnnuityPolicy {
    use strategy::annuity::policy::{AnnuitantMember, AnnuityPolicy};
    let (sex, dob) = member_sex_dob(hh);
    let mortality = pricing_mortality_sampler();
    let multiplier = mortality.household_select_multiplier();
    AnnuityPolicy::new(
        vec![AnnuitantMember {
            id: hh.member,
            sex,
            dob,
            multiplier,
        }],
        fraction,
        purchase_month_offset,
        product,
        market::calibration::Calibration::active().annuity_loading_lambda as f64,
        PRICING_R_NOM,
        0.0, // π̄ — flat zero-inflation test series
        mortality,
        ts(START.0, START.1),
        HORIZON as u32,
        domain::currency::CurrencyFacet::Usd,
        0.0, // floor_responsiveness_k (4bnu probe; inert)
    )
}

/// Build a [`strategy::life::LifeInsurancePolicy`] on the household member,
/// priced over the harness `HORIZON` off the default-overlay mortality.
/// `coverage` is the death benefit; the factor follows the product (term < 1,
/// perm > 1).
pub fn life_for(
    hh: &SalariedHousehold,
    product: strategy::life::LifeProduct,
    coverage: f64,
) -> strategy::life::LifeInsurancePolicy {
    use strategy::life::policy::{InsuredMember, LifeInsurancePolicy};
    let (sex, dob) = member_sex_dob(hh);
    let mortality = pricing_mortality_sampler();
    let multiplier = mortality.household_select_multiplier();
    let factor = match product {
        strategy::life::LifeProduct::Term { .. } => TERM_LIFE_FACTOR,
        strategy::life::LifeProduct::Permanent { .. } => PERM_LIFE_FACTOR,
    };
    LifeInsurancePolicy::new(
        InsuredMember {
            id: hh.member,
            sex,
            dob,
            multiplier,
        },
        coverage,
        product,
        factor,
        PRICING_R_NOM,
        mortality,
        ts(START.0, START.1),
        HORIZON as u32,
    )
}

/// Own-occ + residual configured terms at the given ABSOLUTE monthly benefit
/// (ADR 0070). Self-paid ⇒ tax-free benefit (`benefit_taxable: false`).
pub fn own_occ_terms(monthly_benefit: f64) -> strategy::disability_insurance::product::DiTerms {
    strategy::disability_insurance::product::DiTerms {
        monthly_benefit,
        elimination_months: 3,
        benefit_to_age: 65,
        own_occ: true,
        benefit_taxable: false,
    }
}

/// Build a [`strategy::disability_insurance::DisabilityInsurancePolicy`] on the
/// household member (the `Self_` earner) from the CONFIGURED product (ADR
/// 0070): the vendored `terms` + a configured monthly premium (the jvch
/// ~$105/mo anchor for the canonical own-occ + residual policy — an explicit
/// input, no longer derived).
pub fn di_for(
    hh: &SalariedHousehold,
    terms: strategy::disability_insurance::product::DiTerms,
) -> strategy::disability_insurance::DisabilityInsurancePolicy {
    // Configured monthly premium (jvch $80–130/mo band midpoint for the canonical
    // policy). The premium is a vendored input now, not priced off a factor.
    const MONTHLY_PREMIUM: f64 = 105.0;
    di_for_priced(hh, terms, MONTHLY_PREMIUM)
}

/// As [`di_for`] but with an explicit configured monthly premium — the seam the
/// vgthrv diagnostic arms exercise (premium dose-response 0 / ε / 1× / 10×,
/// paired with `own_occ_terms(0.0)` to zero the benefit side).
pub fn di_for_priced(
    hh: &SalariedHousehold,
    terms: strategy::disability_insurance::product::DiTerms,
    monthly_premium: f64,
) -> strategy::disability_insurance::DisabilityInsurancePolicy {
    use strategy::disability_insurance::DisabilityInsurancePolicy;
    let (_sex, dob) = member_sex_dob(hh);
    DisabilityInsurancePolicy::new(
        hh.member,
        dob,
        terms,
        monthly_premium,
        ts(START.0, START.1),
        // The salaried harness income is USD (`income_facets`), so the policy is
        // USD-denominated — byte-identical to the pre-pjhu hardcoded default.
        domain::currency::CurrencyFacet::Usd,
    )
}
