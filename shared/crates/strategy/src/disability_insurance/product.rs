//! Disability-insurance product terms + the residual-rider benefit mechanic
//! (b4su; absolute-benefit CONFIGURED product per ADR 0070).
//!
//! A CONFIGURED IDI product (ADR 0070): an ABSOLUTE monthly benefit, an
//! elimination period, a benefit-end age, an own-occ rider, and a benefit
//! taxability flag — all vendored from the `household.yaml`
//! `disability_insurance:` block (no longer a fraction of gross income; no
//! longer BO-searched). The single load-bearing product behavior lives here:
//! [`DiTerms::scaled_benefit`] — how the monthly benefit responds to the
//! episode's `residual_loss_fraction`, WITH vs WITHOUT the residual rider. That
//! is the whole point of the component (the rider has scoreable value precisely
//! on a knowledge worker's mixture of small partial losses + a near-total tail).

use serde::{Deserialize, Serialize};

/// The real residual-rider income-loss FLOOR: a partial loss below this pays
/// nothing even WITH the rider (the industry "≥20% income-loss" residual gate).
pub const RESIDUAL_LOSS_FLOOR: f64 = 0.20;

/// The income-loss fraction at/above which a loss is treated as TOTAL — the
/// benefit pays the full `monthly_benefit` (binary-total) regardless of the
/// rider. Matches the disability sampler's severe-loss notion (a near-total
/// cognitive/severe episode). Below this (and ≥ the floor) is the residual
/// proportional band.
pub const TOTAL_LOSS_THRESHOLD: f64 = 0.80;

/// The configured disability-insurance product terms (ADR 0070). Vendored from
/// the `household.yaml` `disability_insurance:` block; the premium lives on the
/// [`DisabilityInsurancePolicy`](super::policy::DisabilityInsurancePolicy)
/// (also configured), not derived from these terms.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct DiTerms {
    /// ABSOLUTE monthly benefit (the vendored coverage amount), in the policy's
    /// native currency. The "full" benefit a total loss pays; the residual
    /// mechanic scales it for a partial loss. `0` ⇒ no benefit.
    pub monthly_benefit: f64,
    /// Elimination period in months: the benefit starts only after the member
    /// has been disabled this many months. jvch modal 90 days (3 months).
    pub elimination_months: u32,
    /// Benefit-end age: the benefit (and the premium) stop at this age. jvch
    /// to-65.
    pub benefit_to_age: u32,
    /// Own-occ + residual rider on (true) vs off. Drives the benefit's response
    /// to a PARTIAL loss: with own-occ + residual the benefit is proportional to
    /// the loss; without, a partial loss pays nothing (binary any-occ).
    pub own_occ: bool,
    /// Whether the benefit is taxable income — employer-paid group LTD,
    /// ITA 6(1)(f) (`true`) vs tax-free self-paid own-occ IDI (`false`). Carried
    /// from config; the tax-engine treatment of a taxable benefit is a ground-up
    /// follow-up (ADR 0070), so the runner still tags the synthesized benefit
    /// `TaxFree` for now.
    pub benefit_taxable: bool,
}

impl DiTerms {
    /// Is the residual rider in force? The residual rider rides with the own-occ
    /// election (the own-occ + residual package is the jvch anchor);
    /// `own_occ == false` is the plain any-occ binary policy (e.g. group LTD).
    pub fn residual_rider(&self) -> bool {
        self.own_occ
    }

    /// The monthly benefit for an episode with income-loss `residual_loss_fraction`
    /// — the residual-rider mechanic (ADR 0070, the whole point), off the
    /// configured absolute `monthly_benefit`:
    ///
    /// - **Total loss** (`loss ≥ TOTAL_LOSS_THRESHOLD`): the full
    ///   `monthly_benefit`, both WITH and WITHOUT the rider.
    /// - **Partial loss** (`RESIDUAL_LOSS_FLOOR ≤ loss < TOTAL_LOSS_THRESHOLD`):
    ///   WITH the residual rider → `monthly_benefit × loss` (proportional — the
    ///   real 20%-floor residual mechanic); WITHOUT → **nothing** (binary).
    /// - **Sub-floor loss** (`loss < RESIDUAL_LOSS_FLOOR`): nothing, even with the
    ///   rider (the residual ≥20% gate).
    ///
    /// Returns a non-negative monthly dollar amount (native currency).
    pub fn scaled_benefit(&self, residual_loss_fraction: f64) -> f64 {
        if self.monthly_benefit <= 0.0 {
            return 0.0;
        }
        let full = self.monthly_benefit;
        let loss = residual_loss_fraction.clamp(0.0, 1.0);
        if loss >= TOTAL_LOSS_THRESHOLD {
            // Total (near-total) loss: full benefit either way.
            full
        } else if loss >= RESIDUAL_LOSS_FLOOR {
            // Partial loss in the residual band.
            if self.residual_rider() {
                full * loss // proportional to the realized loss
            } else {
                0.0 // binary policy pays nothing on a partial loss
            }
        } else {
            // Below the residual floor: nothing, even with the rider.
            0.0
        }
    }

    /// Stable kebab label for the synthesized benefit/premium categories +
    /// registry/composition names (own-occ vs any-occ).
    pub fn label(&self) -> &'static str {
        if self.own_occ { "ownocc" } else { "anyocc" }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ~$6,750/mo own-occ benefit (the jvch anchor) — now an ABSOLUTE amount.
    const BENEFIT: f64 = 6_750.0;

    fn own_occ_terms() -> DiTerms {
        DiTerms {
            monthly_benefit: BENEFIT,
            elimination_months: 3,
            benefit_to_age: 65,
            own_occ: true,
            benefit_taxable: false,
        }
    }

    fn any_occ_terms() -> DiTerms {
        DiTerms {
            own_occ: false,
            ..own_occ_terms()
        }
    }

    #[test]
    fn total_loss_pays_full_benefit_both_riders() {
        assert!((own_occ_terms().scaled_benefit(1.0) - BENEFIT).abs() < 1e-9);
        assert!((any_occ_terms().scaled_benefit(1.0) - BENEFIT).abs() < 1e-9);
        // At the total threshold exactly → total.
        assert!((own_occ_terms().scaled_benefit(TOTAL_LOSS_THRESHOLD) - BENEFIT).abs() < 1e-9);
    }

    #[test]
    fn partial_loss_with_rider_is_proportional_without_is_nothing() {
        let loss = 0.40;
        // WITH residual rider: proportional to the loss.
        assert!((own_occ_terms().scaled_benefit(loss) - BENEFIT * loss).abs() < 1e-9);
        // WITHOUT: binary → nothing on a partial loss.
        assert_eq!(any_occ_terms().scaled_benefit(loss), 0.0);
    }

    #[test]
    fn sub_floor_loss_pays_nothing_even_with_rider() {
        let loss = 0.10; // below the 20% floor
        assert_eq!(own_occ_terms().scaled_benefit(loss), 0.0);
        assert_eq!(any_occ_terms().scaled_benefit(loss), 0.0);
    }

    #[test]
    fn just_above_floor_with_rider_pays_proportional() {
        let loss = RESIDUAL_LOSS_FLOOR; // exactly at the floor → pays
        assert!((own_occ_terms().scaled_benefit(loss) - BENEFIT * loss).abs() < 1e-9);
    }

    #[test]
    fn zero_benefit_pays_nothing() {
        let terms = DiTerms {
            monthly_benefit: 0.0,
            ..own_occ_terms()
        };
        assert_eq!(terms.scaled_benefit(1.0), 0.0);
    }
}
