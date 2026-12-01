//! Merton's formula — TPAW stock allocation and spending tilt.
//!
//! Verbatim port from upstream `~/Projects/tpaw/src/lib/simulate/run/mertons_formula.rs`.
//! No vocabulary mapping needed for this module — Merton's formula is
//! pre-bucket math (stock allocation as a function of RRA + equity premium
//! + variance + time preference; spending tilt as a derived quantity).
//!
//! Uses f32 throughout (matches CUDA EFFICIENT MODE); per
//! [ADR 0006](../../../../docs/architecture/decisions/0006-decimal-at-edges-f64-in-hot-path.md),
//! f32 is acceptable for sub-percent-precision quantities in the
//! simulator hot path.

#[derive(Clone, Copy, Debug)]
pub struct MertonsResult {
    pub stock_allocation: f32,
    pub spending_tilt: f32,
}

#[derive(Clone, Copy, Debug)]
pub struct PlainClosure {
    annual_equity_premium_by_variance: f32,
    c0: f32,
    c1: f32,
    annual_additional_spending_tilt: f32,
}

#[derive(Clone, Copy, Debug)]
pub struct EffectiveClosure {
    plain_closure: PlainClosure,
    gamma_for_all_stocks: f32,
}

#[inline]
fn annual_to_monthly(annual: f32) -> f32 {
    (1.0_f32 + annual).powf(1.0 / 12.0) - 1.0
}

pub fn get_plain_closure(
    annual_r: f32,
    annual_equity_premium: f32,
    annual_variance_stocks: f32,
    time_preference: f32,
    annual_additional_spending_tilt: f32,
) -> PlainClosure {
    let ep_by_var = annual_equity_premium / annual_variance_stocks;
    let ep_pow2_by_2var = annual_equity_premium * ep_by_var * 0.5;
    PlainClosure {
        annual_equity_premium_by_variance: ep_by_var,
        c0: annual_r - time_preference + ep_pow2_by_2var,
        c1: ep_pow2_by_2var,
        annual_additional_spending_tilt,
    }
}

pub fn plain_mertons_formula(closure: PlainClosure, gamma: f32) -> MertonsResult {
    if gamma == f32::INFINITY {
        return MertonsResult {
            stock_allocation: 0.0,
            spending_tilt: annual_to_monthly(closure.annual_additional_spending_tilt),
        };
    }
    let one_over_gamma = 1.0 / gamma;
    let stock_allocation = closure.annual_equity_premium_by_variance * one_over_gamma;
    let annual_spending_tilt = one_over_gamma * closure.c0
        + one_over_gamma * one_over_gamma * closure.c1
        + closure.annual_additional_spending_tilt;
    MertonsResult {
        stock_allocation,
        spending_tilt: annual_to_monthly(annual_spending_tilt),
    }
}

pub fn get_effective_closure(
    annual_r: f32,
    annual_equity_premium: f32,
    annual_variance_stocks: f32,
    time_preference: f32,
    annual_additional_spending_tilt: f32,
) -> EffectiveClosure {
    let effective_ep = annual_equity_premium.max(0.0);
    EffectiveClosure {
        plain_closure: get_plain_closure(
            annual_r,
            effective_ep,
            annual_variance_stocks,
            time_preference,
            annual_additional_spending_tilt,
        ),
        gamma_for_all_stocks: effective_ep / annual_variance_stocks,
    }
}

pub fn effective_mertons_formula(closure: EffectiveClosure, gamma: f32) -> MertonsResult {
    let effective_gamma = closure.gamma_for_all_stocks.max(gamma);
    let mut result = plain_mertons_formula(closure.plain_closure, effective_gamma);
    result.stock_allocation = result.stock_allocation.clamp(0.0, 1.0);
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    // ---- Ported unit tests from upstream mertons_formula.rs::tests ----

    #[test]
    fn infinite_gamma_gives_zero_allocation() {
        let result =
            plain_mertons_formula(get_plain_closure(0.02, 0.03, 0.04, 0.0, 0.0), f32::INFINITY);
        assert_eq!(result.stock_allocation, 0.0);
    }

    #[test]
    fn known_allocation() {
        // bonds=0.02, stocks=0.05, equity_premium=0.03, variance=0.04, gamma=2
        // stock_allocation = 0.03/0.04/2 = 0.375
        let result = plain_mertons_formula(get_plain_closure(0.02, 0.03, 0.04, 0.0, 0.0), 2.0);
        assert!(
            (result.stock_allocation - 0.375).abs() < 1e-5,
            "got {}",
            result.stock_allocation
        );
    }

    #[test]
    fn negative_equity_premium_effective_gives_zero_allocation() {
        let result =
            effective_mertons_formula(get_effective_closure(0.05, -0.01, 0.04, 0.0, 0.0), 2.0);
        assert_eq!(result.stock_allocation, 0.0);
    }

    #[test]
    fn allocation_clamped_to_100_pct() {
        let result =
            effective_mertons_formula(get_effective_closure(0.02, 0.10, 0.04, 0.0, 0.0), 0.01);
        assert!(
            result.stock_allocation <= 1.0 + 1e-6,
            "got {}",
            result.stock_allocation
        );
        assert!(result.stock_allocation >= 0.999);
    }

    #[test]
    fn spending_tilt_at_rho_zero() {
        let result = plain_mertons_formula(get_plain_closure(0.02, 0.05, 0.04, 0.0, 0.0), 3.0);
        assert!(result.spending_tilt.is_finite());
    }

    // ---- Property tests ----

    use proptest::prelude::*;

    proptest! {
        // Stock allocation is non-increasing in γ (RRA): as γ grows, the
        // formula prescribes less in stocks (or the same; never more).
        // Standard Merton property. We check the *effective* form since
        // it includes the clamp at [0, 1].
        #[test]
        fn stock_allocation_monotone_in_gamma(
            r in 0.0_f32..0.10,
            ep in 0.0_f32..0.10,
            var in 0.005_f32..0.10,
            tp in 0.0_f32..0.05,
            tilt in 0.0_f32..0.05,
            gamma_low in 1.0_f32..10.0,
            gamma_delta in 0.001_f32..5.0,
        ) {
            let closure = get_effective_closure(r, ep, var, tp, tilt);
            let alloc_low = effective_mertons_formula(closure, gamma_low).stock_allocation;
            let alloc_high = effective_mertons_formula(closure, gamma_low + gamma_delta).stock_allocation;
            prop_assert!(
                alloc_high <= alloc_low + 1e-6,
                "alloc({}) = {} should be ≤ alloc({}) = {}",
                gamma_low + gamma_delta, alloc_high, gamma_low, alloc_low
            );
        }

        // Stock allocation always lands in [0, 1] (clamp invariant).
        #[test]
        fn stock_allocation_clamped_to_unit_interval(
            r in -0.05_f32..0.20,
            ep in -0.10_f32..0.30,
            var in 0.001_f32..0.50,
            tp in 0.0_f32..0.10,
            tilt in 0.0_f32..0.10,
            gamma in 0.01_f32..50.0,
        ) {
            let result = effective_mertons_formula(get_effective_closure(r, ep, var, tp, tilt), gamma);
            prop_assert!(
                result.stock_allocation >= 0.0 && result.stock_allocation <= 1.0,
                "stock_allocation = {} out of [0, 1]",
                result.stock_allocation
            );
        }

        // Negative effective equity premium yields zero allocation
        // (effective form max(0, ep) = 0 → all-bonds policy).
        #[test]
        fn negative_equity_premium_zero_allocation(
            r in 0.0_f32..0.10,
            ep in -0.10_f32..0.0_f32,
            var in 0.01_f32..0.10,
            gamma in 1.0_f32..10.0,
        ) {
            let result = effective_mertons_formula(get_effective_closure(r, ep, var, 0.0, 0.0), gamma);
            prop_assert_eq!(result.stock_allocation, 0.0);
        }
    }
}
