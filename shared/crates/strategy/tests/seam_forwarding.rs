//! Composed strategies forward the ADR 0080 / ADR 0081-D1 builder seams to
//! their inner base (tk tzfe3v).
//!
//! The runner injects two path-independent scalars on the TOP-LEVEL strategy:
//! the expected-investment-tax series (`with_expected_investment_tax`, ADR
//! 0080) and the realistic spending-planning horizon
//! (`with_spending_planning_horizon`, ADR 0081 Decision 1), and gates the
//! expensive tax-estimation MC on `uses_tax_aware_anchor()`. Those seams own
//! spending math that lives on the fold-owning bare `TpawStrategy` — every
//! wrapping combinator must forward them, or the annuity / flex-sleeve / DI
//! arms silently run on the pre-0080/0081 engine.
//!
//! This was the keystone of tzfe3v: the annuity arms scored "dead" in the
//! post-0075 re-baseline, and ADR 0081 D3 predicts they earn their keep only
//! once they actually run on the D1 engine. These tests prove the seam reaches
//! the innermost base through each combinator AND through a deep 3-layer
//! combinator stack
//! (`WithDisabilityInsurance<WithAnnuity<WithFlexDefenseSleeve<TpawStrategy>>>`).

use sim::strategy::StrategySeams;
use strategy::tpaw::single_month::TpawRunParams;
use strategy::tpaw::strategy::TpawStrategy;
use strategy::{WithAnnuity, WithDisabilityInsurance, WithFlexDefenseSleeve};
use testkit::{spaw_with, tpaw_with};

const HORIZON: usize = 24;
const START: (i32, u32) = (2026, 1);
const PLANNING_HORIZON: usize = 13; // expected lifespan < full sim horizon

fn tpaw_base() -> TpawStrategy {
    tpaw_with(
        "seam-tpaw",
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        vec![0.0; HORIZON],
        vec![3_000.0; HORIZON],
        vec![0.0; HORIZON],
    )
}

fn spaw_base() -> strategy::spaw::SpawStrategy {
    use strategy::spaw::single_month::SpawRunParams;
    spaw_with(
        "seam-spaw",
        HORIZON,
        START,
        SpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            stock_allocation_by_mfn: vec![0.5_f32; HORIZON],
        },
        vec![0.0; HORIZON],
        vec![3_000.0; HORIZON],
        vec![0.0; HORIZON],
    )
}

/// A distinctive tax series so the assertion can't pass on a default/zero.
fn tax_series() -> Vec<f64> {
    (0..HORIZON).map(|m| 100.0 + m as f64).collect()
}

/// The bare base is the ground truth: both seams land, and it consumes the
/// tax-aware anchor. (Guards against the wrapper "passing" by both base and
/// wrapper sharing a no-op.)
#[test]
fn bare_tpaw_consumes_both_seams() {
    let base = tpaw_base()
        .with_spending_planning_horizon(PLANNING_HORIZON)
        .with_expected_investment_tax(tax_series());
    assert_eq!(base.planning_horizon_months, Some(PLANNING_HORIZON));
    assert_eq!(base.expected_investment_tax_by_mfn, Some(tax_series()));
    assert!(base.uses_tax_aware_anchor());
}

/// `WithAnnuity` (a `WithOverlay`) forwards both seams + the anchor gate to its
/// inner base. The same code path backs `WithLifeInsurance` and
/// `WithDisabilityInsurance` (all three are `WithOverlay` aliases).
#[test]
fn with_annuity_forwards_both_seams_to_base() {
    let composed = WithAnnuity::new(tpaw_base(), None)
        .with_spending_planning_horizon(PLANNING_HORIZON)
        .with_expected_investment_tax(tax_series());
    assert_eq!(
        composed.base().planning_horizon_months,
        Some(PLANNING_HORIZON)
    );
    assert_eq!(
        composed.base().expected_investment_tax_by_mfn,
        Some(tax_series())
    );
    assert!(composed.uses_tax_aware_anchor());
}

/// `WithFlexDefenseSleeve` (a fold-owning sleeve) forwards too.
#[test]
fn with_flex_sleeve_forwards_both_seams_to_base() {
    let composed = WithFlexDefenseSleeve::new(tpaw_base(), None)
        .with_spending_planning_horizon(PLANNING_HORIZON)
        .with_expected_investment_tax(tax_series());
    assert_eq!(
        composed.base().planning_horizon_months,
        Some(PLANNING_HORIZON)
    );
    assert_eq!(
        composed.base().expected_investment_tax_by_mfn,
        Some(tax_series())
    );
    assert!(composed.uses_tax_aware_anchor());
}

/// A deep 3-layer combinator stack — the seam must reach the innermost
/// `TpawStrategy` through THREE stacked combinators.
#[test]
fn live_annuity_di_sleeve_stack_reaches_innermost_base() {
    let with_sleeve = WithFlexDefenseSleeve::new(tpaw_base(), None);
    let with_annuity = WithAnnuity::new(with_sleeve, None);
    let stack = WithDisabilityInsurance::new(with_annuity, Vec::new())
        .with_spending_planning_horizon(PLANNING_HORIZON)
        .with_expected_investment_tax(tax_series());

    let innermost = stack.base().base().base();
    assert_eq!(innermost.planning_horizon_months, Some(PLANNING_HORIZON));
    assert_eq!(innermost.expected_investment_tax_by_mfn, Some(tax_series()));
    assert!(stack.uses_tax_aware_anchor());
}

/// Negative control: forwarding delegates to the base, it does NOT hardcode the
/// anchor gate. A base that does not consume the anchor (SPAW) stays `false`
/// when wrapped, so the runner still skips the estimation MC for SPAW arms.
#[test]
fn anchor_gate_is_forwarded_not_hardcoded() {
    assert!(
        !WithAnnuity::new(spaw_base(), None).uses_tax_aware_anchor(),
        "WithAnnuity<SpawStrategy> must report the SPAW base's anchor gate (false)"
    );
    assert!(
        WithAnnuity::new(tpaw_base(), None).uses_tax_aware_anchor(),
        "WithAnnuity<TpawStrategy> must report the TPAW base's anchor gate (true)"
    );
}
