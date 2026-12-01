//! Fixed-weight allocation arms over the TPAW spending rule — the
//! flat-optimum bake-off (docs/studies/2026-07-12-flat-optimum-tpaw-vs-fixed-9010.md).
//!
//! Each arm keeps TPAW's spending machinery (waterfall, dial, NPV budget)
//! and replaces only the allocation rule with a constant financial-portfolio
//! stock fraction W. Two coordinated pieces express spec decision D1 (the
//! budget must price the portfolio the household actually holds):
//!
//! 1. Construction pins the precompute via
//!    [`TpawStrategy::with_pinned_stock_allocation`] — the flexible-NPV
//!    discount, amortization factor, legacy discount, and expected-run
//!    anchor all price a constant-W portfolio instead of the Merton share.
//! 2. `act()` overrides the emitted `Allocation` action to exactly W —
//!    the base's wealth-dependent savings-portfolio conversion
//!    (`after_withdrawals_allocation_savings_portfolio`) is discarded.
//!    `fold_portfolio` reads `stock_fraction` from the action (ADR 0043),
//!    so wealth dynamics follow W with no further change.
//!
//! Known approximation, stated in the study spec: the precompute pin acts at
//! the TOTAL-portfolio grain (the budget machinery's native unit) while the
//! emission is W on the SAVINGS portfolio. The two coincide as income NPV
//! becomes small relative to financial wealth. Applicability depends on the
//! selected plan; no household-specific calibration is implied.
//!
//! W is enumerated as fixed variants (the Kaplan `variants.rs` pattern),
//! never searched: the arms are hypotheses, not candidates. Each variant
//! exposes exactly TPAW's 3-dim parameter space so the sweep-fit spending
//! params (γ for the tilt shape, tilt, ρ) ride the trial JSON unchanged.

use domain::time::Timestamp;
use events::{EventLog, StrategyId};
use preference::PreferenceSnapshot;
use sim::PortfolioState;
use sim::StrategyView;
use sim::action::{Action, ActionKind};
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};
use sim::strategy::{DecoratesStrategy, Strategy};

use crate::housing::{HousingSelection, WithHousingPlan, housing_policies_from_log};
use crate::tpaw::single_month::FundingRule;
use crate::tpaw::{TpawParams, TpawStrategy};

/// TPAW spending + constant allocation W. Base emitter (Withdrawal +
/// Allocation, one of each per turn), so kernel-eligible like `tpaw`.
pub struct TpawSpendFixedAlloc {
    inner: TpawStrategy,
    w: f32,
    id: StrategyId,
}

impl TpawSpendFixedAlloc {
    /// Wrap a constructed TPAW base, pinning its precompute to `w` and
    /// stamping the arm's registry id. The base uses the same savings weight
    /// for actual returns, expected wealth, and goal-cohort balances.
    pub fn new(base: TpawStrategy, w: f32, id: &str) -> Self {
        Self {
            inner: base.with_pinned_stock_allocation(w),
            w,
            id: StrategyId(id.into()),
        }
    }

    pub fn horizon_months(&self) -> usize {
        self.inner.horizon_months
    }
}

impl Strategy for TpawSpendFixedAlloc {
    type PathState = <TpawStrategy as Strategy>::PathState;

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn emits(&self) -> &[ActionKind] {
        self.inner.emits()
    }

    fn init_path<V: StrategyView>(&self, view: &V, seed: u64) -> Self::PathState {
        self.inner.init_path(view, seed)
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        let mut actions = self.inner.act(view, state, t, seed);
        for action in &mut actions {
            if let Action::Allocation(d) = action {
                d.stock_fraction = self.w;
            }
        }
        actions
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        state: &Self::PathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        // The base fold reads stock_fraction from the (overridden) Allocation
        // action, so the wealth blend follows W.
        self.inner.fold_portfolio(prior, state, actions, view, t)
    }
}

/// Seam injections (expected-tax anchor, spending horizon, flex priority)
/// reach the TPAW base through the ADR 0111 blanket forwarding impl.
impl DecoratesStrategy for TpawSpendFixedAlloc {
    type Base = TpawStrategy;
    fn base(&self) -> &TpawStrategy {
        &self.inner
    }
    fn map_base(self, f: impl FnOnce(TpawStrategy) -> TpawStrategy) -> Self {
        Self {
            inner: f(self.inner),
            w: self.w,
            id: self.id,
        }
    }
}

macro_rules! fixed_alloc_variant {
    ($name:ident, $w:expr, $id:literal) => {
        pub struct $name(pub TpawSpendFixedAlloc);

        impl_strategy_newtype!($name, TpawSpendFixedAlloc);

        impl $name {
            pub fn horizon_months(&self) -> usize {
                self.0.horizon_months()
            }
        }

        impl OptimizableStrategy for $name {
            type Params = TpawParams;

            fn parameter_space() -> ParameterSpace {
                TpawStrategy::parameter_space()
            }

            fn from_params(
                params: TpawParams,
                plan: &EventLog,
                prefs: &PreferenceSnapshot,
            ) -> Result<Self, StrategyConstructionError> {
                let base = TpawStrategy::from_params(params, plan, prefs)?;
                Ok(Self(TpawSpendFixedAlloc::new(base, $w, $id)))
            }
        }
    };
}

fixed_alloc_variant!(FixedAllocE75, 0.75, "fixed-e75");
fixed_alloc_variant!(FixedAllocE87, 0.87, "fixed-e87");
fixed_alloc_variant!(FixedAllocE90, 0.90, "fixed-e90");
fixed_alloc_variant!(FixedAllocE100, 1.00, "fixed-e100");

/// Union of the TPAW base's params + the housing selection, mirroring
/// [`TpawWithHousingParams`](crate::tpaw_with_housing::TpawWithHousingParams):
/// γ/tilt/ρ at the top level, the tenure×tier choice under a `housing` key.
/// Absent / `{ "buy": [] }` ⇒ the all-rent identity arm.
#[derive(Debug, Clone, serde::Deserialize)]
pub struct FixedAllocWithHousingParams {
    #[serde(flatten)]
    pub tpaw: TpawParams,
    #[serde(default)]
    pub housing: HousingSelection,
}

macro_rules! fixed_alloc_housing_variant {
    ($name:ident, $w:expr, $id:literal) => {
        /// Housing-aware sibling (ADR 0074 composition): the fixed-W arm
        /// stacked with the household's selected owned homes, so it can run
        /// plans that declare a home-purchase goal. Empty selection ⇒
        /// byte-identical to the bare fixed-W arm.
        pub struct $name(pub WithHousingPlan<TpawSpendFixedAlloc>);

        impl_strategy_newtype!($name, WithHousingPlan<TpawSpendFixedAlloc>);

        impl $name {
            pub fn horizon_months(&self) -> usize {
                self.0.base().horizon_months()
            }
        }

        impl OptimizableStrategy for $name {
            type Params = FixedAllocWithHousingParams;

            fn parameter_space() -> ParameterSpace {
                TpawStrategy::parameter_space()
            }

            fn from_params(
                params: FixedAllocWithHousingParams,
                plan: &EventLog,
                prefs: &PreferenceSnapshot,
            ) -> Result<Self, StrategyConstructionError> {
                let base = TpawStrategy::from_params(params.tpaw, plan, prefs)?;
                let fixed = TpawSpendFixedAlloc::new(base, $w, $id);
                let homes = housing_policies_from_log(plan, &params.housing)?;
                Ok(Self(WithHousingPlan::new(fixed, homes)))
            }
        }
    };
}

fixed_alloc_housing_variant!(FixedAllocE75H, 0.75, "fixed-e75-h");
fixed_alloc_housing_variant!(FixedAllocE87H, 0.87, "fixed-e87-h");
fixed_alloc_housing_variant!(FixedAllocE90H, 0.90, "fixed-e90-h");
fixed_alloc_housing_variant!(FixedAllocE100H, 1.00, "fixed-e100-h");

/// The bake-off's missing 2×2 cell: the tpawg funding rule
/// ([`FundingRule::Goals`], ADR 0085 — risky-surplus dial + priority-
/// waterfall flex) with the fixed 90/10 allocation. Same housing wrap as
/// the other `-h` arms. Isolates allocation against the CHAMPION spending
/// rule (rt22 = tpawg-with-housing), completing rt22-vs-tpawh (rule) and
/// e90-vs-tpawh (allocation) with Goals+fixed-W.
pub struct FixedAllocE90GoalsH(pub WithHousingPlan<TpawSpendFixedAlloc>);

impl_strategy_newtype!(FixedAllocE90GoalsH, WithHousingPlan<TpawSpendFixedAlloc>);

impl FixedAllocE90GoalsH {
    pub fn horizon_months(&self) -> usize {
        self.0.base().horizon_months()
    }
}

impl OptimizableStrategy for FixedAllocE90GoalsH {
    type Params = FixedAllocWithHousingParams;

    fn parameter_space() -> ParameterSpace {
        TpawStrategy::parameter_space()
    }

    fn from_params(
        params: FixedAllocWithHousingParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let base = TpawStrategy::from_params(params.tpaw, plan, prefs)?
            .with_funding_rule(FundingRule::Goals);
        let fixed = TpawSpendFixedAlloc::new(base, 0.90, "fixed-e90-goals-h");
        let homes = housing_policies_from_log(plan, &params.housing)?;
        Ok(Self(WithHousingPlan::new(fixed, homes)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_returns_use_the_declared_portfolio_with_future_income() {
        use crate::tpaw::{
            precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared},
            single_month::TpawRunParams,
        };
        use cashflow::{
            CashflowEvent, CashflowState, CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet,
        };
        use domain::{
            currency::Currency,
            id::{EventId, MemberId},
            rate::ReturnRate,
            time::TimeRange,
        };
        use events::{Actor, SamplerId, SystemActor};
        use market::MarketState;
        use rust_decimal::Decimal;
        use sim::{HouseholdSnapshot, PortfolioState, Strategy, TaxState, view::SimView};

        let turns = test_support::monthly_turns((2026, 1), 24);
        let actor = Actor::System(SystemActor::Sampler(SamplerId("fixed-return-test".into())));
        let mut log = EventLog::in_memory();
        let member = MemberId::new();
        for (m, &at) in turns.iter().enumerate() {
            let event = CashflowEvent::IncomeObserved {
                id: format!("salary-{m}").into(),
                category: "salary".into(),
                member,
                amount: Currency::new(Decimal::from(1000)),
                at: at.date(),
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: TaxFacet::TaxFree,
                    social_insurance: cashflow::SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            };
            log.append(cashflow::codec::encode(
                &event,
                EventId::new(),
                at,
                at,
                actor.clone(),
            ))
            .unwrap();
        }
        let mut market = MarketState::empty();
        for (symbol, rate) in [
            ("SYNTH_STOCKS", Decimal::new(10, 2)),
            ("SYNTH_BONDS", Decimal::ZERO),
        ] {
            let event = market::events::MarketEvent::ReturnsObserved {
                symbol: domain::symbol::Symbol::new(symbol),
                return_: ReturnRate::new(rate),
            };
            market.fold(&market::codec::encode(
                &event,
                EventId::new(),
                turns[0],
                turns[0],
                actor.clone(),
            ));
        }
        let base = TpawStrategy::new(
            StrategyId("test".into()),
            24,
            turns[0],
            TpawRunParams {
                withdrawal_start_month: 0,
                discretionary_spending_ceiling: Some(0.),
                discretionary_spending_floor: None,
                funding_rule: FundingRule::Goals,
            },
            TpawPrecomputeShared {
                annual_empirical_log_variance_stocks: 0.04,
                time_preference: 0.,
                annual_additional_spending_tilt: 0.,
                bequest_gamma: 2.,
                legacy_target: 0.,
            },
            TpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1. / 12.) - 1.,
                expected_monthly_bonds: 1.02_f32.powf(1. / 12.) - 1.,
                expected_annual_stocks: 0.05,
                expected_annual_bonds: 0.02,
            },
            vec![1000.; 24],
            vec![0.; 24],
            vec![0.; 24],
            vec![2.; 24],
        );
        let strategy = TpawSpendFixedAlloc::new(base, 0.8, "test-fixed");
        let portfolio = PortfolioState::new(10000., 0.8);
        let cf = CashflowState::from_log(&log);
        let prefs = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let horizon = TimeRange::new(turns[0], 24);
        let view = SimView::new(
            &log, &portfolio, &market, &cf, &prefs, &household, &tax, &horizon,
        );
        let state = strategy.init_path(&view, 0);
        let actions = strategy.act(&view, &state, turns[0], 0);
        let after = strategy.fold_portfolio(portfolio.clone(), &state, &actions, &view, turns[0]);
        let expected = 11000. * (1. + 0.8_f32 as f64 * 0.1_f32 as f64);
        assert!(
            (after.total_balance() - expected).abs() < 1e-6,
            "declared fixed allocation must determine returns: {} vs {expected}",
            after.total_balance()
        );
    }

    /// The fixed arms expose exactly TPAW's parameter space — W is a variant
    /// constant, never a search dim.
    #[test]
    fn parameter_space_is_exactly_tpaw() {
        assert_eq!(
            FixedAllocE90::parameter_space().dims.len(),
            TpawStrategy::parameter_space().dims.len()
        );
    }
}
