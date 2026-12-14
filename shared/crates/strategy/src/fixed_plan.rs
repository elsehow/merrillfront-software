//! Fixed allocation and current-month planned consumption for capacity studies.
//!
//! No future income, expense PV, expected-wealth anchor or resolved branch feeds
//! the decision. The outer study searches spending amounts by adding actual
//! expense streams to frozen plans. Existing production policies are unchanged.

use std::collections::BTreeMap;

use domain::currency::{Currency, USD};
use domain::time::Timestamp;
use events::{EventLog, StrategyId};
use preference::PreferenceSnapshot;
use sim::action::{Action, ActionKind, AllocationDecision, WithdrawalDecision};
use sim::horizon::horizon_from_log;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};
use sim::strategy::{Strategy, StrategySeams};
use sim::{PortfolioState, StrategyView};

use crate::housing::{HousingSelection, WithHousingPlan, housing_policies_from_log};

#[derive(Clone, Copy, Debug)]
struct StockFraction(f32);

#[derive(Clone, Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FixedPlanParams {
    pub stock_fraction: f32,
    #[serde(default)]
    pub housing: HousingSelection,
}

pub struct FixedPlan {
    stock_fraction: StockFraction,
    start_at: Timestamp,
    horizon_months: usize,
}

impl FixedPlan {
    fn current<V: StrategyView>(&self, view: &V, t: Timestamp) -> (f64, f64, f64) {
        let m = crate::withdrawal::month_offset(self.start_at, t, self.horizon_months);
        let window = crate::withdrawal::single_month_window_at(self.start_at, m);
        let (mut income, mut essential, mut flexible) = ([0.0], [0.0], [0.0]);
        view.cashflow().income_essential_flex_by_mfn(
            window,
            &mut income,
            &mut essential,
            &mut flexible,
        );
        (income[0], essential[0], flexible[0])
    }

    fn consume(
        &self,
        portfolio: &PortfolioState,
        (income, essential, flexible): (f64, f64, f64),
    ) -> Action {
        let resources = (portfolio.total_balance() + income).max(0.0);
        let essential = essential.max(0.0).min(resources);
        let flexible = flexible.max(0.0).min((resources - essential).max(0.0));
        let essential = Currency::<USD>::from_f64_retain(essential);
        let flexible = Currency::<USD>::from_f64_retain(flexible);
        let attribution =
            sim::account_routing::proportional_by_balance(portfolio, essential + flexible);
        Action::Withdrawal(
            WithdrawalDecision::new(essential, flexible, Currency::zero(), attribution)
                .with_income_offset(Currency::from_f64_retain(income.max(0.0))),
        )
    }
}

// This policy has no future-wealth anchor or spending dial to inject into.
impl StrategySeams for FixedPlan {}

impl Strategy for FixedPlan {
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("fixed-plan-h".into())
    }
    fn emits(&self) -> &[ActionKind] {
        &[ActionKind::Withdrawal, ActionKind::Allocation]
    }
    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(&self, view: &V, _state: &(), t: Timestamp, _seed: u64) -> Vec<Action> {
        vec![
            self.consume(view.portfolio().state(), self.current(view, t)),
            Action::Allocation(AllocationDecision {
                stock_fraction: self.stock_fraction.0,
                per_account: BTreeMap::new(),
            }),
        ]
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &(),
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let income = self.current(view, t).0;
        sim::consumption_accounting::fold_consumption(prior, actions, view, t, income)
    }
}

/// Housing remains the existing, explicit configured-policy overlay.
pub struct FixedPlanH(pub WithHousingPlan<FixedPlan>);
impl StrategySeams for FixedPlanH {}
impl Strategy for FixedPlanH {
    type PathState = <WithHousingPlan<FixedPlan> as Strategy>::PathState;
    fn id(&self) -> StrategyId {
        self.0.id()
    }
    fn emits(&self) -> &[ActionKind] {
        self.0.emits()
    }
    fn init_path<V: StrategyView>(&self, view: &V, seed: u64) -> Self::PathState {
        self.0.init_path(view, seed)
    }
    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        let mut actions = self.0.act(view, state, t, seed);
        let changed = actions.iter().any(|a| {
            matches!(
                a,
                Action::RegisterCashflowStream(_)
                    | Action::ModifyCashflowStream { .. }
                    | Action::StopCashflowStream { .. }
                    | Action::Trade(_)
            )
        });
        if changed {
            let budget = view.preview_housing_cashflow(&actions, t);
            let mut after_purchase = view.portfolio().state().clone();
            for action in &actions {
                if let Action::Trade(trade) = action
                    && let Some(sale) = after_purchase.pre_fold_sale_plan(trade, t.date())
                {
                    after_purchase.apply_pre_fold_sale_debit(
                        &sale.account,
                        sale.asset_class,
                        sale.proceeds,
                    );
                }
            }
            if view.portfolio().state().housing().is_none() {
                use rust_decimal::prelude::ToPrimitive;
                let fx = view
                    .portfolio()
                    .state()
                    .cad_to_usd()
                    .map(|r| r.rate().to_f64().expect("finite FX"))
                    .unwrap_or(1.0);
                for action in &actions {
                    if let Action::SetHousingPosition {
                        home_value,
                        mortgage_balance,
                    } = action
                    {
                        let down = (home_value.to_f64_lossy() - mortgage_balance.to_f64_lossy())
                            .max(0.0)
                            * fx;
                        let reserved =
                            view.portfolio().balance_f64() - after_purchase.total_balance();
                        assert!(
                            reserved + 0.01 >= down,
                            "home equity was created without a fully funded down payment"
                        );
                    }
                }
            }
            // Decide consumption after reserving the down payment and after
            // the actual rent/mortgage change, before tax attribution. The
            // component is never acted twice (housing state uses interior mutability).
            let withdrawal = self.0.base().consume(&after_purchase, budget);
            *actions
                .iter_mut()
                .find(|a| matches!(a, Action::Withdrawal(_)))
                .unwrap() = withdrawal;
        }
        actions
    }
    fn events_bring<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        self.0.events_bring(view, state, t, seed)
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        state: &Self::PathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        self.0.fold_portfolio(prior, state, actions, view, t)
    }
}

impl OptimizableStrategy for FixedPlanH {
    type Params = FixedPlanParams;
    fn parameter_space() -> ParameterSpace {
        ParameterSpace::new(vec![])
    }
    fn from_params(
        params: Self::Params,
        plan: &EventLog,
        _prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        if !params.stock_fraction.is_finite() || !(0.0..=1.0).contains(&params.stock_fraction) {
            return Err(StrategyConstructionError::BuildFailed(
                "stock_fraction must be finite and between zero and one".into(),
            ));
        }
        let horizon = horizon_from_log(plan);
        let base = FixedPlan {
            stock_fraction: StockFraction(params.stock_fraction),
            start_at: horizon.start_at,
            horizon_months: horizon.len_months as usize,
        };
        Ok(Self(WithHousingPlan::new(
            base,
            housing_policies_from_log(plan, &params.housing)?,
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::housing::mortgage::RateConvention;
    use crate::housing::{HomePurchase, HousingPhase, HousingPolicy};
    use domain::currency::CAD;
    use domain::id::{HouseholdId, MemberId};
    use domain::sex::Sex;
    use domain::symbol::Symbol;
    use testkit::{
        MonthlyExpense, append_birthed, append_founded, append_recurring_expense,
        essential_usd_facets, ingest_actor, ts, ymd,
    };

    #[test]
    fn tax_sequencer_cannot_spend_a_down_payment_again_from_the_same_account() {
        let mut log = EventLog::in_memory();
        let member = MemberId::new();
        let actor = ingest_actor();
        append_founded(&mut log, HouseholdId::new(), member, ts(2026, 1), &actor);
        append_birthed(
            &mut log,
            member,
            ymd((1971, 1, 1)),
            Sex::Male,
            ts(2026, 1),
            &actor,
        );
        append_recurring_expense(
            &mut log,
            MonthlyExpense {
                payer: member,
                amount: 30000,
                category: "essential",
                start: ts(2026, 1).date(),
                end: None,
                facets: essential_usd_facets(),
            },
            ts(2026, 1),
            &actor,
        );
        let mut ids = [domain::id::AccountId::new(), domain::id::AccountId::new()];
        ids.sort();
        // Both accounts hold the same index, with 600 and 500 shares.
        let price = rust_decimal::Decimal::from(portfolio::units::SYNTHETIC_SHARE_PRICE);
        let holdings = portfolio::Holdings {
            per_account: ids
                .into_iter()
                .zip([60000.0, 50000.0])
                .map(|(id, balance)| {
                    (
                        id,
                        portfolio::AccountHoldings {
                            cash: Currency::zero(),
                            lots: vec![portfolio::Lot {
                                id: domain::id::LotId::new(),
                                symbol: Symbol::new("SYNTH_STOCKS"),
                                quantity: domain::quantity::Quantity::new(
                                    Currency::<domain::currency::USD>::from_f64_retain(balance)
                                        .amount()
                                        / price,
                                ),
                                us_basis: Currency::from_f64_retain(balance),
                                ca_cost: Currency::new(
                                    Currency::<domain::currency::USD>::from_f64_retain(balance)
                                        .amount()
                                        / domain::currency::REFERENCE_CAD_USD,
                                ),
                                market_unit_price: Currency::new(price),
                                acquired_at: ts(2020, 1).date(),
                                purchased_at: None,
                            }],
                        },
                    )
                })
                .collect(),
        };
        let initial = PortfolioState::from_holdings(&holdings);
        let purchase = HomePurchase {
            phase: HousingPhase::new("family"),
            rung: 1,
            purchase_month_offset: 0,
            sale_month_offset: None,
            selling_cost_fraction: 0.05,
            price: Currency::<CAD>::from_f64_retain(100000.0),
            down_payment_fraction: 0.5,
            amortization_months: 120,
            term_months: 12,
            rate_convention: RateConvention::CanadianFixed,
            rate_spread_annual: 0.015,
            imputed_rent_monthly: Currency::from_f64_retain(3000.0),
            carrying_cost_monthly: Currency::from_f64_retain(500.0),
            transaction_cost_fraction: 0.0,
            purchase_window: None,
        };
        let policy = FixedPlanH(WithHousingPlan::new(
            FixedPlan {
                stock_fraction: StockFraction(0.6),
                start_at: ts(2026, 1),
                horizon_months: 1,
            },
            vec![HousingPolicy::new(purchase, ts(2026, 1), 1, vec![member])],
        ));
        let account_types = initial
            .accounts()
            .map(|(id, a)| (*id, a.account_type))
            .collect::<BTreeMap<_, _>>();
        let mut rewriter = tax_optimize::SequencerRewriter::new(
            tax_optimize::sequencing::TaxAwareSequencer::new(account_types.clone()),
            account_types,
        )
        .with_trade_reservations();
        let runner = sim::MCRunner::with_strategy_and_portfolio(
            testkit::block1_sampler(
                testkit::flat_series(0.0, 0.0, 0.0, 0.0),
                ts(2026, 1),
                "fixed-plan-reservations",
            ),
            policy,
            test_support::monthly_turns((2026, 1), 1),
            initial,
        );
        let result = runner
            .run_path_with_rewriter(&log, 42, &mut rewriter)
            .unwrap();
        assert!(
            (result.portfolio_state.total_balance() - 30000.0).abs() < 0.01,
            "ending balance {}",
            result.portfolio_state.total_balance()
        );
        assert_eq!(
            result.portfolio_state.account(&ids[0]).unwrap().balance(),
            0.0
        );
    }

    #[test]
    fn housing_purchase_and_renewal_consume_the_actual_current_budget() {
        let mut log = EventLog::in_memory();
        let member = MemberId::new();
        let actor = ingest_actor();
        append_founded(&mut log, HouseholdId::new(), member, ts(2026, 1), &actor);
        append_birthed(
            &mut log,
            member,
            ymd((1971, 1, 1)),
            Sex::Male,
            ts(2026, 1),
            &actor,
        );
        append_recurring_expense(
            &mut log,
            MonthlyExpense {
                payer: member,
                amount: 3000,
                category: "housing_family",
                start: ts(2026, 1).date(),
                end: None,
                facets: essential_usd_facets(),
            },
            ts(2026, 1),
            &actor,
        );
        let purchase = HomePurchase {
            phase: HousingPhase::new("family"),
            rung: 1,
            purchase_month_offset: 12,
            sale_month_offset: None,
            selling_cost_fraction: 0.05,
            price: Currency::<CAD>::from_f64_retain(100000.0),
            down_payment_fraction: 0.5,
            amortization_months: 120,
            term_months: 12,
            rate_convention: RateConvention::CanadianFixed,
            rate_spread_annual: 0.015,
            imputed_rent_monthly: Currency::from_f64_retain(3000.0),
            carrying_cost_monthly: Currency::from_f64_retain(500.0),
            transaction_cost_fraction: 0.0,
            purchase_window: None,
        };
        let policy = FixedPlanH(WithHousingPlan::new(
            FixedPlan {
                stock_fraction: StockFraction(0.6),
                start_at: ts(2026, 1),
                horizon_months: 36,
            },
            vec![HousingPolicy::new(purchase, ts(2026, 1), 36, vec![member])],
        ));
        let initial = PortfolioState::new(200000.0, 0.6);
        let account_types = initial
            .accounts()
            .map(|(id, a)| (*id, a.account_type))
            .collect::<BTreeMap<_, _>>();
        let mut rewriter = tax_optimize::SequencerRewriter::new(
            tax_optimize::sequencing::TaxAwareSequencer::new(account_types.clone()),
            account_types,
        )
        .with_trade_reservations();
        let runner = sim::MCRunner::with_strategy_and_portfolio(
            testkit::block1_sampler(
                testkit::flat_series(0.0, 0.0, 0.0, 0.0),
                ts(2026, 1),
                "fixed-plan-housing",
            ),
            policy,
            test_support::monthly_turns((2026, 1), 36),
            initial,
        );
        let result = runner
            .run_path_with_rewriter(&log, 42, &mut rewriter)
            .unwrap();
        assert!(result.portfolio_state.housing().is_some());
        let cf = cashflow::CashflowState::from_log(&result.log);
        let targets = cashflow::view::CashflowView::new(&cf).essential_per_month(
            cashflow::MfnWindow::from_origin(
                cashflow::schedule::YearMonth::new(2026, 1).unwrap(),
                36,
            ),
        );
        let mut checked = 0;
        for env in result
            .log
            .iter()
            .filter(|e| e.variant == "Action::Withdrawal")
        {
            if let Ok(Action::Withdrawal(w)) = sim::action::codec::decode(env) {
                checked += 1;
                let month = crate::withdrawal::month_offset(ts(2026, 1), env.occurred_at, 36);
                assert!(
                    (w.essential.to_f64_lossy() - targets[month]).abs() < 0.01,
                    "month {month}: promised spend differs from current housing bill"
                );
                // Existing registration convention: payments start one month
                // after purchase; the preview must retain that exact timing.
                if month >= 13 {
                    assert_eq!(
                        w.income_offset.to_f64_lossy(),
                        3000.0,
                        "income at month {month}"
                    );
                }
            }
        }
        assert_eq!(checked, 36);
        // At least the actual down payment was removed; a funded home isn't free.
        assert!(result.portfolio_state.total_balance() < 114000.0);
    }
}
