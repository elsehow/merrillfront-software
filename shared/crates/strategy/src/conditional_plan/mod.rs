//! Conditional Plan policy shared by preview and detailed accounting adapters.
//! Forecast selection and spending are decisions; market sampling, taxes and
//! account eligibility belong to the evaluator. No personal-life probabilities.
use crate::tpaw::{
    precompute::{
        TpawByMfn, TpawPerMonthEntry, TpawPrecomputeRunInputs, TpawPrecomputeShared,
        precompute_tpaw_for_run,
    },
    single_month::{
        FundingRule, TpawExpectedRunData, TpawRunParams, compute_tpaw_expected_run_data,
        expected_month_data, single_month_with_savings_allocation,
    },
    spending_policy::spending_decision,
};
use crate::withdrawal::result::SingleMonthOutcomePublic;

pub mod detailed;
pub mod housing;
pub mod native;
pub mod native_housing;
mod native_residence;
pub mod reference;
pub mod schedule;
pub mod tax_budget;

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Forecast {
    pub income: Vec<f64>,
    pub essential: Vec<f64>,
    pub flexible: Vec<f64>,
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Assumptions {
    pub gamma: f32,
    pub stock_monthly: f64,
    pub bond_monthly: f64,
    pub stock_annual_log_variance: f64,
}

#[derive(Debug, thiserror::Error)]
#[error("invalid conditional Plan policy: {0}")]
pub struct PolicyError(pub &'static str);

pub fn params() -> TpawRunParams {
    TpawRunParams {
        withdrawal_start_month: 0,
        discretionary_spending_ceiling: None,
        discretionary_spending_floor: None,
        funding_rule: FundingRule::Dial,
    }
}

/// Current observed cashflow budget, in real USD. This is consumption and
/// actual cash income, not a forecast tax reserve or a housing capital transfer.
#[derive(Clone, Copy, Debug)]
pub struct CurrentBudget {
    pub income: f64,
    pub essential: f64,
    pub flexible: f64,
}
impl CurrentBudget {
    pub fn validate(&self) -> Result<(), PolicyError> {
        if [self.income, self.essential, self.flexible]
            .iter()
            .any(|v| !v.is_finite() || *v < 0.0)
        {
            return Err(PolicyError("invalid observed cashflow budget"));
        }
        Ok(())
    }
}

/// Prepared once per source forecast. A different path's realized wealth must
/// never reset the expected-wealth anchor after opening trades or at a fork.
#[derive(Clone)]
pub struct ForecastPolicy {
    forecast: Forecast,
    pre: Vec<TpawPerMonthEntry>,
    expected: Vec<TpawExpectedRunData>,
    assumptions: Assumptions,
}

/// Deterministic opening decision under the declared scheduled forecast.
/// This describes policy preparation, not simulated outcomes or the reference
/// captured by native household accounting. It has no recommendation authority.
#[derive(Clone, Copy, Debug, PartialEq, serde::Serialize)]
pub struct OpeningBudget {
    pub equity_fraction: f64,
    pub extra_monthly_usd: f64,
    pub scheduled_targets_funded: bool,
}
impl ForecastPolicy {
    pub fn forecast(&self) -> &Forecast {
        &self.forecast
    }

    pub fn opening_budget(&self, wealth: f64) -> OpeningBudget {
        let now = self.step(0, wealth, 0.0, 0.0, false).month_result;
        let flexible = now.withdrawals_flexible + now.withdrawals_discretionary;
        OpeningBudget {
            equity_fraction: now.after_withdrawals_allocation_savings_portfolio as f64,
            extra_monthly_usd: (flexible - self.forecast.flexible[0]).max(0.0),
            scheduled_targets_funded: now.withdrawals_essential + 1e-6
                >= self.forecast.essential[0]
                && flexible + 1e-6 >= self.forecast.flexible[0],
        }
    }

    pub fn new(forecast: Forecast, wealth: f64, a: Assumptions) -> Result<Self, PolicyError> {
        Self::prepare(forecast, wealth, a, None)
    }

    fn prepare(
        forecast: Forecast,
        wealth: f64,
        a: Assumptions,
        anchor: Option<&[TpawExpectedRunData]>,
    ) -> Result<Self, PolicyError> {
        let n = forecast.income.len();
        if n == 0
            || forecast.essential.len() != n
            || forecast.flexible.len() != n
            || !wealth.is_finite()
            || wealth < 0.0
            || !forecast.income.iter().all(|v| v.is_finite())
            || !forecast
                .essential
                .iter()
                .chain(&forecast.flexible)
                .all(|v| v.is_finite() && *v >= 0.0)
            || !a.gamma.is_finite()
            || a.gamma <= 0.0
            || !a.stock_monthly.is_finite()
            || a.stock_monthly <= -1.0
            || !a.bond_monthly.is_finite()
            || a.bond_monthly <= -1.0
            || !a.stock_annual_log_variance.is_finite()
            || a.stock_annual_log_variance <= 0.0
        {
            return Err(PolicyError("forecast, wealth or return assumptions"));
        }
        let shared = TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: a.stock_annual_log_variance as f32,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: a.gamma,
            legacy_target: 0.0,
        };
        let ri = TpawPrecomputeRunInputs {
            expected_monthly_stocks: a.stock_monthly as f32,
            expected_monthly_bonds: a.bond_monthly as f32,
            expected_annual_stocks: ((1.0 + a.stock_monthly).powi(12) - 1.0) as f32,
            expected_annual_bonds: ((1.0 + a.bond_monthly).powi(12) - 1.0) as f32,
        };
        let pp = (0..n)
            .map(|m| TpawByMfn {
                income: forecast.income[m],
                essential_expense: forecast.essential[m],
                flexible_expense: forecast.flexible[m],
                consumption_gamma: a.gamma,
            })
            .collect::<Vec<_>>();
        let pre = precompute_tpaw_for_run(&shared, &ri, &pp);
        let expected = anchor.map_or_else(
            || {
                compute_tpaw_expected_run_data(
                    &params(),
                    wealth,
                    &forecast.income,
                    &forecast.essential,
                    &forecast.flexible,
                    a.stock_monthly as f32,
                    a.bond_monthly as f32,
                    &pre,
                    None,
                    None,
                )
                .expected_data
            },
            |expected| expected.to_vec(),
        );
        Ok(Self {
            forecast,
            pre,
            expected,
            assumptions: a,
        })
    }

    /// Recompute the decision forecast following an observed change, without
    /// moving the original expected-wealth anchor. The caller owns observation
    /// and personal-choice visibility; a future sampled world is not a forecast.
    pub fn revised(&self, forecast: Forecast) -> Result<Self, PolicyError> {
        if forecast.income.len() != self.forecast.income.len() {
            return Err(PolicyError("forecast revision changes the policy horizon"));
        }
        Self::prepare(forecast, 0.0, self.assumptions, Some(&self.expected))
    }

    pub fn step(
        &self,
        m: usize,
        balance: f64,
        stock: f32,
        bond: f32,
        planned: bool,
    ) -> SingleMonthOutcomePublic {
        let f = &self.forecast;
        self.step_observed(
            m,
            balance,
            stock,
            bond,
            planned,
            CurrentBudget {
                income: f.income[m],
                essential: f.essential[m],
                flexible: f.flexible[m],
            },
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn step_observed(
        &self,
        m: usize,
        balance: f64,
        stock: f32,
        bond: f32,
        planned: bool,
        budget: CurrentBudget,
    ) -> SingleMonthOutcomePublic {
        self.step_with_reference(
            m,
            balance,
            stock,
            bond,
            planned,
            budget,
            None,
            &self.expected[m],
        )
    }

    /// Reference built by the declared source/allocation schedule, rather than
    /// by independently restarting each future source from opening wealth.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn step_with_reference(
        &self,
        m: usize,
        balance: f64,
        stock: f32,
        bond: f32,
        planned: bool,
        budget: CurrentBudget,
        held: Option<f32>,
        reference: &TpawExpectedRunData,
    ) -> SingleMonthOutcomePublic {
        spending_decision(planned, budget.flexible, &params(), |params| {
            single_month_with_savings_allocation(
                m,
                balance,
                params,
                budget.income,
                budget.essential,
                budget.flexible,
                stock,
                bond,
                &self.pre[m],
                false,
                Some(reference),
                None,
                None,
                None,
                held,
            )
        })
    }
    pub(super) fn opening_wealth(&self) -> f64 {
        self.expected[0].financial_wealth_starting
    }

    pub(super) fn reference_data(
        &self,
        month: usize,
        balance: f64,
        budget: CurrentBudget,
    ) -> TpawExpectedRunData {
        expected_month_data(
            balance,
            budget.income,
            budget.essential,
            budget.flexible,
            &self.pre[month],
            params().funding_rule,
        )
    }

    /// A deterministic reference step under the declared return assumptions.
    /// This supplies the spending dial's baseline, not a Monte Carlo estimate
    /// of expected outcomes or a second accounting engine.
    pub(super) fn reference_step(
        &self,
        m: usize,
        balance: f64,
        held: Option<f32>,
        planned: bool,
    ) -> (TpawExpectedRunData, SingleMonthOutcomePublic) {
        let f = &self.forecast;
        let reference = self.reference_data(
            m,
            balance,
            CurrentBudget {
                income: f.income[m],
                essential: f.essential[m],
                flexible: f.flexible[m],
            },
        );
        let outcome = spending_decision(planned, f.flexible[m], &params(), |params| {
            single_month_with_savings_allocation(
                m,
                balance,
                params,
                f.income[m],
                f.essential[m],
                f.flexible[m],
                self.assumptions.stock_monthly as f32,
                self.assumptions.bond_monthly as f32,
                &self.pre[m],
                true,
                None,
                None,
                None,
                None,
                held,
            )
        });
        (reference, outcome)
    }
}

/// Exclusive fork boundary: the new forecast acts ON its decision month.
pub fn active_segment<T>(
    segments: &[T],
    month: usize,
    until: impl Fn(&T) -> usize,
) -> Option<usize> {
    segments.iter().position(|s| month < until(s))
}
