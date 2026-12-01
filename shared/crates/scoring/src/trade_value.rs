//! Fine-grained household resource objective for fixed-policy opening trades.
//!
//! This is an explicit preference extension: discounted spending and the
//! post-tax estate are substitutable real-dollar resources, with existing CRRA
//! curvature applied across lifetimes. It is NOT a present cash compensation
//! estimate, a tax saving, or utility of the change alone. Native goals remain
//! guardrails. Owner continuations require native funded housing/service receipts.
use anyhow::{Context, Result, ensure};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha8Rng;
use serde::{Deserialize, Serialize};
use sim::view::SimView;

pub const FRAMEWORK: &str = "household-resource-ce-v1";

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Observation {
    pub resources_usd: f64,
    #[serde(default)]
    pub opening_budget: Option<crate::spending_budget::OpeningBudget>,
    /// Absent in older retained exports, never inferred from terminal wealth.
    #[serde(default)]
    pub spending_pv_usd: Option<f64>,
    #[serde(default)]
    pub estate_pv_usd: Option<f64>,
    #[serde(default)]
    pub details: Details,
    pub essential_shortfall_usd: f64,
    pub lifespan_months: u32,
    pub goal_funded_usd: Vec<f64>,
    pub goal_scores: Vec<f64>,
    /// Occupied monthly housing characteristics, independent of old grade scores.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub housing_periods: Option<Vec<crate::goal_utility::housing::Period>>,
    /// Native annual funding, with explicit units and overlapping-credit flags.
    /// Unlike the legacy vector name `goal_funded_usd`, this never labels a
    /// housing-state score input as money or independent household consumption.
    #[serde(default)]
    pub goal_funding_by_year: Option<Vec<GoalFundingSeries>>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct GoalFundingSeries {
    pub goal: String,
    pub unit: GoalFundingUnit,
    pub overlapping_credit: bool,
    pub years: Vec<crate::GoalYearFunding>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum GoalFundingUnit {
    RealUsd,
    /// State/rental-grade scoring units, never additive dollar spending.
    HousingOutcome,
}

impl Observation {
    pub fn with_housing_quality(
        mut self,
        view: &SimView<'_>,
        catalogue: Option<&[crate::goal_utility::housing::Choice]>,
    ) -> Self {
        self.housing_periods = crate::housing_path::utility_periods(view, catalogue);
        self
    }

    pub fn with_goal_years(
        mut self,
        goals: &[crate::GoalPlan],
        years: Vec<Vec<crate::GoalYearFunding>>,
    ) -> Self {
        assert_eq!(goals.len(), years.len());
        assert_eq!(goals.len(), self.goal_funded_usd.len());
        self.goal_funding_by_year = Some(
            goals
                .iter()
                .zip(years)
                .map(|(goal, years)| GoalFundingSeries {
                    goal: goal.goal.id.as_str().to_owned(),
                    unit: if goal.own_and_hold.is_some() || goal.grade_own.is_some() {
                        GoalFundingUnit::HousingOutcome
                    } else {
                        GoalFundingUnit::RealUsd
                    },
                    overlapping_credit: goal.rent_grade.is_some()
                        || goal.own_and_hold.is_some()
                        || goal.grade_own.is_some(),
                    years,
                })
                .collect(),
        );
        self
    }
}

#[derive(Clone, Debug, Default, Deserialize, Serialize)]
pub struct Details {
    pub spending_periods: Option<Vec<SpendingPeriod>>,
    /// Missing payment timing is not synthesized from annual goal aggregates.
    pub goal_periods: Option<serde_json::Value>,
    /// Complete monthly inputs to the native essential-shortfall score.
    pub essential_periods: Option<Vec<crate::score::EssentialPeriod>>,
    /// Monthly assessments/payments/refunds remain an explicit reporting gap.
    pub tax_periods: Option<serde_json::Value>,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SpendingPeriod {
    pub month: usize,
    pub realized_usd: f64,
}

/// Withdrawals are realized consumption/gifts, not gross portfolio sales.
/// Taxes and trading costs already reduce these outcomes in the native engine.
/// The estate is post-terminal-tax; no separate tax benefit is added here.
pub fn observe(
    view: &SimView<'_>,
    rho: f64,
    dollars: &[(f64, f64)],
    goals: &[f64],
) -> Result<Observation> {
    ensure!(
        !view
            .log()
            .iter()
            .any(|e| e.variant == "Action::SetHousingPosition"),
        "legacy housing positions lack funded housing/service receipts"
    );
    let (score, essential_periods) = crate::score::score_path_with_essentials(view);
    let spent = view.collect_withdrawals_by_month();
    let mut housing = vec![None; spent.len()];
    for env in view
        .log()
        .iter()
        .filter(|e| e.variant == sim::housing_accounting::VARIANT)
    {
        ensure!(
            env.occurred_at >= view.horizon().start_at,
            "housing receipt predates the path"
        );
        let m = env.occurred_at.months_since(view.horizon().start_at) as usize;
        ensure!(
            m < housing.len() && housing[m].is_none(),
            "duplicate or out-of-range housing receipt"
        );
        housing[m] = Some(sim::housing_accounting::decode(env)?);
    }
    ensure!(
        view.portfolio().state().housing().is_none() || housing.iter().any(Option::is_some),
        "owned home lacks native housing cash accounting"
    );
    let spending = resource_spending(&spent, &housing)?;
    ensure!(
        rho.is_finite() && rho >= 0.,
        "invalid resource discount rate"
    );
    let cap = (score.lifespan_months as usize).min(spending.len());
    let spending_pv_usd = discounted_resources(&spending[..cap], 0., score.lifespan_months, rho);
    let estate_pv_usd = score.terminal_wealth * (-rho * score.lifespan_months as f64 / 12.).exp();
    let resources_usd = spending_pv_usd + estate_pv_usd;
    let complete =
        cap == score.lifespan_months as usize && spent[..cap].iter().all(Option::is_some);
    Ok(Observation {
        resources_usd,
        opening_budget: crate::spending_budget::observe(
            view,
            score.lifespan_months,
            spent.first().and_then(Option::as_ref),
            housing.first().and_then(Option::as_ref),
        ),
        spending_pv_usd: complete.then_some(spending_pv_usd),
        estate_pv_usd: Some(estate_pv_usd),
        details: Details {
            essential_periods: complete.then_some(essential_periods),
            spending_periods: complete.then(|| {
                spending[..cap]
                    .iter()
                    .enumerate()
                    .map(|(month, &realized_usd)| SpendingPeriod {
                        month,
                        realized_usd,
                    })
                    .collect()
            }),
            ..Details::default()
        },
        essential_shortfall_usd: score.essential_shortfall,
        lifespan_months: score.lifespan_months,
        goal_funded_usd: dollars.iter().map(|d| d.0).collect(),
        goal_scores: goals.to_vec(),
        housing_periods: None,
        goal_funding_by_year: None,
    })
}

/// Owner cash costs are funded in the essential withdrawal, but delivered
/// shelter is valued at comparable rent. An outstanding house/loan requires a
/// receipt every funded month; legacy scheduled balances cannot fill gaps.
fn resource_spending(
    spent: &[Option<sim::action::WithdrawalDecision>],
    housing: &[Option<sim::housing_accounting::HousingReceipt>],
) -> Result<Vec<f64>> {
    ensure!(
        spent.len() == housing.len(),
        "different housing/spending horizons"
    );
    let mut outstanding = false;
    spent
        .iter()
        .zip(housing)
        .map(|(w, h)| match (w, h) {
            (Some(w), Some(h)) => {
                let value = h
                    .consumption_usd(w)
                    .context("housing costs exceed funded spending")?;
                outstanding = h.home_value_cad > 0.0
                    || h.mortgage_balance_cad > 0.0
                    || h.unpaid_costs_cad > 0.0;
                Ok(value)
            }
            (Some(w), None) => {
                ensure!(!outstanding, "missing monthly housing/service receipt");
                Ok(w.total().to_f64_lossy())
            }
            (None, Some(_)) => anyhow::bail!("housing receipt lacks an account withdrawal"),
            (None, None) => Ok(0.0),
        })
        .collect()
}

pub fn discounted_resources(spending: &[f64], estate: f64, months: u32, rho: f64) -> f64 {
    spending
        .iter()
        .enumerate()
        .map(|(m, x)| x * (-rho * m as f64 / 12.0).exp())
        .sum::<f64>()
        + estate * (-rho * months as f64 / 12.0).exp()
}

fn ce(values: &[f64], gamma: f64) -> f64 {
    // Existing CRRA utility, normalized by a common dollar unit for numerics.
    let unit = 1_000_000.0;
    let mean = values
        .iter()
        .map(|x| crate::crra_utility(x / unit, gamma))
        .sum::<f64>()
        / values.len() as f64;
    unit * if (gamma - 1.0).abs() < 1e-12 {
        mean.exp()
    } else {
        ((1.0 - gamma) * mean).powf(1.0 / (1.0 - gamma))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Comparison {
    pub framework: String,
    pub delta_ce_usd: f64,
    pub interval_low_usd: f64,
    pub interval_high_usd: f64,
    pub guardrails_passed: bool,
    pub supported_improvement: bool,
    pub interval_method: String,
    pub paths: usize,
    pub family_size: usize,
}

/// Paired bootstrap of the CE difference. Approximate sampling evidence, not
/// a distribution-free certificate or protection against model error.
/// A fixed family is screened once; promotion uses independent holdout paths.
pub fn compare(
    reference: &[Observation],
    candidate: &[Observation],
    gamma: f64,
    family: usize,
) -> Result<Comparison> {
    ensure!(
        reference.len() == candidate.len() && reference.len() >= 2,
        "resource observations must be paired"
    );
    ensure!(
        gamma.is_finite() && gamma >= 0.0 && family > 0 && family <= 64,
        "invalid objective settings"
    );
    let n = reference.len();
    for o in reference.iter().chain(candidate) {
        ensure!(
            o.resources_usd.is_finite()
                && o.resources_usd > 0.0
                && o.essential_shortfall_usd.is_finite()
                && o.essential_shortfall_usd >= 0.0
                && o.goal_funded_usd.iter().all(|x| x.is_finite() && *x >= 0.0)
                && o.goal_scores.len() == reference[0].goal_scores.len()
                && o.goal_funded_usd.len() == reference[0].goal_scores.len()
                && !o.goal_scores.is_empty()
                && o.goal_scores
                    .iter()
                    .all(|x| x.is_finite() && (0.0..=1.0).contains(x)),
            "invalid native resource observation"
        );
    }
    ensure!(
        reference
            .iter()
            .zip(candidate)
            .all(|(a, b)| a.lifespan_months == b.lifespan_months
                && a.goal_scores.len() == b.goal_scores.len()
                && a.goal_funded_usd.len() == b.goal_funded_usd.len()
                && a.goal_scores.len() == a.goal_funded_usd.len()),
        "resource outcomes use different lives or goals"
    );
    // No new willingness-to-sacrifice or JND. Cent-level accounting tolerance
    // and numerical score tolerance only. This is observed-path protection,
    // explicitly not proof of non-harm on unseen worlds.
    let guardrails_passed = reference.iter().zip(candidate).all(|(a, b)| {
        b.essential_shortfall_usd <= a.essential_shortfall_usd + 0.01
            && a.goal_funded_usd
                .iter()
                .zip(&b.goal_funded_usd)
                .all(|(a, b)| b + 0.01 >= *a)
            && a.goal_scores
                .iter()
                .zip(&b.goal_scores)
                .all(|(a, b)| b + 1e-10 >= *a)
    });
    let a: Vec<_> = reference.iter().map(|o| o.resources_usd).collect();
    let b: Vec<_> = candidate.iter().map(|o| o.resources_usd).collect();
    let delta = ce(&b, gamma) - ce(&a, gamma);
    ensure!(
        delta.is_finite(),
        "non-finite resource certainty equivalent"
    );
    let mut rng = ChaCha8Rng::seed_from_u64(0xCE2026);
    let mut draws = Vec::with_capacity(4096);
    let mut aa = vec![0.0; n];
    let mut bb = vec![0.0; n];
    for _ in 0..4096 {
        for i in 0..n {
            let j = rng.gen_range(0..n);
            aa[i] = a[j];
            bb[i] = b[j];
        }
        draws.push(ce(&bb, gamma) - ce(&aa, gamma));
    }
    draws.sort_by(f64::total_cmp);
    let tail = 0.025 / family as f64;
    let low = draws[(tail * draws.len() as f64).floor() as usize];
    let high = draws[((1.0 - tail) * draws.len() as f64)
        .ceil()
        .min((draws.len() - 1) as f64) as usize];
    Ok(Comparison {
        framework: FRAMEWORK.into(),
        delta_ce_usd: delta,
        interval_low_usd: low,
        interval_high_usd: high,
        guardrails_passed,
        supported_improvement: guardrails_passed && low > 0.01,
        interval_method: "paired_percentile_bootstrap_bonferroni_approximate".into(),
        paths: n,
        family_size: family,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::Currency;
    use sim::{action::WithdrawalDecision, housing_accounting::HousingReceipt};

    #[test]
    fn ownership_values_shelter_not_down_payment_or_financing_cost() {
        let receipt = HousingReceipt {
            valuation: None,
            cash_cost_usd: 22_000.,
            sale_proceeds_usd: 0.,
            service_usd: 1000.,
            home_value_cad: 100_000.,
            mortgage_balance_cad: 80_000.,
            unpaid_costs_cad: 0.,
            observation: None,
            sales: vec![],
            acquisitions: vec![],
            sale_tax: vec![],
        };
        let w = WithdrawalDecision::single_account_default(
            Currency::from_f64(22_500.),
            Currency::zero(),
            Currency::zero(),
        );
        let spending = resource_spending(&[Some(w)], &[Some(receipt)]).unwrap();
        assert_eq!(spending, vec![1500.]);
        // Start with 50k. Cash ends 27.5k; equity 20k. The closing fee
        // costs 2k, other consumption is 500, shelter delivered is 1k.
        assert_eq!(discounted_resources(&spending, 47_500., 1, 0.), 49_000.);
    }

    #[test]
    fn ownership_requires_funded_contiguous_receipts() {
        let w = WithdrawalDecision::single_account_default(
            Currency::from_f64(100.),
            Currency::zero(),
            Currency::zero(),
        );
        let mut h = HousingReceipt {
            valuation: None,
            cash_cost_usd: 101.,
            sale_proceeds_usd: 0.,
            service_usd: 200.,
            home_value_cad: 1000.,
            mortgage_balance_cad: 800.,
            unpaid_costs_cad: 0.,
            observation: None,
            sales: vec![],
            acquisitions: vec![],
            sale_tax: vec![],
        };
        assert!(resource_spending(&[Some(w.clone())], &[Some(h.clone())]).is_err());
        h.cash_cost_usd = 100.;
        assert!(
            resource_spending(
                &[Some(w.clone()), Some(w.clone())],
                &[Some(h.clone()), None]
            )
            .is_err()
        );
        assert!(resource_spending(&[None], &[Some(h.clone())]).is_err());
        h.home_value_cad = 0.;
        h.mortgage_balance_cad = 0.;
        assert!(resource_spending(&[Some(w.clone()), Some(w)], &[Some(h), None]).is_ok());
    }

    fn obs(x: f64) -> Observation {
        Observation {
            goal_funding_by_year: None,
            opening_budget: None,
            resources_usd: x,
            spending_pv_usd: None,
            estate_pv_usd: None,
            details: Details::default(),
            essential_shortfall_usd: 0.0,
            lifespan_months: 600,
            goal_funded_usd: vec![1000.0],
            goal_scores: vec![1.0],
            housing_periods: None,
        }
    }
    #[test]
    fn saturated_goals_do_not_hide_resource_improvement() {
        let a = vec![obs(1e6); 32];
        let b = vec![obs(1e6 + 100.0); 32];
        let d = compare(&a, &b, 0.79, 4).unwrap();
        assert!(d.supported_improvement);
        assert!((d.delta_ce_usd - 100.0).abs() < 1e-6);
        assert!(!compare(&a, &a, 0.79, 4).unwrap().supported_improvement);
        assert!(compare(&b, &a, 0.79, 4).unwrap().delta_ce_usd < 0.0);
    }
    #[test]
    fn genuine_goal_harm_and_essential_harm_block() {
        let a = vec![obs(1e6); 32];
        let mut b = vec![obs(2e6); 32];
        b[0].goal_funded_usd[0] -= 1.0;
        assert!(!compare(&a, &b, 0.79, 1).unwrap().guardrails_passed);
        b[0] = obs(2e6);
        b[0].essential_shortfall_usd = 1.0;
        assert!(!compare(&a, &b, 0.79, 1).unwrap().supported_improvement);
    }
    #[test]
    fn welfare_uses_total_resources_and_penalizes_dispersion() {
        let a = vec![obs(1e6); 64];
        let b: Vec<_> = (0..64)
            .map(|i| obs(if i % 2 == 0 { 5e5 } else { 1.5e6 }))
            .collect();
        assert!(compare(&a, &b, 0.79, 1).unwrap().delta_ce_usd < 0.0);
        assert!(compare(&a, &b, 0.0, 1).unwrap().delta_ce_usd.abs() < 1e-6);
    }
    #[test]
    fn resource_accounting_and_timing() {
        assert_eq!(discounted_resources(&[10.0, 20.0], 100.0, 2, 0.0), 130.0);
        assert!(discounted_resources(&[0.0, 20.0], 100.0, 2, 0.1) < 120.0);
        assert!(compare(&vec![obs(-1.0); 2], &vec![obs(1.0); 2], 0.79, 1).is_err());
    }
}
