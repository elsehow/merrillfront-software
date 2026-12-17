//! A path's household outcomes, and the comparison of two decisions on the
//! same paths (same opening, same scenarios).
//!
//! Each path reports what happened on it, in real dollars: the essential
//! spending left unpaid, the flexible spending paid against its budget, and
//! the wealth at the end. A comparison reports each path's difference and
//! the spread of those differences. It adds no utility, weight or goal: a
//! candidate is a supported improvement only when no path's essential
//! shortfall rises and no measure is worse at the median; anything else is
//! left, with its numbers, for a person to weigh.
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use sim::view::SimView;

/// The comparison rule's name, carried by every comparison it makes.
pub const RULE: &str = "paired-path-measures-v1";

/// Cent-level accounting tolerance: smaller dollar differences are equal.
const CENT: f64 = 0.01;
/// Numerical tolerance for a fraction of the flexible budget.
const FRACTION: f64 = 1e-9;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Observation {
    pub lifespan_months: u32,
    /// Essential spending left unpaid over the lived months, real USD.
    pub essential_shortfall_usd: f64,
    /// The flexible budget over the lived months, real USD.
    pub flexible_planned_usd: f64,
    /// Flexible spending paid toward that budget: each month, what was paid
    /// or the month's budget, whichever is less.
    pub flexible_paid_usd: f64,
    /// Wealth at the end of the household's life (or the horizon), after the
    /// final taxes, home equity included, real USD.
    pub terminal_wealth_usd: f64,
    #[serde(default)]
    pub opening_budget: Option<crate::spending_budget::OpeningBudget>,
    #[serde(default)]
    pub details: Details,
    /// Occupied monthly housing characteristics.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub housing_periods: Option<Vec<crate::housing_quality::Period>>,
}

impl Observation {
    pub fn with_housing_quality(
        mut self,
        view: &SimView<'_>,
        catalogue: Option<&[crate::housing_quality::Choice]>,
    ) -> Self {
        self.housing_periods = crate::housing_path::utility_periods(view, catalogue);
        self
    }

    /// The share of the flexible budget paid. A path that budgeted nothing
    /// was short of nothing: its fraction is one.
    pub fn flexible_paid_fraction(&self) -> f64 {
        if self.flexible_planned_usd > 0.0 {
            self.flexible_paid_usd / self.flexible_planned_usd
        } else {
            1.0
        }
    }

    fn valid(&self) -> bool {
        [
            self.essential_shortfall_usd,
            self.flexible_planned_usd,
            self.flexible_paid_usd,
        ]
        .iter()
        .all(|v| v.is_finite() && *v >= 0.0)
            && self.terminal_wealth_usd.is_finite()
            && self.flexible_paid_usd <= self.flexible_planned_usd + CENT
    }
}

#[derive(Clone, Debug, Default, Deserialize, Serialize)]
pub struct Details {
    /// Complete monthly inputs to the essential shortfall.
    pub essential_periods: Option<Vec<crate::score::EssentialPeriod>>,
    /// Monthly assessments/payments/refunds remain an explicit reporting gap.
    pub tax_periods: Option<serde_json::Value>,
}

/// Read a completed path. Taxes and trading costs have already reduced what
/// the native engine paid and what is left at the end.
pub fn observe(view: &SimView<'_>) -> Result<Observation> {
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
    check_housing_receipts(&spent, &housing)?;
    let (flexible_planned_usd, flexible_paid_usd) =
        crate::score::monthly_profile_from_view(view).flexible_planned_and_paid();
    let cap = score.lifespan_months as usize;
    let complete = cap <= spent.len() && spent[..cap].iter().all(Option::is_some);
    Ok(Observation {
        lifespan_months: score.lifespan_months,
        essential_shortfall_usd: score.essential_shortfall,
        flexible_planned_usd,
        flexible_paid_usd,
        terminal_wealth_usd: score.terminal_wealth,
        opening_budget: crate::spending_budget::observe(
            view,
            score.lifespan_months,
            spent.first().and_then(Option::as_ref),
            housing.first().and_then(Option::as_ref),
        ),
        details: Details {
            essential_periods: complete.then_some(essential_periods),
            ..Details::default()
        },
        housing_periods: None,
    })
}

/// An outstanding house or loan requires a receipt every month, and a
/// receipt requires the month's account withdrawal; legacy scheduled balances
/// cannot fill gaps.
fn check_housing_receipts(
    spent: &[Option<sim::action::WithdrawalDecision>],
    housing: &[Option<sim::housing_accounting::HousingReceipt>],
) -> Result<()> {
    ensure!(
        spent.len() == housing.len(),
        "different housing/spending horizons"
    );
    let mut outstanding = false;
    for (w, h) in spent.iter().zip(housing) {
        match (w, h) {
            (Some(_), Some(h)) => {
                ensure!(
                    [h.cash_cost_usd, h.service_usd]
                        .iter()
                        .all(|v| v.is_finite() && *v >= 0.0),
                    "invalid housing receipt"
                );
                outstanding = h.home_value_cad > 0.0
                    || h.mortgage_balance_cad > 0.0
                    || h.unpaid_costs_cad > 0.0;
            }
            (Some(_), None) => ensure!(!outstanding, "missing monthly housing/service receipt"),
            (None, Some(_)) => anyhow::bail!("housing receipt lacks an account withdrawal"),
            (None, None) => {}
        }
    }
    Ok(())
}

/// The spread of one measure's per-path differences, candidate minus
/// reference.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Measure {
    /// Whether a smaller value is the better one (essential shortfall).
    pub lower_is_better: bool,
    pub paths_better: usize,
    pub paths_worse: usize,
    pub paths_equal: usize,
    pub median: f64,
    /// The 5th and 95th percentiles of the differences.
    pub p05: f64,
    pub p95: f64,
    /// The single path's difference furthest in the worse direction.
    pub worst: f64,
}

impl Measure {
    fn of(differences: &[f64], tolerance: f64, lower_is_better: bool) -> Self {
        let sign = if lower_is_better { -1.0 } else { 1.0 };
        let better = differences.iter().filter(|d| sign * *d > tolerance).count();
        let worse = differences
            .iter()
            .filter(|d| sign * *d < -tolerance)
            .count();
        let mut sorted = differences.to_vec();
        sorted.sort_by(f64::total_cmp);
        let q = |p: f64| {
            let x = p * (sorted.len() - 1) as f64;
            let (lo, hi) = (x.floor() as usize, x.ceil() as usize);
            sorted[lo] + (sorted[hi] - sorted[lo]) * (x - lo as f64)
        };
        Measure {
            lower_is_better,
            paths_better: better,
            paths_worse: worse,
            paths_equal: differences.len() - better - worse,
            median: q(0.5),
            p05: q(0.05),
            p95: q(0.95),
            worst: if lower_is_better {
                sorted[sorted.len() - 1]
            } else {
                sorted[0]
            },
        }
    }

    fn median_worse(&self, tolerance: f64) -> bool {
        if self.lower_is_better {
            self.median > tolerance
        } else {
            self.median < -tolerance
        }
    }

    fn median_better(&self, tolerance: f64) -> bool {
        if self.lower_is_better {
            self.median < -tolerance
        } else {
            self.median > tolerance
        }
    }
}

/// One path's differences, candidate minus reference.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PathDifference {
    pub essential_shortfall_usd: f64,
    pub flexible_paid_fraction: f64,
    pub terminal_wealth_usd: f64,
}

impl PathDifference {
    /// Compare differences from the same reference on the same path.
    pub fn at_least_as_good_as(&self, other: &Self) -> bool {
        self.essential_shortfall_usd <= other.essential_shortfall_usd + CENT
            && self.flexible_paid_fraction >= other.flexible_paid_fraction - FRACTION
            && self.terminal_wealth_usd >= other.terminal_wealth_usd - CENT
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    /// No path's essential shortfall rises, no measure is worse at the
    /// median, and something is better.
    SupportedImprovement,
    /// Every path is the same on every measure.
    NoDifference,
    /// Anything else: the numbers are for a person to weigh.
    Unclear,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Comparison {
    pub rule: String,
    pub paths: usize,
    pub essential_shortfall_usd: Measure,
    pub flexible_paid_fraction: Measure,
    pub terminal_wealth_usd: Measure,
    pub verdict: Verdict,
    pub supported_improvement: bool,
    /// Why a candidate is not a supported improvement; empty when it is.
    pub reasons: Vec<String>,
    /// Each path's differences, in the order the paths were given.
    pub differences: Vec<PathDifference>,
}

/// Compare a candidate with the reference on paired paths: the same path in
/// both arms is the same scenario, from the same opening. This is sampled
/// evidence on these paths, not a guarantee on unseen ones.
pub fn compare(reference: &[Observation], candidate: &[Observation]) -> Result<Comparison> {
    ensure!(
        reference.len() == candidate.len() && !reference.is_empty(),
        "path observations must be paired"
    );
    ensure!(
        reference.iter().chain(candidate).all(Observation::valid),
        "invalid path observation"
    );
    ensure!(
        reference
            .iter()
            .zip(candidate)
            .all(|(a, b)| a.lifespan_months == b.lifespan_months),
        "paired paths use different lives"
    );
    let differences: Vec<PathDifference> = reference
        .iter()
        .zip(candidate)
        .map(|(a, b)| PathDifference {
            essential_shortfall_usd: b.essential_shortfall_usd - a.essential_shortfall_usd,
            flexible_paid_fraction: b.flexible_paid_fraction() - a.flexible_paid_fraction(),
            terminal_wealth_usd: b.terminal_wealth_usd - a.terminal_wealth_usd,
        })
        .collect();
    let column = |f: fn(&PathDifference) -> f64| differences.iter().map(f).collect::<Vec<_>>();
    let essential = Measure::of(&column(|d| d.essential_shortfall_usd), CENT, true);
    let flexible = Measure::of(&column(|d| d.flexible_paid_fraction), FRACTION, false);
    let wealth = Measure::of(&column(|d| d.terminal_wealth_usd), CENT, false);
    let mut reasons = Vec::new();
    if essential.paths_worse > 0 {
        reasons.push("essential_shortfall_rises_on_some_path".to_owned());
    }
    if flexible.median_worse(FRACTION) {
        reasons.push("flexible_spending_paid_lower_at_the_median".to_owned());
    }
    if wealth.median_worse(CENT) {
        reasons.push("end_wealth_lower_at_the_median".to_owned());
    }
    let unchanged = [&essential, &flexible, &wealth]
        .iter()
        .all(|m| m.paths_equal == differences.len());
    // Something must be better: a path's essentials, a median, or every path
    // at least as good with some path better.
    let better = essential.paths_better > 0
        || flexible.median_better(FRACTION)
        || wealth.median_better(CENT)
        || (flexible.paths_worse == 0
            && wealth.paths_worse == 0
            && flexible.paths_better + wealth.paths_better > 0);
    if reasons.is_empty() && !unchanged && !better {
        reasons.push("no_measure_better_at_the_median".to_owned());
    }
    let verdict = if unchanged {
        Verdict::NoDifference
    } else if reasons.is_empty() {
        Verdict::SupportedImprovement
    } else {
        Verdict::Unclear
    };
    if unchanged {
        reasons.push("no_path_differs".to_owned());
    }
    Ok(Comparison {
        rule: RULE.into(),
        paths: differences.len(),
        essential_shortfall_usd: essential,
        flexible_paid_fraction: flexible,
        terminal_wealth_usd: wealth,
        supported_improvement: verdict == Verdict::SupportedImprovement,
        verdict,
        reasons,
        differences,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::Currency;
    use sim::{action::WithdrawalDecision, housing_accounting::HousingReceipt};

    fn receipt() -> HousingReceipt {
        HousingReceipt {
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
        }
    }

    #[test]
    fn ownership_requires_contiguous_receipts() {
        let w = WithdrawalDecision::single_account_default(
            Currency::from_f64(100.),
            Currency::zero(),
            Currency::zero(),
        );
        let mut h = receipt();
        // $101 of cash costs against $100 paid: the accounts could not pay it
        // all. The month is still read; the shortfall shows in essentials.
        assert!(check_housing_receipts(&[Some(w.clone())], &[Some(h.clone())]).is_ok());
        assert!(
            check_housing_receipts(
                &[Some(w.clone()), Some(w.clone())],
                &[Some(h.clone()), None]
            )
            .is_err()
        );
        assert!(check_housing_receipts(&[None], &[Some(h.clone())]).is_err());
        h.home_value_cad = 0.;
        h.mortgage_balance_cad = 0.;
        assert!(check_housing_receipts(&[Some(w.clone()), Some(w)], &[Some(h), None]).is_ok());
    }

    fn obs(shortfall: f64, paid: f64, wealth: f64) -> Observation {
        Observation {
            lifespan_months: 600,
            essential_shortfall_usd: shortfall,
            flexible_planned_usd: 1000.0,
            flexible_paid_usd: paid,
            terminal_wealth_usd: wealth,
            opening_budget: None,
            details: Details::default(),
            housing_periods: None,
        }
    }

    #[test]
    fn more_wealth_on_every_path_is_a_supported_improvement() {
        let a = vec![obs(0., 1000., 1e6); 32];
        let b = vec![obs(0., 1000., 1e6 + 100.); 32];
        let d = compare(&a, &b).unwrap();
        assert!(d.supported_improvement);
        assert_eq!(d.verdict, Verdict::SupportedImprovement);
        assert_eq!(d.terminal_wealth_usd.paths_better, 32);
        assert!((d.terminal_wealth_usd.median - 100.0).abs() < 1e-6);
        assert_eq!(d.differences.len(), 32);
        let same = compare(&a, &a).unwrap();
        assert_eq!(same.verdict, Verdict::NoDifference);
        assert!(!same.supported_improvement);
        let reverse = compare(&b, &a).unwrap();
        assert_eq!(reverse.verdict, Verdict::Unclear);
        assert_eq!(reverse.reasons, ["end_wealth_lower_at_the_median"]);
    }

    #[test]
    fn one_path_with_more_essential_shortfall_is_unclear() {
        let a = vec![obs(0., 1000., 1e6); 32];
        let mut b = vec![obs(0., 1000., 2e6); 32];
        b[0].essential_shortfall_usd = 1.0;
        let d = compare(&a, &b).unwrap();
        assert_eq!(d.verdict, Verdict::Unclear);
        assert_eq!(d.reasons, ["essential_shortfall_rises_on_some_path"]);
        assert_eq!(d.essential_shortfall_usd.paths_worse, 1);
        assert_eq!(d.essential_shortfall_usd.worst, 1.0);
        // A cent is accounting dust, not a shortfall.
        b[0].essential_shortfall_usd = 0.005;
        assert!(compare(&a, &b).unwrap().supported_improvement);
    }

    #[test]
    fn less_flexible_spending_at_the_median_is_unclear_even_with_more_wealth() {
        let a = vec![obs(0., 1000., 1e6); 31];
        let b = vec![obs(0., 900., 2e6); 31];
        let d = compare(&a, &b).unwrap();
        assert_eq!(d.verdict, Verdict::Unclear);
        assert_eq!(d.reasons, ["flexible_spending_paid_lower_at_the_median"]);
        assert!((d.flexible_paid_fraction.median + 0.1).abs() < 1e-12);
    }

    #[test]
    fn a_tail_loss_with_an_unchanged_median_is_not_an_improvement() {
        // The median path is unchanged; a few paths gain, a few lose.
        let a = vec![obs(0., 1000., 1e6); 21];
        let mut b = a.clone();
        b[0].terminal_wealth_usd += 500.;
        b[1].terminal_wealth_usd -= 500.;
        let d = compare(&a, &b).unwrap();
        assert_eq!(d.terminal_wealth_usd.median, 0.0);
        assert_eq!(d.verdict, Verdict::Unclear);
        assert_eq!(d.reasons, ["no_measure_better_at_the_median"]);
        // With no path worse, the gain on one path suffices.
        b[1].terminal_wealth_usd += 500.;
        assert!(compare(&a, &b).unwrap().supported_improvement);
        // Less essential shortfall on one path is an improvement too.
        let mut short = a.clone();
        short[3].essential_shortfall_usd = 50.;
        assert!(compare(&short, &a).unwrap().supported_improvement);
    }

    #[test]
    fn the_spread_reports_tails() {
        let a = vec![obs(0., 1000., 0.); 101];
        let b: Vec<_> = (0..101).map(|i| obs(0., 1000., f64::from(i))).collect();
        let d = compare(&a, &b).unwrap().terminal_wealth_usd;
        assert_eq!((d.median, d.p05, d.p95, d.worst), (50., 5., 95., 0.));
        assert_eq!((d.paths_better, d.paths_equal, d.paths_worse), (100, 1, 0));
    }

    #[test]
    fn unpaired_or_invalid_paths_are_refused() {
        let a = vec![obs(0., 1000., 1e6); 2];
        assert!(compare(&a, &a[..1]).is_err());
        let mut b = a.clone();
        b[0].lifespan_months = 1;
        assert!(compare(&a, &b).is_err());
        let mut b = a.clone();
        b[0].flexible_paid_usd = 2000.;
        assert!(compare(&a, &b).is_err());
        let mut b = a.clone();
        b[0].essential_shortfall_usd = f64::NAN;
        assert!(compare(&a, &b).is_err());
    }

    #[test]
    fn a_path_without_a_flexible_budget_was_short_of_nothing() {
        let mut o = obs(0., 0., 0.);
        o.flexible_planned_usd = 0.;
        assert_eq!(o.flexible_paid_fraction(), 1.0);
    }
}
