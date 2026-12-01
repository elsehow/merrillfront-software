//! One per-path forecast/fork/housing cursor, independent of the accounting
//! evaluator. A sale is an explicit opening cash movement, not spendable income
//! invented by the spending rule. Detailed accounting must post it to its ledger.
use super::{CurrentBudget, Forecast, ForecastPolicy, PolicyError, active_segment, housing};
pub(super) mod archive;
use crate::{
    tpaw::single_month::TpawExpectedRunData, withdrawal::result::SingleMonthOutcomePublic,
};

#[derive(Clone, Copy)]
pub struct Actor<'a> {
    pub policy: &'a ForecastPolicy,
    pub housing: Option<&'a housing::Engine>,
}
#[derive(Clone, Copy)]
pub struct Stretch<'a> {
    pub until: usize,
    pub actor: Actor<'a>,
    pub held: Option<f32>,
}
pub struct Schedule<'a> {
    own: Actor<'a>,
    shared: Vec<Stretch<'a>>,
    reference: Option<[Vec<TpawExpectedRunData>; 2]>,
}
#[derive(Clone)]
pub struct State {
    source: Option<usize>,
    last_month: Option<usize>,
    pub housing: Option<housing::State>,
    fast_housing_book: sim::housing_accounting::Book,
    pub(super) reference: super::reference::Mode,
}
pub struct Step<'a> {
    pub forecast: &'a Forecast,
    pub budget: CurrentBudget,
    pub outcome: SingleMonthOutcomePublic,
    pub opening_cash_movement: f64,
}
impl<'a> Schedule<'a> {
    pub fn new(own: Actor<'a>, shared: Vec<Stretch<'a>>) -> Result<Self, PolicyError> {
        let n = own.policy.forecast.income.len();
        let mut previous = 0;
        for segment in &shared {
            if segment.until <= previous
                || segment.until >= n
                || segment.actor.policy.forecast.income.len() != n
                || segment
                    .held
                    .is_some_and(|w| !w.is_finite() || !(0.0..=1.0).contains(&w))
            {
                return Err(PolicyError(
                    "invalid forecast horizon, fork order or held allocation",
                ));
            }
            previous = segment.until;
        }
        if shared
            .iter()
            .any(|s| s.actor.policy.opening_wealth() != own.policy.opening_wealth())
        {
            return Err(PolicyError("conditional sources must share opening wealth"));
        }
        let mut result = Self {
            own,
            shared,
            reference: None,
        };
        // Owned-home references need the native capital/tax forecast adapter.
        // Do not label the old variant-wise references as fully aligned.
        if !result.has_housing() {
            result.reference = Some([result.build_reference(false), result.build_reference(true)]);
        }
        Ok(result)
    }
    fn build_reference(&self, planned: bool) -> Vec<TpawExpectedRunData> {
        let mut balance = self.own.policy.opening_wealth();
        (0..self.horizon_months())
            .map(|m| {
                let source = active_segment(&self.shared, m, |s| s.until);
                let held = source.and_then(|i| self.shared[i].held);
                let (reference, outcome) = self
                    .actor(source)
                    .policy
                    .reference_step(m, balance, held, planned);
                balance = outcome.balance_ending;
                reference
            })
            .collect()
    }

    /// Deterministic account-wealth reference at a month's opening. Absence
    /// means the housing reference still requires native capital accounting;
    /// it does not mean zero expected wealth or an aligned household forecast.
    pub fn reference_wealth(&self, month: usize, planned: bool) -> Option<f64> {
        self.reference
            .as_ref()?
            .get(usize::from(planned))?
            .get(month)
            .map(|r| r.financial_wealth_starting)
    }

    pub fn source_index(&self, month: usize) -> usize {
        active_segment(&self.shared, month, |s| s.until).unwrap_or(self.shared.len())
    }
    pub fn horizon_months(&self) -> usize {
        self.own.policy.forecast.income.len()
    }

    /// A native log exposes the selected life's declared future. Until each
    /// source has its own observed stream projection, using it across DIFFERENT
    /// life forecasts would leak the chosen branch into pre-fork decisions.
    pub fn supports_native_forecast(&self) -> bool {
        self.shared
            .iter()
            .all(|s| s.actor.policy.forecast == self.own.policy.forecast)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn step_revised(
        &self,
        state: &mut State,
        m: usize,
        balance: f64,
        forecast: Forecast,
        budget: CurrentBudget,
        planned: bool,
    ) -> Result<SingleMonthOutcomePublic, PolicyError> {
        if self.has_housing() {
            return Err(PolicyError(
                "observed housing forecasts require capital accounting",
            ));
        }
        let source = active_segment(&self.shared, m, |s| s.until);
        let revised = self.actor(source).policy.revised(forecast)?;
        Ok(self
            .step_with_override(
                state,
                m,
                balance,
                0.0,
                0.0,
                planned,
                Some(budget),
                Some(&revised),
            )?
            .outcome)
    }

    /// Housing forecasts currently contain purchase principal and sale proceeds.
    /// Native ledger adapters must classify those before emitting consumption.
    pub fn has_housing(&self) -> bool {
        self.own.housing.is_some() || self.shared.iter().any(|s| s.actor.housing.is_some())
    }
    fn actor(&self, source: Option<usize>) -> Actor<'a> {
        source.map_or(self.own, |i| self.shared[i].actor)
    }
    pub fn initial(&self) -> State {
        let source = active_segment(&self.shared, 0, |s| s.until);
        State {
            source,
            last_month: None,
            fast_housing_book: Default::default(),
            reference: Default::default(),
            housing: self.actor(source).housing.map(housing::State::new),
        }
    }
    #[allow(clippy::too_many_arguments)]
    pub fn step(
        &self,
        state: &mut State,
        m: usize,
        balance: f64,
        stock: f32,
        bond: f32,
        planned: bool,
    ) -> Result<Step<'_>, PolicyError> {
        self.step_observed(state, m, balance, stock, bond, planned, None)
    }

    /// The detailed evaluator may replace the current cashflow budget with its
    /// observed native ledger amounts. Future forecasts and expected wealth
    /// remain the selected source's. Housing needs a capital adapter first.
    #[allow(clippy::too_many_arguments)]
    pub fn step_observed(
        &self,
        state: &mut State,
        m: usize,
        balance: f64,
        stock: f32,
        bond: f32,
        planned: bool,
        budget: Option<CurrentBudget>,
    ) -> Result<Step<'_>, PolicyError> {
        self.step_with_override(state, m, balance, stock, bond, planned, budget, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn step_with_override<'p>(
        &'p self,
        state: &mut State,
        m: usize,
        balance: f64,
        stock: f32,
        bond: f32,
        planned: bool,
        budget: Option<CurrentBudget>,
        revised: Option<&'p ForecastPolicy>,
    ) -> Result<Step<'p>, PolicyError> {
        if let Some(budget) = budget {
            budget.validate()?;
            if self.has_housing() {
                return Err(PolicyError(
                    "observed housing budgets require a capital adapter",
                ));
            }
        }
        let destination = state;
        let mut next = destination.clone();
        let state = &mut next;
        let actor = self.begin_month(state, m, balance, stock, bond)?;
        let source = state.source;
        let mut cash = balance;
        let mut housing_quote = None;
        let mut observed = budget;
        let p = if let (Some(engine), Some(h)) = (actor.housing, state.housing.as_mut()) {
            let book = &state.fast_housing_book;
            engine.select_accounted(
                h,
                m,
                |index, phase, check_cash| {
                    let (quote, budget) = engine.fast_quote(index, m, book);
                    Ok(engine.affordable_budget(
                        index,
                        phase,
                        m,
                        balance + quote.sale_proceeds_usd(),
                        engine.policy(index),
                        check_cash,
                        budget,
                    ))
                },
                |index| {
                    let (quote, budget) = engine.fast_quote(index, m, book);
                    Ok(balance + quote.sale_proceeds_usd() + budget.income + 1e-6
                        >= budget.essential)
                },
            )?;
            let (quote, budget) = engine.fast_quote(h.index, m, book);
            cash += quote.sale_proceeds_usd();
            h.observed_demand = Some((m, budget.essential));
            observed = Some(budget);
            housing_quote = Some(quote);
            engine.policy(h.index)
        } else {
            actor.policy
        };
        self.validate_shared_month(actor, state.housing.as_ref(), m, source.is_some())?;
        let p = revised.unwrap_or(p);
        let held = source.and_then(|i| self.shared[i].held);
        let actual_budget = observed.unwrap_or(CurrentBudget {
            income: p.forecast.income[m],
            essential: p.forecast.essential[m],
            flexible: p.forecast.flexible[m],
        });
        let scheduled = self
            .reference
            .as_ref()
            .map_or(&p.expected[m], |r| &r[usize::from(planned)][m]);
        let reference = state.reference.at_decision(
            m,
            source.unwrap_or(self.shared.len()),
            p,
            cash,
            actual_budget,
            scheduled,
        )?;
        let outcome = p.step_with_reference(
            m,
            cash,
            stock,
            bond,
            planned,
            actual_budget,
            held,
            &reference,
        );
        if let Some(quote) = housing_quote {
            let funded_fraction = if actual_budget.essential > 0. {
                (outcome.month_result.withdrawals_essential / actual_budget.essential).clamp(0., 1.)
            } else {
                0.
            };
            let funded = quote.cash_due_usd() * funded_fraction;
            state.fast_housing_book = quote.settle(funded).0;
        }
        state.last_month = Some(m);
        *destination = next;
        Ok(Step {
            forecast: &p.forecast,
            budget: actual_budget,
            outcome,
            opening_cash_movement: cash - balance,
        })
    }
    fn validate_shared_month(
        &self,
        actor: Actor<'_>,
        state: Option<&housing::State>,
        m: usize,
        shared: bool,
    ) -> Result<(), PolicyError> {
        if shared {
            let p = match (actor.housing, state) {
                (Some(engine), Some(h)) => engine.policy(h.index),
                _ => actor.policy,
            };
            let own = match (self.own.housing, actor.housing, state) {
                (Some(own), Some(acting), Some(h)) if m >= own.first_decision() => {
                    own.matching_forecast(acting, h)?
                }
                (Some(own), _, _) => own.life(own.initial),
                _ => &self.own.policy.forecast,
            };
            for (a, b) in [
                (&p.forecast.income, &own.income),
                (&p.forecast.essential, &own.essential),
                (&p.forecast.flexible, &own.flexible),
            ] {
                if (a[m] - b[m]).abs() >= 1.0 {
                    return Err(PolicyError("forecasts distinguish lives before their fork"));
                }
            }
        }
        Ok(())
    }
    /// Stage the same fork/commitment transition for every accounting adapter.
    pub(super) fn begin_month(
        &self,
        state: &mut State,
        m: usize,
        balance: f64,
        stock: f32,
        bond: f32,
    ) -> Result<Actor<'a>, PolicyError> {
        let source = active_segment(&self.shared, m, |s| s.until);
        let actor = self.actor(source);
        if m >= actor.policy.forecast.income.len()
            || !balance.is_finite()
            || balance < 0.0
            || !stock.is_finite()
            || !bond.is_finite()
            || stock < -1.0
            || bond < -1.0
            || state.last_month.is_some_and(|last| m <= last)
            || (actor.housing.is_some() && m != state.last_month.map_or(0, |last| last + 1))
        {
            return Err(PolicyError(
                "invalid or repeated decision month, balance or return",
            ));
        }
        if source != state.source {
            state.housing = match (
                self.actor(state.source).housing,
                actor.housing,
                &state.housing,
            ) {
                (Some(old), Some(next), Some(current)) => Some(next.carry_from(old, current, m)?),
                (None, Some(next), None) if m <= next.first_decision() => {
                    Some(housing::State::new(next))
                }
                (None, None, None) => None,
                _ => return Err(PolicyError("housing commitments missing at fork")),
            };
            state.source = source;
        }
        Ok(actor)
    }
    /// Native housing continuation: select using observed capital budgets and
    /// retain each candidate's original expected-wealth anchor. The projection
    /// callback reads the actual book, never a future sampled market path.
    pub fn step_accounted_housing(
        &self,
        state: &mut State,
        month: usize,
        balance: f64,
        planned: bool,
        project: impl Fn(&housing::Engine, usize) -> Result<Forecast, PolicyError>,
    ) -> Result<SingleMonthOutcomePublic, PolicyError> {
        self.step_accounted_housing_choice(state, month, balance, planned, None, project)
    }

    /// Explicit choice replaces the legacy selector only when requested. Its
    /// revisions retain the authored actor's anchor across all options, rather
    /// than granting each option a different expected-wealth baseline.
    #[allow(clippy::too_many_arguments)]
    pub fn step_accounted_housing_choice(
        &self,
        state: &mut State,
        month: usize,
        balance: f64,
        planned: bool,
        choice: Option<usize>,
        project: impl Fn(&housing::Engine, usize) -> Result<Forecast, PolicyError>,
    ) -> Result<SingleMonthOutcomePublic, PolicyError> {
        use std::{cell::RefCell, collections::BTreeMap};
        let mut next = state.clone();
        let actor = self.begin_month(&mut next, month, balance, 0., 0.)?;
        let engine = actor
            .housing
            .ok_or(PolicyError("missing native housing controller"))?;
        let h = next
            .housing
            .as_mut()
            .ok_or(PolicyError("missing housing commitment state"))?;
        let cache = RefCell::new(BTreeMap::<usize, ForecastPolicy>::new());
        let with_policy =
            |index, check: &dyn Fn(&ForecastPolicy) -> bool| -> Result<bool, PolicyError> {
                let mut cache = cache.borrow_mut();
                if let std::collections::btree_map::Entry::Vacant(entry) = cache.entry(index) {
                    let anchor = if choice.is_some() {
                        actor.policy
                    } else {
                        engine.policy(index)
                    };
                    entry.insert(anchor.revised(project(engine, index)?)?);
                }
                Ok(check(&cache[&index]))
            };
        if let Some(index) = choice {
            engine.select_explicit(h, month, index)?;
        } else {
            engine.select_accounted(
                h,
                month,
                |i, phase, cash| {
                    with_policy(i, &|p| {
                        engine.affordable_revision(i, phase, month, balance, p, cash)
                    })
                },
                |i| {
                    with_policy(i, &|p| {
                        balance + p.forecast.income[month] + 1e-6 >= p.forecast.essential[month]
                    })
                },
            )?;
        }
        with_policy(h.index, &|_| true)?;
        let policies = cache.borrow();
        let p = &policies[&h.index];
        let budget = CurrentBudget {
            income: p.forecast.income[month],
            essential: p.forecast.essential[month],
            flexible: p.forecast.flexible[month],
        };
        let held = next.source.and_then(|i| self.shared[i].held);
        let reference = next.reference.at_decision(
            month,
            next.source.unwrap_or(self.shared.len()),
            p,
            balance,
            budget,
            &p.expected[month],
        )?;
        let outcome =
            p.step_with_reference(month, balance, 0., 0., planned, budget, held, &reference);
        self.validate_shared_month(actor, next.housing.as_ref(), month, next.source.is_some())?;
        next.last_month = Some(month);
        *state = next;
        Ok(outcome)
    }
    /// Observed spending may differ after detailed-account funding constraints.
    pub fn observe(&self, state: &mut State, m: usize, essential_paid: f64) {
        if let (Some(engine), Some(h)) = (self.actor(state.source).housing, state.housing.as_mut())
        {
            engine.observe(h, m, essential_paid);
        }
    }
}
