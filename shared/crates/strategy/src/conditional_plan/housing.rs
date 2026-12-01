//! Shared discrete housing policy. Uses observed liquid wealth and scheduled
//! forecasts, never future sampled returns. Evaluators own actual accounting.
use super::{Assumptions, Forecast, ForecastPolicy, PolicyError};
use crate::housing::mortgage::{level_payment, remaining_balance};
use serde::{Deserialize, Serialize};

/// Existing Plan convention: fixed 4.5% effective annual real financing.
/// This is distinct from a Canadian nominal coupon, even though the
/// amortization arithmetic is shared with the detailed mortgage engine.
pub fn payment(principal: f64, rate: f64, months: u32) -> f64 {
    level_payment(principal, (1.0 + rate).powf(1.0 / 12.0) - 1.0, months)
}
pub fn remaining(principal: f64, rate: f64, months: u32, paid: u32) -> f64 {
    remaining_balance(principal, (1.0 + rate).powf(1.0 / 12.0) - 1.0, months, paid)
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PriorityDemand {
    pub priority: u32,
    pub monthly: Vec<f64>,
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
pub struct Home {
    pub beds: u32,
    pub price_percentile: u32,
    pub neighbourhood: String,
    pub property_type: String,
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
pub struct Purchase {
    pub price: f64,
    pub carrying: f64,
    pub down: f64,
    pub closing: f64,
    pub selling: f64,
    pub amortization: u32,
}
impl Purchase {
    fn valid(&self) -> bool {
        [
            self.price,
            self.carrying,
            self.down,
            self.closing,
            self.selling,
        ]
        .iter()
        .all(|v| v.is_finite() && *v >= 0.0)
            && self.down <= 1.0
            && self.selling <= 1.0
            && self.amortization > 0
    }
    fn principal(&self) -> f64 {
        self.price * (1.0 - self.down)
    }
    pub fn equity(&self, paid: u32) -> f64 {
        // Negative equity is a liability, never silently forgiven.
        sim::mortgage::settle_sale(
            self.price,
            self.selling,
            remaining(self.principal(), 0.045, self.amortization, paid),
        )
        .net_equity()
    }
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
pub struct Choice {
    pub home: Home,
    pub priority: u32,
    pub rent: Vec<f64>,
    pub purchase: Option<Purchase>,
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
pub struct Phase {
    pub id: String,
    pub start: usize,
    pub end: usize,
    pub choices: Vec<Choice>,
}
struct Variant {
    policy: ForecastPolicy,
    reserves: Vec<Vec<f64>>,
}
pub struct Engine {
    base: Forecast,
    variants: Vec<Variant>,
    pub initial: usize,
    width: usize,
    phases: Vec<Phase>,
}
impl Engine {
    pub fn new(
        base: &Forecast,
        phases: Vec<Phase>,
        goals: &[PriorityDemand],
        wealth: f64,
        assumptions: Assumptions,
    ) -> Result<Self, PolicyError> {
        let n = base.income.len();
        ForecastPolicy::new(base.clone(), wealth, assumptions)?;
        if phases.len() != 2
            || phases[0].end != phases[1].start
            || phases.iter().any(|p| {
                p.start >= p.end
                    || p.end > n
                    || p.choices.is_empty()
                    || p.choices[0].purchase.is_some()
                    || p.choices.iter().any(|c| {
                        c.rent.len() != n
                            || c.rent.iter().any(|v| !v.is_finite() || *v < 0.0)
                            || c.purchase.as_ref().is_some_and(|b| !b.valid())
                    })
            })
            || goals.iter().any(|g| {
                g.monthly.len() != n || g.monthly.iter().any(|v| !v.is_finite() || *v < 0.0)
            })
        {
            return Err(PolicyError("housing phases, prices or priority demands"));
        }
        let width = phases[1].choices.len();
        let mut variants = Vec::new();
        for family in 0..phases[0].choices.len() {
            for empty in 0..width {
                let mut life = base.clone();
                for (phase, &selected) in phases.iter().zip(&[family, empty]) {
                    apply(&mut life, phase, selected);
                }
                let policy = ForecastPolicy::new(life.clone(), wealth, assumptions)?;
                // Reserve the complete scheduled cost of higher-priority goals.
                // Bond discounting is deliberately conservative for this discrete
                // commitment check. It is not a probabilistic guarantee.
                let reserves = phases
                    .iter()
                    .zip([family, empty])
                    .map(|(phase, selected)| {
                        let mut values = vec![0.0; life.income.len()];
                        for g in goals
                            .iter()
                            .filter(|g| g.priority <= phase.choices[selected].priority)
                        {
                            for (v, d) in values.iter_mut().zip(&g.monthly) {
                                *v += d;
                            }
                        }
                        let mut pv = 0.0;
                        for v in values.iter_mut().rev() {
                            pv = *v + pv / (1.0 + assumptions.bond_monthly);
                            *v = pv;
                        }
                        values
                    })
                    .collect();
                variants.push(Variant { policy, reserves });
            }
        }
        let mut engine = Self {
            base: base.clone(),
            variants,
            initial: 0,
            width,
            phases,
        };
        engine.initial = engine.choose(0, 0, 0, wealth, false);
        engine.initial = engine.choose(engine.initial, 1, 0, wealth, false);
        Ok(engine)
    }
    /// Preserve actual commitments across a personal-life fork, while letting
    /// the new actor plan its future, uncommitted home choices. Never reinterpret
    /// a numeric variant index as a different house in a different catalogue.
    pub fn carry_from(
        &self,
        old: &Self,
        current: &State,
        month: usize,
    ) -> Result<State, PolicyError> {
        let mut next = current.clone();
        next.index = self.initial;
        for phase in 0..2 {
            if old.phases[phase].start < month {
                if old.phases[phase] != self.phases[phase] {
                    return Err(PolicyError("housing catalogue changed after commitment"));
                }
                next.index = self.index(next.index, phase, old.choice(current.index, phase));
            }
        }
        Ok(next)
    }
    /// Translate a peer's choice coordinates, without assuming equal variant
    /// widths. Commitment identity is checked separately at a fork.
    pub fn matching_forecast(&self, peer: &Self, state: &State) -> Result<&Forecast, PolicyError> {
        let family = peer.choice(state.index, 0);
        let empty = peer.choice(state.index, 1);
        if family >= self.phases[0].choices.len() || empty >= self.phases[1].choices.len() {
            return Err(PolicyError("incompatible housing choice coordinates"));
        }
        Ok(self.life(family * self.width + empty))
    }
    pub fn life(&self, index: usize) -> &Forecast {
        &self.variants[index].policy.forecast
    }
    /// Month of the first housing decision (the family phase start).
    pub fn first_decision(&self) -> usize {
        self.phases[0].start
    }
    /// The committed choice at this month; before the first housing phase the
    /// authored current-home cashflows remain in force.
    pub fn current_choice(&self, state: &State, month: usize) -> Option<(&Phase, &Choice)> {
        self.choice_at(state.index, month).map(|(p, _, c)| (p, c))
    }
    pub fn choice_at(&self, index: usize, month: usize) -> Option<(&Phase, usize, &Choice)> {
        self.phases
            .iter()
            .enumerate()
            .find(|(_, p)| (p.start..p.end).contains(&month))
            .map(|(i, p)| {
                let rung = self.choice(index, i);
                (p, rung, &p.choices[rung])
            })
    }
    /// Validate an explicit policy choice before indexing or changing state.
    /// Changing an already completed phase would rewrite lived history.
    pub fn select_explicit(
        &self,
        state: &mut State,
        month: usize,
        index: usize,
    ) -> Result<(), PolicyError> {
        if index >= self.variants.len() {
            return Err(PolicyError("unknown housing policy choice"));
        }
        for phase in 0..2 {
            if month >= self.phases[phase].end
                && self.choice(index, phase) != self.choice(state.index, phase)
            {
                return Err(PolicyError(
                    "housing policy choice rewrites completed phase",
                ));
            }
            if month == self.phases[phase].start {
                state.entry[phase] = self.choice(index, phase);
            }
        }
        state.index = index;
        Ok(())
    }

    pub fn policy(&self, index: usize) -> &ForecastPolicy {
        &self.variants[index].policy
    }
    fn index(&self, current: usize, phase: usize, choice: usize) -> usize {
        if phase == 0 {
            choice * self.width + current % self.width
        } else {
            current / self.width * self.width + choice
        }
    }
    pub fn choice(&self, index: usize, phase: usize) -> usize {
        if phase == 0 {
            index / self.width
        } else {
            index % self.width
        }
    }
    fn affordable(&self, index: usize, phase: usize, m: usize, balance: f64, cash: bool) -> bool {
        self.affordable_revision(index, phase, m, balance, &self.variants[index].policy, cash)
    }
    pub fn choose(
        &self,
        current: usize,
        phase: usize,
        m: usize,
        balance: f64,
        cash: bool,
    ) -> usize {
        self.choose_by(current, phase, |index| {
            Ok(self.affordable(index, phase, m, balance, cash))
        })
        .expect("infallible scheduled affordability")
    }
    fn choose_by(
        &self,
        current: usize,
        phase: usize,
        mut affordable: impl FnMut(usize) -> Result<bool, PolicyError>,
    ) -> Result<usize, PolicyError> {
        let count = self.phases[phase].choices.len();
        for index in (1..count).rev().map(|choice| {
            let selected = self.index(current, phase, choice);
            if phase == 0 {
                let inputs = &self.phases;
                let priority = inputs[0].choices[choice].priority;
                // An office is junior to the already-saved nicer downsize.
                // Lower-priority future upgrades do not block basic housing.
                let future = inputs[1]
                    .choices
                    .iter()
                    .enumerate()
                    .rev()
                    .find(|(_, c)| c.priority <= priority)
                    .map(|(i, _)| i)
                    .unwrap_or(0);
                self.index(selected, 1, future)
            } else {
                selected
            }
        }) {
            if affordable(index)? {
                return Ok(index);
            }
        }
        Ok(self.index(current, phase, 0))
    }

    /// The same discrete choice rule with evaluator-supplied, observed capital
    /// budgets. The callback includes actual sale cash and outstanding debt;
    /// this decision layer never synthesizes a sale from scheduled amortization.
    pub fn select_accounted(
        &self,
        state: &mut State,
        month: usize,
        mut affordable: impl FnMut(usize, usize, bool) -> Result<bool, PolicyError>,
        mut current_funded: impl FnMut(usize) -> Result<bool, PolicyError>,
    ) -> Result<(), PolicyError> {
        for phase in 0..2 {
            let input = &self.phases[phase];
            if month == input.start {
                let base = if phase == 0 {
                    self.index(state.index, 1, 0)
                } else {
                    state.index
                };
                state.index = self.choose_by(base, phase, |i| affordable(i, phase, true))?;
                if phase == 0 {
                    state.index = self.choose_by(state.index, 1, |i| affordable(i, 1, false))?;
                }
                state.entry[phase] = self.choice(state.index, phase);
            }
            if (input.start..input.end).contains(&month)
                && self.choice(state.index, phase) > 0
                && !current_funded(state.index)?
            {
                state.index = self.index(state.index, phase, 0);
            }
        }
        Ok(())
    }

    pub fn affordable_revision(
        &self,
        index: usize,
        phase: usize,
        m: usize,
        balance: f64,
        policy: &ForecastPolicy,
        cash: bool,
    ) -> bool {
        self.affordable_budget(
            index,
            phase,
            m,
            balance,
            policy,
            cash,
            super::CurrentBudget {
                income: policy.forecast.income[m],
                essential: policy.forecast.essential[m],
                flexible: policy.forecast.flexible[m],
            },
        )
    }
    #[allow(clippy::too_many_arguments)]
    pub fn affordable_budget(
        &self,
        index: usize,
        phase: usize,
        m: usize,
        balance: f64,
        policy: &ForecastPolicy,
        cash: bool,
        budget: super::CurrentBudget,
    ) -> bool {
        let npv = &policy.pre[m].npv_approx;
        let liquid = balance + budget.income;
        (!cash || liquid + 1e-6 >= budget.essential)
            && liquid + npv.income_without_current_month + 1e-6
                >= budget.essential
                    + npv.essential_expenses_without_current_month
                    + self.variants[index].reserves[phase][m]
    }
    /// Fast evaluation keeps its declared fixed-rate/flat-price forecast but
    /// settles actual funded debt. No scheduled equity is minted at distress.
    pub fn fast_quote(
        &self,
        index: usize,
        month: usize,
        book: &sim::housing_accounting::Book,
    ) -> (sim::housing_accounting::Month, super::CurrentBudget) {
        let active = self.choice_at(index, month);
        let chosen =
            active.and_then(|(phase, rung, choice)| forecast_home(phase, rung, choice, month));
        let quote = book.prepare(month, forecast_world(), chosen);
        let mut budget = super::CurrentBudget {
            income: self.base.income[month],
            essential: self.base.essential[month],
            flexible: self.base.flexible[month],
        };
        if let Some((phase, _, choice)) = active {
            budget.essential -= phase.choices[0].rent[month];
            if choice.purchase.is_none() {
                budget.essential += choice.rent[month];
            }
        }
        budget.essential += quote.cash_due_usd();
        (quote, budget)
    }
    pub fn observe(&self, state: &mut State, m: usize, essential_paid: f64) {
        let life = self.life(state.index);
        for (i, phase) in self.phases.iter().enumerate() {
            if (phase.start..phase.end).contains(&m) {
                let selected = self.choice(state.index, i);
                let demand = state
                    .observed_demand
                    .filter(|(month, _)| *month == m)
                    .map_or(life.essential[m], |(_, need)| need);
                let funded = essential_paid + 0.01 >= demand * 0.99;
                if funded && selected == state.entry[i] {
                    state.covered[i] += 1;
                }
                if funded && phase.choices[selected].purchase.is_some() {
                    state.owned[i] += 1;
                }
            }
        }
    }
}
fn forecast_world() -> sim::housing_accounting::World {
    sim::housing_accounting::World {
        cad_to_usd: 1.,
        house_return: 0.,
        government_annual_rate: ((1.0_f64 + 0.045).powf(1. / 12.) - 1.) * 12.,
    }
}
fn forecast_home(
    phase: &Phase,
    rung: usize,
    choice: &Choice,
    month: usize,
) -> Option<sim::housing_accounting::HomeChoice> {
    use domain::{currency::Currency, time::Date};
    use sim::mortgage::{Mortgage, RateConvention};
    choice
        .purchase
        .as_ref()
        .map(|buy| sim::housing_accounting::HomeChoice {
            key: format!("{}:r{rung}", phase.id),
            price_cad: buy.price,
            carrying_cad: buy.carrying,
            closing_cad: buy.price * buy.closing,
            selling_fraction: buy.selling,
            service_cad: choice.rent[month],
            rate_spread: 0.,
            mortgage: Mortgage::new(
                Currency::from_f64(buy.principal()),
                buy.amortization,
                buy.amortization,
                RateConvention::Monthly,
                Date::from_ymd(2000, 1, 1).unwrap(),
            ),
        })
}
pub fn apply(life: &mut Forecast, phase: &Phase, selected: usize) {
    use sim::housing_accounting::Book;
    let choice = &phase.choices[selected];
    if choice.purchase.is_some() {
        // The forecast uses the existing fixed 4.5% effective real assumption.
        // Its USD price frame is represented at parity in the same transaction
        // book used by native CAD accounting. These projected receipts do not
        // post cash or certify that a future payment has actually been funded.
        let world = forecast_world();
        let mut book = Book::default();
        for m in 0..=phase.end.min(life.income.len().saturating_sub(1)) {
            let occupied = (phase.start..phase.end).contains(&m);
            let home = occupied
                .then(|| forecast_home(phase, selected, choice, m))
                .flatten();
            let month = book.prepare(m, world, home);
            let cost = month.cash_due_usd();
            let (next, receipt) = month.settle(cost);
            book = next;
            if occupied {
                life.essential[m] -= phase.choices[0].rent[m];
            }
            life.essential[m] += receipt.cash_cost_usd;
            life.income[m] += receipt.sale_proceeds_usd;
        }
    } else {
        for m in phase.start..phase.end {
            life.essential[m] += choice.rent[m] - phase.choices[0].rent[m];
        }
    }
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct State {
    pub index: usize,
    pub entry: [usize; 2],
    pub covered: [usize; 2],
    pub owned: [usize; 2],
    pub(crate) observed_demand: Option<(usize, f64)>,
}
impl State {
    pub fn new(engine: &Engine) -> Self {
        Self {
            index: engine.initial,
            entry: [0; 2],
            covered: [0; 2],
            owned: [0; 2],
            observed_demand: None,
        }
    }
}

impl Engine {
    pub(super) fn validate_saved_state(
        &self,
        state: &State,
        last_month: Option<usize>,
    ) -> Result<(), PolicyError> {
        if state.index >= self.variants.len()
            || state.observed_demand.is_some_and(|(m, amount)| {
                last_month.is_none_or(|last| m > last) || !amount.is_finite() || amount < 0.
            })
        {
            return Err(PolicyError("invalid archived housing choice or demand"));
        }
        for (i, phase) in self.phases.iter().enumerate() {
            let elapsed =
                last_month.map_or(0, |m| (m + 1).min(phase.end).saturating_sub(phase.start));
            if state.entry[i] >= phase.choices.len()
                || state.covered[i] > elapsed
                || state.owned[i] > elapsed
            {
                return Err(PolicyError(
                    "archived housing progress exceeds observed months",
                ));
            }
        }
        if last_month.is_none() && *state != State::new(self) {
            return Err(PolicyError(
                "unstarted housing policy has changed commitments",
            ));
        }
        Ok(())
    }
}
