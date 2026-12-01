use super::*;
use serde::Deserialize;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Stored<CA, SA, RA> {
    pub schema_version: u32,
    pub binding: String,
    pub configuration: String,
    pub next: usize,
    pub terminated: bool,
    pub seed: u64,
    pub security_rows: Option<Vec<u32>>,
    pub events: Vec<EventEnvelope>,
    pub portfolio: crate::portfolio_state::archive::Archive,
    pub cashflow_horizon: domain::time::Date,
    pub had_nominal_flows: bool,
    pub tax: TaxState,
    pub horizon: TimeRange,
    pub event_id_counter: u64,
    pub rebalance: RebalanceState,
    pub trailing_equity: TrailingEquityWindow,
    pub price_level: f64,
    pub currency: Option<crate::currency_accounting::archive::Archive>,
    pub realized_price_levels: Vec<(YearMonth, rust_decimal::Decimal)>,
    pub active_annuities: Vec<ActiveAnnuity>,
    pub chain: CA,
    pub strategy: SA,
    pub rewriter: RA,
    pub strategy_actor: Actor,
    pub runner_actor: Actor,
    pub snapshot_actor: Actor,
}
impl<CA: Serialize, SA: Serialize, RA: Serialize> Stored<CA, SA, RA> {
    pub(super) fn capture<C, St, R>(
        session: &PathSession<'_, C, St, R>,
        context: &Context<'_>,
    ) -> Result<Self, String>
    where
        C: CheckpointChain<Archive = CA>,
        St: CheckpointStrategy<Archive = SA>,
        R: CheckpointRewriter<Archive = RA>,
    {
        // Exhaustive destructuring makes new runner state a compiler-visible
        // persistence decision. Derived projections/read caches alone replay.
        let PathCtx {
            seed,
            security_rows,
            log,
            states,
            market: _,
            household: _,
            tax,
            preferences,
            horizon,
            event_id_counter,
            rebalance,
            trailing_equity,
            price_level,
            currency,
            realized_price_levels,
            active_annuities,
            live_salary_index: _,
            chain_state,
            strategy_state,
            strategy_actor,
            runner_actor,
            snapshot_actor,
            withholding_rates: _,
        } = &session.path;
        if *preferences != PreferenceSnapshot::default() {
            return Err("runner preference producer has no checkpoint contract".into());
        }
        let saved = Self {
            schema_version: 1,
            binding: context.binding.into(),
            configuration: session.runner.checkpoint_configuration::<R>()?,
            next: session.next,
            terminated: session.terminated,
            seed: *seed,
            security_rows: security_rows.clone(),
            events: log.iter().cloned().collect(),
            portfolio: states.portfolio.archive()?,
            cashflow_horizon: states.cashflow.continuation_horizon(),
            had_nominal_flows: states.cashflow.has_nominal_flows(),
            tax: tax.clone(),
            horizon: *horizon,
            event_id_counter: *event_id_counter,
            rebalance: rebalance.clone(),
            trailing_equity: trailing_equity.clone(),
            price_level: *price_level,
            currency: currency.as_ref().map(|c| c.archive()),
            realized_price_levels: realized_price_levels
                .iter()
                .map(|(k, v)| (*k, *v))
                .collect(),
            active_annuities: active_annuities.clone(),
            chain: session.runner.chain.capture(chain_state, context)?,
            strategy: session.runner.strategy.capture(
                strategy_state,
                &states.portfolio,
                context,
            )?,
            rewriter: session.rewriter.capture(context)?,
            strategy_actor: strategy_actor.clone(),
            runner_actor: runner_actor.clone(),
            snapshot_actor: snapshot_actor.clone(),
        };
        saved.validate(session.runner)?;
        Ok(saved)
    }
    pub(super) fn validate<C: SamplerChain, St: Strategy>(
        &self,
        runner: &MCRunner<C, St>,
    ) -> Result<(), String> {
        if !self.price_level.is_finite()
            || self.price_level <= 0.
            || !self.trailing_equity.valid_checkpoint(self.next)
            || self.rebalance.band != runner.rebalance_band
            || self.rebalance.cadence_months != runner.rebalance_cadence_months
            || self.strategy_actor != Actor::System(SystemActor::Strategy(runner.strategy.id()))
            || self.runner_actor != Actor::System(SystemActor::Other("spousal-rollover".into()))
            || self.snapshot_actor != Actor::System(SystemActor::Other("net-worth-snapshot".into()))
        {
            return Err("invalid checkpoint runner clocks or actors".into());
        }
        let mut seen = BTreeSet::new();
        for (month, level) in &self.realized_price_levels {
            if !seen.insert(*month) || *level <= rust_decimal::Decimal::ZERO {
                return Err("invalid checkpoint realized prices".into());
            }
        }
        let expected_months: BTreeSet<_> = runner
            .turns
            .iter()
            .take(self.next)
            .map(|t| YearMonth::from_date(t.date()))
            .collect();
        let closing = self
            .realized_price_levels
            .iter()
            .max_by_key(|(m, _)| m)
            .map_or(rust_decimal::Decimal::ONE, |(_, v)| *v);
        if seen != expected_months
            || rust_decimal::Decimal::from_f64_retain(self.price_level) != Some(closing)
        {
            return Err("checkpoint closing prices differ from its completed turns".into());
        }
        if self.active_annuities.iter().any(|a| {
            !a.basis_recovered.is_finite()
                || a.basis_recovered < 0.
                || a.per_year_exclusion_fractions
                    .iter()
                    .any(|p| !p.is_finite() || !(0.0..=1.0).contains(p))
        }) {
            return Err("invalid checkpoint annuity clock".into());
        }
        if self
            .tax
            .forecast
            .as_ref()
            .and_then(|t| t.cashflows.as_ref())
            .is_some_and(|c| {
                c.income
                    .iter()
                    .chain(&c.essential)
                    .chain(&c.flexible)
                    .chain(c.housing_expenses.values().flatten())
                    .any(|v| !v.is_finite())
            })
        {
            return Err("invalid checkpoint forecast".into());
        }
        match (&self.security_rows, &runner.security_risk) {
            (None, None) => {}
            (Some(rows), Some(model))
                if rows.len()
                    == runner.turns.last().map_or(0, |last| {
                        last.months_since(self.horizon.start_at) as usize + 1
                    })
                    && rows.iter().all(|r| (*r as usize) < model.months.len()) => {}
            _ => return Err("checkpoint security calendar differs".into()),
        }
        Ok(())
    }
}
