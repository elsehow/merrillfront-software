//! Durable complete-turn continuation of the native runner. A caller supplies
//! the independently retained artifact digest and engine/dataset/policy/input
//! binding. These are consistency checks, not authentication of arbitrary
//! user-supplied files, and do not admit observed history or a changed policy.
use super::*;
use serde::{Serialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};
use std::{cell::RefCell, collections::BTreeSet};

mod rewriter;
mod stored;
pub use rewriter::ErasedRewriter;
use stored::Stored;

/// Optional persistence contracts. There is deliberately no blanket serde
/// implementation: each financial component must enforce its own invariants.
pub trait CheckpointChain: SamplerChain {
    type Archive: Serialize + DeserializeOwned;
    fn capture(
        &self,
        state: &Self::PathState,
        context: &Context<'_>,
    ) -> Result<Self::Archive, String>;
    fn restore(
        &self,
        saved: &Self::Archive,
        context: &Context<'_>,
    ) -> Result<Self::PathState, String>;
}
pub trait CheckpointStrategy: Strategy {
    type Archive: Serialize + DeserializeOwned;
    fn capture(
        &self,
        state: &Self::PathState,
        portfolio: &PortfolioState,
        context: &Context<'_>,
    ) -> Result<Self::Archive, String>;
    fn restore(
        &self,
        saved: &Self::Archive,
        portfolio: &PortfolioState,
        context: &Context<'_>,
    ) -> Result<Self::PathState, String>;
}
pub trait CheckpointRewriter: ActionRewriter {
    type Archive: Serialize + DeserializeOwned;
    fn capture(&self, context: &Context<'_>) -> Result<Self::Archive, String>;
    /// Must leave self unchanged on failure. The runner calls this last, after
    /// every other component has been restored and validated into local state.
    fn restore(
        &mut self,
        saved: &Self::Archive,
        log: &EventLog,
        context: &Context<'_>,
    ) -> Result<(), String>;
}

pub struct Context<'a> {
    pub binding: &'a str,
    pub seed: u64,
    pub last_turn: Option<Timestamp>,
    pub previous_turn: Option<Timestamp>,
    /// Terminal death may skip the last policy decision while accounting still
    /// completes that turn. The policy cursor then remains at previous_turn.
    pub terminated: bool,
}

/// Keep the digest in the caller's trusted run manifest, separately from the
/// bytes. Reading an adjacent untrusted digest is not source authentication.
pub struct Checkpoint {
    bytes: Vec<u8>,
    sha256: String,
}
impl Checkpoint {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn sha256(&self) -> &str {
        &self.sha256
    }
}
fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn valid_binding(binding: &str) -> bool {
    binding.len() == 64 && binding.bytes().all(|c| c.is_ascii_hexdigit())
}

impl<C: CheckpointChain, St: CheckpointStrategy, R: CheckpointRewriter> PathSession<'_, C, St, R> {
    pub fn checkpoint(&self, binding: &str) -> Result<Checkpoint, String> {
        if self.poisoned || !valid_binding(binding) {
            return Err("checkpoint requires a healthy complete turn and bound identity".into());
        }
        let context = Context {
            binding,
            seed: self.path.seed,
            last_turn: self.next.checked_sub(1).map(|i| self.runner.turns[i]),
            previous_turn: self.next.checked_sub(2).map(|i| self.runner.turns[i]),
            terminated: self.terminated,
        };
        let saved = Stored::capture(self, &context)?;
        let bytes = serde_json::to_vec(&saved).map_err(|e| e.to_string())?;
        Ok(Checkpoint {
            sha256: digest(&bytes),
            bytes,
        })
    }
}

impl<C: CheckpointChain, St: CheckpointStrategy> MCRunner<C, St> {
    /// Restore without calling init_path, re-adopting the wealth reference,
    /// drawing random worlds, or re-emitting opening accounting events.
    pub fn restore_path_with_rewriter<'r, R: CheckpointRewriter>(
        &'r self,
        bytes: &[u8],
        expected_sha256: &str,
        binding: &str,
        rewriter: &'r mut R,
    ) -> Result<PathSession<'r, C, St, R>, String> {
        if !valid_binding(binding) || digest(bytes) != expected_sha256 {
            return Err("checkpoint bytes or continuation identity differ".into());
        }
        let saved: Stored<C::Archive, St::Archive, R::Archive> =
            serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        if saved.schema_version != 1
            || saved.binding != binding
            || saved.configuration != self.checkpoint_configuration::<R>()?
            || saved.next > self.turns.len()
            || (saved.terminated && saved.next == 0)
            || saved.horizon.len_months as usize != self.turns.len()
            || self
                .turns
                .first()
                .is_some_and(|t| *t != saved.horizon.start_at)
        {
            return Err("checkpoint runner, horizon or completed boundary differs".into());
        }
        let context = Context {
            binding,
            seed: saved.seed,
            last_turn: saved.next.checked_sub(1).map(|i| self.turns[i]),
            previous_turn: saved.next.checked_sub(2).map(|i| self.turns[i]),
            terminated: saved.terminated,
        };
        saved.validate(self)?;
        let mut log = EventLog::in_memory();
        let mut seen = BTreeSet::new();
        for event in saved.events {
            if !seen.insert(event.id) {
                return Err("duplicate checkpoint event identity".into());
            }
            log.append(event).map_err(|e| e.to_string())?;
        }
        if saved.event_id_counter == u64::MAX
            || seen.contains(&EventId::from_path_local(
                saved.seed,
                saved.event_id_counter,
            ))
        {
            return Err("checkpoint next event identity is unavailable".into());
        }
        let portfolio = saved
            .portfolio
            .restore(self.initial_portfolio_state.original_acquisition_history())?;
        let states = SimStates {
            accounts: events::project(&log, &portfolio::AccountProjection, None)
                .map_err(|e| e.to_string())?,
            portfolio,
            cashflow: CashflowState::restore_projection(
                &log,
                saved.cashflow_horizon,
                saved.had_nominal_flows,
            )?,
        };
        let market = MarketState::from_log(&log);
        let household = HouseholdSnapshot::from_log(&log).map_err(|e| e.to_string())?;
        if saved.terminated && household.n_alive_members() != 0 {
            return Err("terminal checkpoint still has a living household".into());
        }
        let currency = match (saved.currency.as_ref(), self.currency_policy) {
            (Some(clock), Some(policy)) => {
                Some(clock.restore(policy, saved.next, &saved.horizon, saved.price_level)?)
            }
            (None, None) => None,
            _ => return Err("checkpoint currency policy differs".into()),
        };
        let realized_price_levels = saved.realized_price_levels.into_iter().collect();
        if let Some(clock) = &currency {
            if saved.next > 0
                && clock.path
                    != crate::currency_accounting::CurrencyPath::replay(
                        &log,
                        &realized_price_levels,
                        clock.path.policy,
                    )?
            {
                return Err("checkpoint currency clock differs from source history".into());
            }
        }
        let chain_state = self.chain.restore(&saved.chain, &context)?;
        let strategy_state = self
            .strategy
            .restore(&saved.strategy, &states.portfolio, &context)?;
        let path = PathCtx {
            seed: saved.seed,
            security_rows: saved.security_rows,
            log,
            states,
            market,
            household,
            tax: saved.tax,
            preferences: PreferenceSnapshot::default(),
            horizon: saved.horizon,
            event_id_counter: saved.event_id_counter,
            rebalance: saved.rebalance,
            trailing_equity: saved.trailing_equity,
            price_level: saved.price_level,
            currency,
            realized_price_levels,
            active_annuities: saved.active_annuities,
            // This is only an event-log read cache. Its canonical lazy advance
            // rebuilds from the retained log before the first salary read.
            live_salary_index: RefCell::new(Default::default()),
            chain_state,
            strategy_state,
            strategy_actor: saved.strategy_actor,
            runner_actor: saved.runner_actor,
            snapshot_actor: saved.snapshot_actor,
            withholding_rates: self.withholding_rates.as_ref(),
        };
        rewriter.restore(&saved.rewriter, &path.log, &context)?;
        Ok(PathSession {
            runner: self,
            rewriter,
            path,
            next: saved.next,
            terminated: saved.terminated,
            poisoned: false,
        })
    }

    fn checkpoint_configuration<R: CheckpointRewriter>(&self) -> Result<String, String> {
        // Component-owned datasets/closures must additionally be identified by
        // the external binding. All runner-owned configuration is checked here.
        let bytes = serde_json::to_vec(&(
            std::any::type_name::<(C, St, R)>(),
            &self.turns,
            self.initial_portfolio_state.archive()?,
            self.currency_policy,
            self.cash_buffer,
            self.rebalance_band,
            self.rebalance_cadence_months,
            self.withdrawal_sourcing,
            &self.snapshot_months,
            self.coalesce_lots,
            &self.withholding_rates,
            self.emit_foreign_dividends,
            &self.security_risk,
            self.sell_emission,
        ))
        .map_err(|e| e.to_string())?;
        Ok(digest(&bytes))
    }
}

impl CheckpointStrategy for NoStrategy {
    type Archive = ();
    fn capture(&self, _: &(), _: &PortfolioState, _: &Context<'_>) -> Result<(), String> {
        Ok(())
    }
    fn restore(&self, _: &(), _: &PortfolioState, _: &Context<'_>) -> Result<(), String> {
        Ok(())
    }
}
impl CheckpointRewriter for IdentityRewriter {
    type Archive = ();
    fn capture(&self, _: &Context<'_>) -> Result<(), String> {
        Ok(())
    }
    fn restore(&mut self, _: &(), _: &EventLog, _: &Context<'_>) -> Result<(), String> {
        Ok(())
    }
}

#[cfg(test)]
mod tests;
