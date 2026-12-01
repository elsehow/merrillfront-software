//! All five native sampler states at one completed boundary. This does not
//! select a new world or infer observed history. The complete checkpoint must
//! authenticate its bytes and bind the same engine, datasets, policy and log.
use super::*;

impl crate::runner::checkpoint::CheckpointChain for JointMCSamplerChain {
    type Archive = Archive;
    fn capture(
        &self,
        state: &JointMCPathState,
        context: &crate::runner::checkpoint::Context<'_>,
    ) -> Result<Archive, String> {
        self.archive_state(state, context.binding, context.seed, context.last_turn)
            .map_err(str::to_owned)
    }
    fn restore(
        &self,
        saved: &Archive,
        context: &crate::runner::checkpoint::Context<'_>,
    ) -> Result<JointMCPathState, String> {
        self.restore_state(saved, context.binding, context.seed, context.last_turn)
            .map_err(str::to_owned)
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    continuation_binding: String,
    seed: u64,
    last_turn: Option<Timestamp>,
    state: JointMCPathState,
}

impl JointMCSamplerChain {
    pub fn archive_state(
        &self,
        state: &JointMCPathState,
        binding: &str,
        seed: u64,
        last_turn: Option<Timestamp>,
    ) -> Result<Archive, &'static str> {
        let saved = Archive {
            schema_version: 1,
            continuation_binding: binding.into(),
            seed,
            last_turn,
            state: state.clone(),
        };
        self.restore_state(&saved, binding, seed, last_turn)?;
        Ok(saved)
    }

    /// Restore all pre-draws and live hazard state, never call init_path again.
    /// Binding identifies the unchanged source configuration; it is not itself
    /// authentication of arbitrary supplied state bytes.
    pub fn restore_state(
        &self,
        saved: &Archive,
        binding: &str,
        seed: u64,
        last_turn: Option<Timestamp>,
    ) -> Result<JointMCPathState, &'static str> {
        if saved.schema_version != 1
            || binding.len() != 64
            || !binding.bytes().all(|c| c.is_ascii_hexdigit())
            || saved.continuation_binding != binding
            || saved.seed != seed
            || saved.last_turn != last_turn
        {
            return Err("joint sampler archive binding, seed or boundary differs");
        }
        self.market
            .validate_checkpoint(&saved.state.market, seed, last_turn)?;
        for episode in saved.state.disability.episodes_by_member.values().flatten() {
            if !episode.residual_loss_fraction.is_finite()
                || !(0.0..=1.0).contains(&episode.residual_loss_fraction)
                || episode
                    .onset_month
                    .checked_add(episode.duration_months)
                    .is_none()
            {
                return Err("invalid archived disability episode");
            }
        }
        saved.state.unemployment.validate_checkpoint()?;
        saved.state.forced_move.validate_checkpoint()?;
        Ok(saved.state.clone())
    }
}
