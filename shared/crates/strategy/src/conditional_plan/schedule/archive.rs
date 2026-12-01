//! Native decision cursor. Actual housing belongs to the funded native book.
use super::*;

#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::conditional_plan) struct Archive {
    source: Option<usize>,
    last_month: Option<usize>,
    housing: Option<housing::State>,
    reference: super::super::reference::archive::Archive,
}
impl State {
    pub(in crate::conditional_plan) fn native_archive(&self) -> Result<Archive, PolicyError> {
        if self.fast_housing_book != Default::default() {
            return Err(PolicyError(
                "fast housing state is not a native continuation",
            ));
        }
        Ok(Archive {
            source: self.source,
            last_month: self.last_month,
            housing: self.housing.clone(),
            reference: self.reference.archive(),
        })
    }
}
impl Archive {
    pub(in crate::conditional_plan) fn last_month(&self) -> Option<usize> {
        self.last_month
    }
    pub(in crate::conditional_plan) fn restore(
        &self,
        schedule: &Schedule<'_>,
        reference: &super::super::reference::Mode,
    ) -> Result<State, PolicyError> {
        let month = self.last_month.unwrap_or(0);
        if month >= schedule.horizon_months()
            || self.source != active_segment(&schedule.shared, month, |s| s.until)
        {
            return Err(PolicyError(
                "archived decision cursor differs from conditional source schedule",
            ));
        }
        match (schedule.actor(self.source).housing, &self.housing) {
            (None, None) => {}
            (Some(engine), Some(state)) => engine.validate_saved_state(state, self.last_month)?,
            _ => return Err(PolicyError("archived housing policy scope differs")),
        }
        Ok(State {
            source: self.source,
            last_month: self.last_month,
            housing: self.housing.clone(),
            fast_housing_book: Default::default(),
            reference: self.reference.restore(
                reference,
                self.last_month.map_or(0, |m| m + 1),
                |m| schedule.source_index(m),
            )?,
        })
    }
}
