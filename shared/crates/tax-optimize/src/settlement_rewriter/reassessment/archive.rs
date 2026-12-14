//! Preserve the original-year reassessment chain and unconsumed differences.
use super::*;
use serde::{Deserialize, Serialize};

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SavedYear {
    before: crate::threader::archive::Archive,
    context: TaxYearContext,
    indices: TableIndices,
    assessment: Assessment,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::settlement_rewriter) struct Archive {
    years: Vec<(i32, SavedYear)>,
    pending: BTreeMap<i32, Revision>,
}
impl History {
    pub(in crate::settlement_rewriter) fn archive(&self) -> Result<Archive, &'static str> {
        Ok(Archive {
            years: self
                .years
                .iter()
                .map(|(y, r)| {
                    Ok((
                        *y,
                        SavedYear {
                            before: r.before.archive()?,
                            context: r.context.clone(),
                            indices: r.indices,
                            assessment: r.assessment.clone(),
                        },
                    ))
                })
                .collect::<Result<_, &'static str>>()?,
            pending: self.pending.clone(),
        })
    }
}
impl Archive {
    pub(in crate::settlement_rewriter) fn years(&self) -> BTreeSet<i32> {
        self.years.iter().map(|(y, _)| *y).collect()
    }
    pub(in crate::settlement_rewriter) fn restore(
        &self,
        cache: &NominalSettlementCache,
        live: &NominalYearThreader,
        index: tax::numeraire::AnnualOpeningTableIndex,
        prices: &crate::nominal_cache::IncomeValuations,
        amended: &BTreeMap<i32, TableIndices>,
    ) -> Result<History, String> {
        if live.archive()?.years() != self.years.iter().map(|(y, _)| *y).collect::<Vec<_>>() {
            return Err("archived assessment years differ from live settlement history".into());
        }
        let mut result = History::default();
        let mut prior: Option<NominalYearThreader> = None;
        let mut last_year = None;
        for (year, saved) in &self.years {
            // Validate the prerequisites before calling the canonical index
            // policy, whose normal execution contract asserts them.
            let expected = amended.get(year).copied().or_else(|| {
                index
                    .can_index(*year, prices)
                    .then(|| index.index(*year, prices))
            });
            if expected != Some(saved.indices) {
                return Err(
                    "archived assessment indices differ from the known table policy".into(),
                );
            }
            if *year != saved.context.year
                || saved.context.cutoff.year() < *year
                || last_year.is_some_and(|last| *year <= last)
            {
                return Err("invalid archived assessment year or cutoff".into());
            }
            if let Some(previous) = &prior {
                if previous.archive()? != saved.before {
                    return Err("archived annual carryforward chain differs".into());
                }
            }
            let before = saved.before.restore()?;
            let mut next = before.clone();
            let (us, ca) = cache.recorded_year(*year);
            let c = &saved.context;
            let settlement = next
                .settle_with_payment(
                    &us,
                    &ca,
                    &c.terminal_members,
                    c.filing,
                    c.fx,
                    saved.indices,
                    c.native_payment(cache).map_err(|e| e.to_string())?,
                )
                .map_err(|e| e.to_string())?;
            let assessment = Assessment::from_nominal(
                &settlement,
                us.as_nominal(),
                ca.into_values().map(|r| r.as_nominal().clone()),
                c.fx,
            );
            if assessment != saved.assessment {
                return Err("archived assessment differs from recorded annual inputs".into());
            }
            result.record(before, c.clone(), saved.indices, assessment);
            prior = Some(next);
            last_year = Some(*year);
        }
        if let Some(last) = prior {
            if last.archive()? != live.archive()? {
                return Err("live carryforwards differ from last archived assessment".into());
            }
        }
        for (year, revision) in &self.pending {
            if result
                .years
                .get(year)
                .is_none_or(|r| r.assessment != revision.after)
                || revision.before == revision.after
            {
                return Err("invalid archived pending reassessment".into());
            }
        }
        result.pending = self.pending.clone();
        Ok(result)
    }
}
