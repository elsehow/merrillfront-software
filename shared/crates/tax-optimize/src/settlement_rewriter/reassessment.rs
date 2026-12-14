//! Replay corrected annual inputs through the canonical settlement engine.
//! A checkpoint is pre-year carryforward state, not a second tax formula.
//! Use the recorded facts, terminal and filing policy and the latest known
//! table index for each affected year.
use super::ledger::{Assessment, TaxYearContext};
use crate::{nominal_cache::NominalSettlementCache, threader::NominalYearThreader};
use std::collections::{BTreeMap, BTreeSet};
use tax::numeraire::TableIndices;
pub(super) mod archive;

#[derive(Clone)]
struct Record {
    before: NominalYearThreader,
    context: TaxYearContext,
    indices: TableIndices,
    assessment: Assessment,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Revision {
    pub before: Assessment,
    pub after: Assessment,
}

#[derive(Clone, Default)]
pub(super) struct History {
    years: BTreeMap<i32, Record>,
    pending: BTreeMap<i32, Revision>,
}

impl History {
    pub fn matches_native_tax_evidence(
        &self,
        evidence: Option<&BTreeMap<i32, tax::engine::native::TaxEvidence>>,
    ) -> bool {
        self.years.iter().all(|(year, record)| match evidence {
            Some(evidence) => evidence
                .get(year)
                .is_some_and(|expected| record.context.native_evidence.as_ref() == Some(expected)),
            None => record.context.native_evidence.is_none(),
        })
    }

    pub fn record(
        &mut self,
        before: NominalYearThreader,
        context: TaxYearContext,
        indices: TableIndices,
        assessment: Assessment,
    ) {
        assert!(
            !self.years.contains_key(&context.year),
            "year already assessed"
        );
        self.years.insert(
            context.year,
            Record {
                before,
                context,
                indices,
                assessment,
            },
        );
    }

    pub fn take_revisions(&mut self) -> BTreeMap<i32, Revision> {
        std::mem::take(&mut self.pending)
    }

    pub fn has_revisions(&self) -> bool {
        !self.pending.is_empty()
    }

    /// Atomic across every affected year: a rejected later return cannot
    /// consume a donation vintage or loss bank in an earlier year on retry.
    pub fn replay(
        &mut self,
        changed: &BTreeSet<i32>,
        amended: &BTreeMap<i32, TableIndices>,
        cache: &NominalSettlementCache,
        live: &mut NominalYearThreader,
    ) -> Result<(), crate::settle::SettleError> {
        let revised_inputs = changed
            .iter()
            .find(|year| self.years.contains_key(year))
            .copied();
        let revised_tables = amended.iter().find_map(|(&year, &indices)| {
            self.years
                .get(&year)
                .filter(|old| old.indices != indices)
                .map(|_| year)
        });
        let Some(first) = revised_inputs.into_iter().chain(revised_tables).min() else {
            return Ok(());
        };
        let mut threader = self.years[&first].before.clone();
        let mut records = Vec::new();
        for (&year, old) in self.years.range(first..) {
            let before = threader.clone();
            let (us, ca) = cache.recorded_year(year);
            let c = &old.context;
            let indices = amended.get(&year).copied().unwrap_or(old.indices);
            let settlement = threader.settle_with_payment(
                &us,
                &ca,
                &c.terminal_members,
                c.filing,
                c.fx,
                indices,
                c.native_payment(cache)?,
            )?;
            let assessment = Assessment::from_nominal(
                &settlement,
                us.as_nominal(),
                ca.into_values().map(|r| r.as_nominal().clone()),
                c.fx,
            );
            if c.native_evidence.is_some() && assessment != old.assessment {
                return Err(crate::settle::SettleError::InvalidNominalReturns(
                    "revised native liability requires dated evidence for the additional payment or refund",
                ));
            }
            records.push((year, before, indices, assessment));
        }
        for (year, before, indices, assessment) in records {
            let record = self.years.get_mut(&year).unwrap();
            if record.assessment != assessment {
                self.pending
                    .entry(year)
                    .and_modify(|r| r.after = assessment.clone())
                    .or_insert_with(|| Revision {
                        before: record.assessment.clone(),
                        after: assessment.clone(),
                    });
            }
            record.before = before;
            record.indices = indices;
            record.assessment = assessment;
        }
        self.pending
            .retain(|_, revision| revision.before != revision.after);
        *live = threader;
        Ok(())
    }
}
