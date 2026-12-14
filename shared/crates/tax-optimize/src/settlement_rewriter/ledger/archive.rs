//! Complete nominal ledger component. Cached inputs, assessed carryforwards and
//! reassessment history restore together through their existing native engines.
use super::*;
use serde::{Deserialize, Serialize};

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::settlement_rewriter) struct Archive {
    schema_version: u32,
    cache: crate::nominal_cache::archive::Archive,
    threader: crate::threader::archive::Archive,
    prices: Vec<(YearMonth, CashflowValuation)>,
    index: AnnualOpeningTableIndex,
    history: super::super::reassessment::archive::Archive,
}
impl Ledger {
    pub(in crate::settlement_rewriter) fn recording(
        banks: BTreeMap<MemberId, CaLossCarryforward>,
        carry: UsCapitalLossCarryover,
        index: AnnualOpeningTableIndex,
    ) -> Self {
        Self::Nominal {
            cache: NominalSettlementCache::new_recording(banks.keys().copied().collect()),
            threader: NominalYearThreader::new_recording(banks, carry),
            prices: BTreeMap::new(),
            index,
            history: Default::default(),
        }
    }
    pub(in crate::settlement_rewriter) fn archive(&self) -> Result<Archive, &'static str> {
        let Self::Nominal {
            cache,
            threader,
            prices,
            index,
            history,
        } = self
        else {
            return Err("continuation archive requires nominal accounting");
        };
        Ok(Archive {
            schema_version: 1,
            cache: cache.archive()?,
            threader: threader.archive()?,
            prices: prices.iter().map(|(m, p)| (*m, *p)).collect(),
            index: *index,
            history: history.archive()?,
        })
    }
}
impl Archive {
    pub(in crate::settlement_rewriter) fn assessed_years(&self) -> BTreeSet<i32> {
        self.history.years()
    }
    pub(in crate::settlement_rewriter) fn restore(
        &self,
        log: &EventLog,
        amendments: &[TableAmendment],
    ) -> Result<Ledger, String> {
        if self.schema_version != 1 || !self.index.valid() {
            return Err("unsupported nominal ledger archive version".into());
        }
        let mut prices = BTreeMap::new();
        for (month, price) in &self.prices {
            if prices.insert(*month, *price).is_some() {
                return Err("duplicate archived ledger price month".into());
            }
        }
        self.cache
            .validate_ledger(&self.threader.members(), &prices)?;
        let cache = self.cache.restore(log)?;
        let threader = self.threader.restore()?;
        let amended = prices
            .last_key_value()
            .map_or_else(BTreeMap::new, |(&month, _)| {
                table_amendment::known_indices(amendments, month)
            });
        let history = self
            .history
            .restore(&cache, &threader, self.index, &prices, &amended)?;
        Ok(Ledger::Nominal {
            cache,
            threader,
            history,
            prices,
            index: self.index,
        })
    }
    pub(in crate::settlement_rewriter) fn index(&self) -> AnnualOpeningTableIndex {
        self.index
    }
    pub(in crate::settlement_rewriter) fn opening(&self) -> crate::threader::archive::Archive {
        self.threader.opening()
    }
}

#[cfg(test)]
mod tests;
