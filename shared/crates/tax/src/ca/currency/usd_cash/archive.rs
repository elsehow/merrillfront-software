//! Exact persistence of an already admitted USD cash ledger. Restoration
//! checks accounting consistency; it does not establish historical cost,
//! ownership or tax eligibility. Callers must bind the archive to its evidence.
use super::*;

/// Preserve the stored per-unit cost, including Decimal rounding, rather than
/// reconstructing it by dividing total cost by units a second time.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    custody: Vec<(AccountId, Held)>,
    pools: Vec<(MemberId, String, ExactUnits, Decimal)>,
}

impl Book {
    /// Persists the admitted ITA §39(1.1) currency ledger and ITA §47 pooled cost.
    pub fn archive(&self) -> Archive {
        Archive {
            schema_version: 3,
            custody: self.accounts().collect(),
            pools: self.costs.checkpoint_pools(),
        }
    }
}

impl Archive {
    /// Restores ITA §39(1.1) / §47 accounting state without establishing source cost.
    pub fn restore(&self) -> Result<Book, &'static str> {
        if !matches!(self.schema_version, 1..=3) {
            return Err("unsupported USD cash archive version");
        }
        let costs = AcbProjection::from_checkpoint_pools(&self.pools)?;
        let mut custody = BTreeMap::new();
        let mut totals = BTreeMap::<MemberId, ExactUnits>::new();
        for (account, held) in &self.custody {
            if (self.schema_version < 3 && held.units.amount().to_decimal().is_none())
                || custody.insert(*account, held.clone()).is_some()
            {
                return Err("invalid or duplicate archived USD custody");
            }
            let total = totals.entry(held.owner).or_default();
            *total = total.add(&held.units.amount());
        }
        for (owner, property, units, _) in &self.pools {
            if property != PROPERTY || totals.remove(owner).unwrap_or_default() != *units {
                return Err("archived USD pools differ from custody");
            }
        }
        // A sourced zero opening balance need not have an ACB pool yet. A
        // fully disposed or transferred pool may also remain with zero units.
        if totals.values().any(|units| !units.is_zero()) {
            return Err("archived USD custody lacks its pool");
        }
        Ok(Book { custody, costs })
    }
}
