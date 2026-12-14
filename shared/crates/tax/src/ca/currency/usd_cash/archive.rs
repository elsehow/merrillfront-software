//! Exact persistence of an already admitted USD cash ledger. Restoration
//! checks accounting consistency; it does not establish historical cost,
//! ownership or tax eligibility. Callers must bind the archive to its evidence.
use super::*;

/// Preserve the book's cost representation, including any aggregate basis
/// posted by a cents exchange.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    custody: Vec<(AccountId, Held)>,
    pools: Vec<(MemberId, String, ExactUnits, Decimal)>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    aggregate_basis: BTreeMap<MemberId, Currency<CAD>>,
}

impl Book {
    /// Persists the admitted ITA §39(1.1) currency ledger and ITA §47 pooled cost.
    pub fn archive(&self) -> Archive {
        let pools = self.costs.checkpoint_pools();
        let aggregate_basis: BTreeMap<_, _> = pools
            .iter()
            .filter_map(|(owner, property, _, _)| {
                Some((*owner, self.costs.aggregate_basis(*owner, property)?))
            })
            .collect();
        Archive {
            schema_version: if aggregate_basis.is_empty() { 3 } else { 4 },
            custody: self.accounts().collect(),
            pools,
            aggregate_basis,
        }
    }
}

impl Archive {
    /// Restores ITA §39(1.1) / §47 accounting state without establishing source cost.
    pub fn restore(&self) -> Result<Book, &'static str> {
        let has_aggregate_basis = !self.aggregate_basis.is_empty();
        if !matches!(self.schema_version, 1..=4)
            || (self.schema_version == 4) != has_aggregate_basis
        {
            return Err("unsupported USD cash archive version");
        }
        let mut costs = AcbProjection::from_checkpoint_pools(&self.pools)?;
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
        let mut aggregate_basis = self.aggregate_basis.clone();
        for (owner, property, units, unit_cost) in &self.pools {
            if property != PROPERTY || totals.remove(owner).unwrap_or_default() != *units {
                return Err("archived USD pools differ from custody");
            }
            if let Some(basis) = aggregate_basis.remove(owner) {
                if !unit_cost.is_zero()
                    || basis.amount() < Decimal::ZERO
                    || (units.is_zero() && !basis.amount().is_zero())
                {
                    return Err("invalid archived USD aggregate basis");
                }
                costs.set_aggregate_pool(*owner, property, units.clone(), basis);
            }
        }
        if !aggregate_basis.is_empty() {
            return Err("archived USD basis lacks its pool");
        }
        // A sourced zero opening balance need not have an ACB pool yet. A
        // fully disposed or transferred pool may also remain with zero units.
        if totals.values().any(|units| !units.is_zero()) {
            return Err("archived USD custody lacks its pool");
        }
        Ok(Book { custody, costs })
    }
}
