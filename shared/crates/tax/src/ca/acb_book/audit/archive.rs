//! Restore a tax book by replaying its existing accounting operations.
//! This archive carries no legal eligibility, source authentication or current
//! tax return. Its caller must bind the bytes to admitted engine/input evidence.
use super::*;
use std::collections::BTreeSet;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Snapshot {
    pools: Vec<(MemberId, String, crate::quantity::ExactUnits, Decimal)>,
    positions: Vec<((AccountId, LotId), super::super::Position)>,
    owners: BTreeMap<AccountId, MemberId>,
    currencies: BTreeMap<AccountId, domain::currency::CurrencyFacet>,
    excluded_accounts: BTreeSet<AccountId>,
    #[serde(default)]
    observed: super::super::observed::Custody,
}
impl Snapshot {
    fn capture(book: &Book) -> Self {
        Self {
            pools: book.pools.checkpoint_pools(),
            positions: book
                .positions
                .iter()
                .map(|(key, value)| (*key, value.clone()))
                .collect(),
            owners: book.owners.clone(),
            currencies: book.currencies.clone(),
            excluded_accounts: book.excluded_accounts.clone(),
            observed: book.observed.clone(),
        }
    }
    fn restore(&self) -> Result<Book, &'static str> {
        self.observed.validate(&self.excluded_accounts)?;
        if !self.owners.keys().eq(self.currencies.keys())
            || self
                .owners
                .keys()
                .any(|id| self.excluded_accounts.contains(id))
        {
            return Err("archived ACB account scope differs");
        }
        let pools = AcbProjection::from_checkpoint_pools(&self.pools)?;
        let mut positions = BTreeMap::new();
        let mut shares: BTreeMap<(MemberId, String), Vec<Decimal>> = BTreeMap::new();
        for ((account, lot), position) in &self.positions {
            if !self.owners.contains_key(account)
                || (position.native_units > Decimal::ZERO
                    && self.owners.get(account) != Some(&position.owner))
                || position.property.trim().is_empty()
                || position.symbol.as_str().trim().is_empty()
                || position.native_units < Decimal::ZERO
                || position.shares_per_native_unit <= Decimal::ZERO
                || positions
                    .insert((*account, *lot), position.clone())
                    .is_some()
            {
                return Err("invalid or duplicate archived ACB custody");
            }
            // Retired lot IDs retain the historical owner after a carryover;
            // they contribute no current shares and can never be reused.
            if position.native_units.is_zero() {
                continue;
            }
            let units = crate::arithmetic::exact_nonnegative_product(
                position.native_units,
                position.shares_per_native_unit,
            )
            .ok_or("archived ACB unit conversion loses precision")?;
            shares
                .entry((position.owner, position.property.clone()))
                .or_default()
                .push(units);
        }
        for (owner, property, units, _) in &self.pools {
            if crate::quantity::ExactUnits::total(
                shares
                    .remove(&(*owner, property.clone()))
                    .unwrap_or_default(),
            ) != Some(units.clone())
            {
                return Err("archived ACB pools differ from custody");
            }
        }
        if !shares.is_empty() {
            return Err("archived ACB custody lacks its pool");
        }
        Ok(Book {
            pools,
            positions,
            owners: self.owners.clone(),
            currencies: self.currencies.clone(),
            excluded_accounts: self.excluded_accounts.clone(),
            observed: self.observed.clone(),
            audit: None,
        })
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Journal {
    opening_at: Date,
    at: Date,
    next: u64,
    entries: Vec<Entry>,
    additions: BTreeMap<String, BasisAddition>,
}

/// Versioned, flat archive. A decoded value is not a usable Book until restore
/// validates custody and replays every transaction through the native ledger.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    baseline: Snapshot,
    journal: Option<Journal>,
}

impl Archive {
    /// Restores admitted ITA §47 / §53 accounting state, not its evidentiary authority.
    pub fn restore(&self) -> Result<Book, &'static str> {
        if !matches!(self.schema_version, 1 | 2) {
            return Err("unsupported ACB archive version");
        }
        let mut book = self.baseline.restore()?;
        let Some(saved) = &self.journal else {
            return Ok(book);
        };
        if saved.at < saved.opening_at || saved.next != saved.entries.len() as u64 {
            return Err("invalid archived ACB history clock");
        }
        let mut seen = BTreeSet::new();
        let mut at = saved.opening_at;
        for entry in &saved.entries {
            if entry.at < at
                || entry.at > saved.at
                || entry.id >= saved.next
                || !seen.insert(entry.id)
            {
                return Err("invalid archived ACB transaction date or identity");
            }
            at = entry.at;
        }
        validate_additions(saved)?;
        let mut history = History {
            baseline: Arc::new(book.clone()),
            opening_at: saved.opening_at,
            at: saved.at,
            next: saved.next,
            tail: None,
            additions: saved.additions.clone(),
            sale_index: None,
            replay_checkpoints: vec![],
            node_index: OnceLock::new(),
        };
        for entry in &saved.entries {
            if entry.mutation.apply(&mut book)? != entry.gain {
                return Err("archived ACB gain differs from native replay");
            }
            history.append(entry.clone());
        }
        book.audit = Some(history);
        Ok(book)
    }
}

fn validate_additions(saved: &Journal) -> Result<(), &'static str> {
    let mut matched = BTreeSet::new();
    for (key, addition) in &saved.additions {
        if key != &addition.id || key.trim().is_empty() || addition.amount.amount() <= Decimal::ZERO
        {
            return Err("invalid archived ACB basis revision identity");
        }
        let insertion = match addition.effective {
            Point::Opening => 0,
            Point::After(id) => {
                saved
                    .entries
                    .iter()
                    .position(|e| e.id == id)
                    .ok_or("archived ACB revision point is absent")?
                    + 1
            }
        };
        let candidate = saved.entries.iter().enumerate().skip(insertion).find(|(i, entry)| {
            !matched.contains(&entry.id)
                && matches!(&entry.mutation, Mutation::Basis { account, lot, amount }
                    if *account == addition.account && *lot == addition.lot && *amount == addition.amount)
                && (insertion == 0 || entry.id > saved.entries[insertion - 1].id)
                // Only subsequently inserted revisions can come between the
                // declared point and this operation in the final replay order.
                && saved.entries[insertion..*i].iter().all(|between|
                    between.id > entry.id && matches!(between.mutation, Mutation::Basis { .. }))
                && entry.at == if insertion == 0 { saved.opening_at } else { saved.entries[insertion - 1].at }
        }).map(|(_, entry)| entry.id).ok_or("archived ACB revision lacks its effective operation")?;
        matched.insert(candidate);
    }
    Ok(())
}

impl Book {
    /// Persists ITA §47 / §53 accounting state without changing its legal scope.
    pub fn archive(&self) -> Archive {
        let (baseline, journal) = match &self.audit {
            Some(history) => (
                Snapshot::capture(&history.baseline),
                Some(Journal {
                    opening_at: history.opening_at,
                    at: history.at,
                    next: history.next,
                    entries: history.entries().into_iter().cloned().collect(),
                    additions: history.additions.clone(),
                }),
            ),
            None => (Snapshot::capture(self), None),
        };
        Archive {
            schema_version: 2,
            baseline,
            journal,
        }
    }
}
