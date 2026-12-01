//! Replay an independently established basis addition through the SAME Book.
//! This records accounting operations, not legal replacement eligibility.
//! The caller supplies the effective point and entitled recipient. Original
//! cash proceeds, custody, ownership and transaction order cannot be changed.
use super::*;
use domain::time::Date;
use serde::{Deserialize, Serialize};
use std::sync::{Arc, OnceLock};
pub mod archive;
#[cfg(test)]
mod checkpoint_tests;
mod named;
pub mod property_window;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) enum Mutation {
    ObservedRetitle {
        account: AccountId,
        from: MemberId,
        to: MemberId,
    },
    ObservedPurchase {
        binding: PropertyBinding,
        symbol: domain::symbol::Symbol,
        units: Decimal,
    },
    ObservedDisposal {
        account: AccountId,
        lot: LotId,
        units: Decimal,
    },
    Acquire {
        binding: PropertyBinding,
        symbol: domain::symbol::Symbol,
        units: Decimal,
        cost: Currency<CAD>,
    },
    Sell {
        member: MemberId,
        account: AccountId,
        lot: LotId,
        units: Decimal,
        proceeds: Currency<CAD>,
    },
    Remove {
        account: AccountId,
        lot: LotId,
        units: Decimal,
    },
    Repartition {
        account: AccountId,
        sources: Vec<LotId>,
        destinations: Vec<(LotId, Decimal)>,
    },
    Carry {
        from: MemberId,
        to: MemberId,
    },
    Basis {
        account: AccountId,
        lot: LotId,
        amount: Currency<CAD>,
    },
}
impl Mutation {
    fn apply(&self, book: &mut Book) -> Result<Option<Currency<CAD>>, &'static str> {
        match self {
            Self::ObservedRetitle { account, from, to } => {
                book.observe_retitle(*account, *from, *to)?
            }
            Self::ObservedPurchase {
                binding,
                symbol,
                units,
            } => book.observe_purchase(binding.clone(), symbol.clone(), *units)?,
            Self::ObservedDisposal {
                account,
                lot,
                units,
            } => book.observe_disposal(*account, *lot, *units)?,
            Self::Acquire {
                binding,
                symbol,
                units,
                cost,
            } => book.acquire(binding.clone(), symbol.clone(), *units, *cost)?,
            Self::Sell {
                member,
                account,
                lot,
                units,
                proceeds,
            } => {
                if book.tax_owner(*account)? != *member {
                    return Err("historical sale owner differs from the replayed book");
                }
                return book
                    .dispose(*account, *lot, *units, *proceeds)
                    .map(|r| Some(r.gain));
            }
            Self::Remove {
                account,
                lot,
                units,
            } => {
                book.remove_units(*account, *lot, *units)?;
            }
            Self::Repartition {
                account,
                sources,
                destinations,
            } => book.repartition(*account, sources, destinations)?,
            Self::Carry { from, to } => {
                book.carry_owner_cost(*from, *to)?;
            }
            Self::Basis {
                account,
                lot,
                amount,
            } => book.increase_basis(*account, *lot, *amount)?,
        }
        Ok(None)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    id: u64,
    at: Date,
    mutation: Mutation,
    gain: Option<Currency<CAD>>,
}

impl Entry {
    fn recorded_sale(&self) -> Result<RecordedSale, &'static str> {
        let Mutation::Sell {
            member,
            account,
            lot,
            units,
            proceeds,
        } = self.mutation
        else {
            return Err("accounting operation is not a taxable sale");
        };
        Ok(RecordedSale {
            transaction: self.id,
            at: self.at,
            member,
            account,
            lot,
            native_units: Quantity::new(units),
            proceeds,
            gain: self.gain.ok_or("accounted sale has no gain")?,
        })
    }
}

// A persistent chain makes path/transaction cloning and append O(1). Iterative
// destruction avoids a lifetime's transaction history overflowing the stack.
struct Node {
    previous: Option<Arc<Node>>,
    entry: Entry,
}
impl Drop for Node {
    fn drop(&mut self) {
        let mut tail = self.previous.take();
        while let Some(node) = tail {
            match Arc::try_unwrap(node) {
                Ok(mut unique) => tail = unique.previous.take(),
                Err(_) => break,
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Point {
    /// Immediately after the opening checkpoint, before its first mutation.
    Opening,
    After(u64),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BasisAddition {
    /// Immutable identity of an already-established adjustment. Repeating the
    /// identical instruction is a no-op; changing one under this ID is rejected.
    pub id: String,
    pub effective: Point,
    pub account: AccountId,
    pub lot: LotId,
    pub amount: Currency<CAD>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GainCorrection {
    pub transaction: u64,
    pub at: Date,
    pub member: MemberId,
    pub account: AccountId,
    pub lot: LotId,
    pub before: Currency<CAD>,
    pub after: Currency<CAD>,
}

/// Current accounted raw gain for one executed sale. Later basis revisions
/// change this amount, never the source proceeds, native units or tax owner.
/// No replacement-loss deduction or cash/tax payment is established here.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordedSale {
    pub transaction: u64,
    pub at: Date,
    pub member: MemberId,
    pub account: AccountId,
    pub lot: LotId,
    pub native_units: Quantity<Share>,
    pub proceeds: Currency<CAD>,
    pub gain: Currency<CAD>,
}

// A derived state at an immutable history prefix. Never serialized, compared,
// or used if an earlier revision has replaced that prefix. The snapshot has no
// history of its own and uses the same native Mutation::apply implementation.
struct ReplayCheckpoint {
    prefix: Option<Arc<Node>>,
    prefix_len: usize,
    book: Book,
}

type SaleIndex = BTreeMap<u64, Result<RecordedSale, &'static str>>;

#[derive(Clone)]
pub(super) struct History {
    baseline: Arc<Book>,
    opening_at: Date,
    at: Date,
    next: u64,
    tail: Option<Arc<Node>>,
    additions: BTreeMap<String, BasisAddition>,
    // Derived lookup for a read-heavy accounting boundary. Never archived or
    // compared; clones can share it only while their exact history is unchanged.
    sale_index: Option<Arc<SaleIndex>>,
    replay_checkpoints: Vec<Arc<ReplayCheckpoint>>,
    // Derived chronological node index for repeated immutable window reads.
    // Each history owns its lazy cell; clones share only its immutable value.
    // Appending invalidates this branch without modifying another branch.
    node_index: OnceLock<Arc<Vec<Arc<Node>>>>,
}
impl History {
    fn nodes(&self) -> &[Arc<Node>] {
        self.node_index.get_or_init(|| {
            let mut nodes = Vec::new();
            let mut cursor = self.tail.as_ref();
            while let Some(node) = cursor {
                nodes.push(Arc::clone(node));
                cursor = node.previous.as_ref();
            }
            nodes.reverse();
            Arc::new(nodes)
        })
    }

    // Both cost revision and read-only window queries start from precisely the
    // same native state. Pointer identity proves the complete immutable prefix,
    // not merely an operation ID that can survive a retroactive correction.
    fn replay_start(&self, nodes: &[Arc<Node>], before: usize) -> (Book, usize) {
        self.replay_checkpoints
            .iter()
            .filter_map(|checkpoint| {
                // An unchanged immutable prefix has the same length and last
                // node. Earlier insertion rewrites that node, so a direct check
                // safely rejects stale snapshots without searching the history.
                let start = checkpoint.prefix_len;
                if start > before {
                    return None;
                }
                match &checkpoint.prefix {
                    None if start == 0 => {}
                    Some(prefix)
                        if start > 0
                            && nodes
                                .get(start - 1)
                                .is_some_and(|node| Arc::ptr_eq(node, prefix)) => {}
                    _ => return None,
                }
                Some((checkpoint, start))
            })
            .max_by_key(|(_, start)| *start)
            .map(|(checkpoint, start)| (checkpoint.book.clone(), start))
            .unwrap_or_else(|| (self.baseline.as_ref().clone(), 0))
    }

    fn retain_replay_checkpoint(&mut self, checkpoint: Arc<ReplayCheckpoint>) {
        // A monthly model needs more than one date for its overlapping loss
        // windows. Bound memory to four dated snapshots; this is an acceleration
        // limit only. Missing/invalid prefixes always use full native replay.
        let date = |c: &ReplayCheckpoint| c.prefix.as_ref().map(|node| node.entry.at);
        self.replay_checkpoints
            .retain(|prior| date(prior) != date(&checkpoint));
        self.replay_checkpoints.push(checkpoint);
        if self.replay_checkpoints.len() > 4 {
            self.replay_checkpoints.remove(0);
        }
    }

    fn entries(&self) -> Vec<&Entry> {
        let mut entries = Vec::new();
        let mut cursor = self.tail.as_deref();
        while let Some(node) = cursor {
            entries.push(&node.entry);
            cursor = node.previous.as_deref();
        }
        entries.reverse();
        entries
    }
    fn append(&mut self, entry: Entry) {
        self.sale_index = None;
        self.node_index = OnceLock::new();
        self.tail = Some(Arc::new(Node {
            previous: self.tail.take(),
            entry,
        }));
    }
}
impl std::fmt::Debug for History {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AcbHistory")
            .field("opening_at", &self.opening_at)
            .field("at", &self.at)
            .field("transactions", &self.next)
            .finish()
    }
}
impl PartialEq for History {
    fn eq(&self, other: &Self) -> bool {
        self.opening_at == other.opening_at
            && self.at == other.at
            && self.next == other.next
            && self.additions == other.additions
            && self.baseline == other.baseline
            && (self
                .tail
                .as_ref()
                .zip(other.tail.as_ref())
                .is_some_and(|(a, b)| Arc::ptr_eq(a, b))
                || self.entries() == other.entries())
    }
}
impl Eq for History {}
impl Serialize for History {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        (
            self.baseline.as_ref(),
            self.opening_at,
            self.at,
            self.next,
            &self.additions,
            self.entries(),
        )
            .serialize(serializer)
    }
}

impl Book {
    /// Original tax owner for admitted pre-checkpoint purchase facts. Later
    /// ownership changes must not rewrite the attribution of those purchases.
    /// Reads admitted ownership for ITA §47(1) pooling; does not infer attribution.
    pub fn checkpoint_tax_owner(&self, account: AccountId) -> Result<MemberId, &'static str> {
        self.audit
            .as_ref()
            .ok_or("checkpoint owner requires dated accounting history")?
            .baseline
            .tax_owner(account)
    }
    /// Original declared custody owner, including non-taxable observations.
    /// Evidence for ITA §54; does not establish taxable cost or affiliation.
    pub fn checkpoint_custody_owner(&self, account: AccountId) -> Result<MemberId, &'static str> {
        self.audit
            .as_ref()
            .ok_or("checkpoint owner requires dated accounting history")?
            .baseline
            .custody_owner(account)
    }
    /// Original custody before this history's first execution, including lots
    /// later fully retired. Used to bind imported evidence to its actual epoch.
    /// Original custody coordinates supporting ITA §47 / §54 accounting.
    pub fn checkpoint_native_position(
        &self,
        account: AccountId,
        lot: LotId,
    ) -> Result<(&domain::symbol::Symbol, Decimal), &'static str> {
        self.audit
            .as_ref()
            .ok_or("checkpoint lookup requires accounting history")?
            .baseline
            .native_position(account, lot)
    }

    /// A newly executed opening may contain only source-date acquisitions and
    /// sales, with every sale represented once and in order by its receipts.
    /// This is not admission of an arbitrary resumed/revised accounting history.
    /// Checks execution identity for ITA §47 / §54 accounting, not tax eligibility.
    pub fn validate_opening_execution(
        &self,
        at: Date,
        transactions: &[u64],
        purchases: &[(AccountId, LotId)],
    ) -> Result<(), &'static str> {
        let history = self
            .audit
            .as_ref()
            .ok_or("opening sales require their executed accounting history")?;
        if history.opening_at != at || history.at != at || !history.additions.is_empty() {
            return Err("opening accounting history differs from the source date or was revised");
        }
        let mut sales = Vec::new();
        let mut acquisitions = Vec::new();
        for entry in history.entries() {
            if entry.at != at
                || !matches!(
                    entry.mutation,
                    Mutation::Sell { .. } | Mutation::Acquire { .. }
                )
            {
                return Err("opening history contains continuation or basis-adjustment operations");
            }
            match &entry.mutation {
                Mutation::Sell { .. } if acquisitions.is_empty() => sales.push(entry.id),
                Mutation::Sell { .. } => {
                    return Err("opening sales must precede opening purchases");
                }
                Mutation::Acquire { binding, .. } => {
                    acquisitions.push((binding.account, binding.lot))
                }
                _ => unreachable!("opening operation kinds checked above"),
            }
        }
        if sales != transactions {
            return Err("opening receipts do not cover the executed sales in accounting order");
        }
        if acquisitions != purchases {
            return Err("opening receipts do not cover the executed purchases in accounting order");
        }
        Ok(())
    }

    /// The next executed sale of identical property after its finalized prefix.
    /// Basis destinations cannot cross property identities. Ownership can change,
    /// so this prefix deliberately spans all owners, not just one taxpayer pool.
    pub(crate) fn next_sale_of_property_after(
        &self,
        property: &str,
        after: Option<u64>,
    ) -> Result<Option<u64>, &'static str> {
        let history = self
            .audit
            .as_ref()
            .ok_or("sale lookup requires dated accounting history")?;
        let mut cursor = history.tail.as_deref();
        let mut next = None;
        while let Some(node) = cursor {
            if Some(node.entry.id) == after {
                let Mutation::Sell { account, lot, .. } = node.entry.mutation else {
                    return Err("finalized prefix does not end at a sale");
                };
                if self.property_units(account, lot)?.0 != property {
                    return Err("finalized prefix names different property");
                }
                return Ok(next);
            }
            if let Mutation::Sell { account, lot, .. } = node.entry.mutation
                && self.property_units(account, lot)?.0 == property
            {
                next = Some(node.entry.id);
            }
            cursor = node.previous.as_deref();
        }
        if after.is_some() {
            return Err("finalized prefix is absent from accounting history");
        }
        Ok(next)
    }

    /// Recorded ITA §47 dispositions, for checking continuation queue coverage.
    /// Includes gains because later cost corrections may create a loss.
    pub fn sale_transactions(&self) -> impl Iterator<Item = u64> + '_ {
        self.audit
            .iter()
            .flat_map(|h| h.entries())
            .filter_map(|entry| matches!(entry.mutation, Mutation::Sell { .. }).then_some(entry.id))
    }

    pub(crate) fn point_follows_sale(
        &self,
        point: &Point,
        transaction: u64,
    ) -> Result<bool, &'static str> {
        let history = self
            .audit
            .as_ref()
            .ok_or("basis timing requires dated accounting history")?;
        let entries = history.entries();
        let sale = entries
            .iter()
            .position(|e| e.id == transaction && matches!(e.mutation, Mutation::Sell { .. }))
            .ok_or("source sale is absent")?;
        match point {
            Point::Opening => Ok(false),
            Point::After(id) => Ok(entries
                .iter()
                .position(|e| e.id == *id)
                .ok_or("basis effective point is absent")?
                >= sale),
        }
    }

    pub(crate) fn has_basis_revision(&self, id: &str) -> bool {
        self.audit
            .as_ref()
            .is_some_and(|h| h.additions.contains_key(id))
    }

    /// Read the already-recorded ITA §53(1)(f) cost instruction, without replay.
    pub(crate) fn basis_revision(&self, id: &str) -> Option<&BasisAddition> {
        self.audit.as_ref()?.additions.get(id)
    }

    /// Recorded ITA §53 cost identities used to reconcile a restored ledger.
    pub(crate) fn basis_revision_ids(&self) -> impl Iterator<Item = &str> {
        self.audit
            .iter()
            .flat_map(|h| h.additions.keys().map(String::as_str))
    }

    /// Resolve a stable operation ID in this path's book. A lot/date pair is
    /// insufficient: the same lot may be sold multiple times on the same day.
    /// Reads the recorded ITA §40(1) gain and its ITA §47 pooled-cost inputs.
    pub fn recorded_sale(&self, transaction: u64) -> Result<RecordedSale, &'static str> {
        let history = self
            .audit
            .as_ref()
            .ok_or("sale lookup requires dated accounting history")?;
        if let Some(index) = &history.sale_index {
            return index
                .get(&transaction)
                .cloned()
                .unwrap_or(Err("accounting sale operation is absent"));
        }
        let mut cursor = history.tail.as_deref();
        while let Some(node) = cursor {
            let entry = &node.entry;
            if entry.id == transaction {
                return entry.recorded_sale();
            }
            cursor = node.previous.as_deref();
        }
        Err("accounting sale operation is absent")
    }

    /// Prepare repeated sale reads without changing accounting or evidence.
    /// Appending an operation or replaying a basis revision invalidates this
    /// derived index. Ordinary single-sale execution keeps its O(1) append and
    /// recent-tail lookup; callers opt in only at read-heavy boundaries.
    /// Indexes already-recorded ITA §40(1)(a) proceeds and §47(1) pooled costs.
    pub fn prepare_sale_lookup(&mut self) {
        let Some(history) = &mut self.audit else {
            return;
        };
        if history.sale_index.is_some() {
            return;
        }
        let mut index = BTreeMap::new();
        let mut cursor = history.tail.as_deref();
        while let Some(node) = cursor {
            index.insert(node.entry.id, node.entry.recorded_sale());
            cursor = node.previous.as_deref();
        }
        history.sale_index = Some(Arc::new(index));
    }

    /// Resolve several operation IDs against this exact book in one history
    /// traversal. The returned values are observations, not a durable cache:
    /// callers must resolve again after any historical basis revision.
    /// Recorded proceeds and cost under ITA §40(1)(a) and §47(1).
    pub fn recorded_sales(
        &self,
        transactions: impl IntoIterator<Item = u64>,
    ) -> Result<BTreeMap<u64, RecordedSale>, &'static str> {
        let mut pending: std::collections::BTreeSet<_> = transactions.into_iter().collect();
        let mut sales = BTreeMap::new();
        if pending.is_empty() {
            return Ok(sales);
        }
        let history = self
            .audit
            .as_ref()
            .ok_or("sale lookup requires dated accounting history")?;
        let mut cursor = history.tail.as_deref();
        while let Some(node) = cursor {
            if pending.remove(&node.entry.id) {
                sales.insert(node.entry.id, node.entry.recorded_sale()?);
                if pending.is_empty() {
                    return Ok(sales);
                }
            }
            cursor = node.previous.as_deref();
        }
        Err("accounting sale operation is absent")
    }

    /// Accounting clock used for ITA §54 observation windows.
    pub fn accounting_date(&self) -> Option<Date> {
        self.audit.as_ref().map(|h| h.at)
    }
    /// Start at a fully known opening checkpoint or advance the transaction
    /// clock before mutations. This cannot reconstruct pre-checkpoint history.
    /// Advances the accounting clock used for ITA §54 observation windows.
    pub fn begin_accounting_date(&mut self, at: Date) -> Result<(), &'static str> {
        if let Some(history) = &self.audit {
            if at < history.at {
                return Err("ACB accounting date moved backwards");
            }
            // Retain the completed prior month even when no basis correction
            // occurred. Window reads otherwise repeatedly start at inception.
            // This is derived state only: the existing immutable-prefix check
            // rejects it after an earlier correction, and retention is bounded.
            if (at.year(), at.month()) != (history.at.year(), history.at.month())
                && history.tail.is_some()
            {
                let prefix = history.tail.clone();
                let prefix_len = history.nodes().len();
                let mut snapshot = self.clone();
                snapshot.audit = None;
                self.audit
                    .as_mut()
                    .unwrap()
                    .retain_replay_checkpoint(Arc::new(ReplayCheckpoint {
                        prefix,
                        prefix_len,
                        book: snapshot,
                    }));
            }
        }
        if let Some(history) = &mut self.audit {
            history.at = at;
        } else {
            self.audit = Some(History {
                baseline: Arc::new(self.clone()),
                opening_at: at,
                at,
                next: 0,
                tail: None,
                additions: BTreeMap::new(),
                sale_index: None,
                replay_checkpoints: vec![],
                node_index: OnceLock::new(),
            });
        }
        Ok(())
    }

    /// Replay coordinate for separately admitted ITA §53(1)(f) basis additions.
    pub fn accounting_point(&self) -> Option<Point> {
        self.audit.as_ref().map(|h| {
            h.tail
                .as_ref()
                .map_or(Point::Opening, |n| Point::After(n.entry.id))
        })
    }

    pub(super) fn record(&mut self, mutation: Mutation, gain: Option<Currency<CAD>>) {
        if let Some(history) = &mut self.audit {
            let id = history.next;
            history.next = id.checked_add(1).expect("ACB operation counter overflow");
            history.append(Entry {
                id,
                at: history.at,
                mutation,
                gain,
            });
        }
    }

    /// Replay an established historical basis addition, returning ONLY changes
    /// to raw nominal CAD gains. Caller must post those to their original years
    /// and reconsider replacement-loss eligibility if a gain becomes a loss.
    /// This operation itself creates no tax-income observation or cash.
    /// Replays admitted ITA §53(1)(f) adjustments through ITA §47 pooled costs.
    pub fn revise_basis(
        &mut self,
        addition: BasisAddition,
    ) -> Result<Vec<GainCorrection>, &'static str> {
        let history = self
            .audit
            .as_ref()
            .ok_or("ACB revision requires a dated accounting history")?;
        if addition.id.trim().is_empty() || addition.amount.amount() <= Decimal::ZERO {
            return Err("basis revision requires an identity and positive established cost");
        }
        if let Some(prior) = history.additions.get(&addition.id) {
            return if *prior == addition {
                Ok(vec![])
            } else {
                Err("basis revision identity changed")
            };
        }
        let nodes = history.nodes();
        let (insertion, at) = match addition.effective {
            Point::Opening => (0, history.opening_at),
            Point::After(id) => {
                let i = nodes
                    .iter()
                    .rposition(|node| node.entry.id == id)
                    .ok_or("basis revision point is absent")?;
                (i + 1, nodes[i].entry.at)
            }
        };
        let adjustment = Entry {
            id: history.next,
            at,
            gain: None,
            mutation: Mutation::Basis {
                account: addition.account,
                lot: addition.lot,
                amount: addition.amount,
            },
        };
        // Reuse only an exact, unchanged prefix before the new adjustment.
        // Older or out-of-order revisions safely fall back to the baseline.
        let (mut replay, start) = history.replay_start(nodes, insertion);
        for node in &nodes[start..insertion] {
            node.entry.mutation.apply(&mut replay)?;
        }
        let prefix = insertion
            .checked_sub(1)
            .map(|index| Arc::clone(&nodes[index]));
        let checkpoint = Arc::new(ReplayCheckpoint {
            prefix: prefix.clone(),
            prefix_len: insertion,
            book: replay.clone(),
        });
        let mut revised = History {
            tail: prefix,
            next: history
                .next
                .checked_add(1)
                .ok_or("ACB operation counter overflow")?,
            ..history.clone()
        };
        revised.retain_replay_checkpoint(checkpoint);
        let mut changes = Vec::new();
        adjustment.mutation.apply(&mut replay)?;
        revised.append(adjustment);
        for node in &nodes[insertion..] {
            let entry = &node.entry;
            let gain = entry.mutation.apply(&mut replay)?;
            if let (Mutation::Sell { account, lot, .. }, Some(before), Some(after)) =
                (&entry.mutation, entry.gain, gain)
                && before != after
            {
                changes.push(GainCorrection {
                    transaction: entry.id,
                    at: entry.at,
                    member: replay.tax_owner(*account)?,
                    account: *account,
                    lot: *lot,
                    before,
                    after,
                });
            }
            revised.append(Entry {
                gain,
                ..entry.clone()
            });
        }
        // Only cost may differ: original custody and all ownership/unit
        // coordinates must be exactly the currently executed book.
        if replay.positions != self.positions
            || replay.owners != self.owners
            || replay.currencies != self.currencies
            || replay.excluded_accounts != self.excluded_accounts
        {
            return Err("basis replay differs from executed custody");
        }
        revised.additions.insert(addition.id.clone(), addition);
        replay.audit = Some(revised);
        *self = replay;
        Ok(changes)
    }
}
