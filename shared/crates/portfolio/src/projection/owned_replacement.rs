//! Tax portions refine the US record under a custody lot's key. Canadian
//! costs continue to live in the proved per-owner pool.
use super::*;
use crate::replacement::Shares;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UsTaxLot {
    pub shares: u64,
    pub basis: u64,
    pub holding_start: Date,
    pub matched: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SalePortion {
    pub owner: MemberId,
    pub shares: u64,
    pub basis: u64,
    pub proceeds: u64,
    pub holding_start: Date,
    pub matched: u64,
    pub matched_loss: u64,
    pub loss: Option<u64>,
}

pub struct OwnedAcquisition {
    pub account: AccountId,
    pub lot_id: LotId,
    pub symbol: Symbol,
    pub acquired: Date,
    pub owner: MemberId,
    pub free: [u64; COUNTRIES],
}

pub(super) struct OwnedSale {
    pub portions: [Vec<SalePortion>; COUNTRIES],
    pub remaining_us: BTreeMap<usize, Vec<UsTaxLot>>,
}

impl UsTaxLot {
    fn take(&mut self, shares: u64) -> Self {
        let basis = u64::part_of(self.basis, shares, self.shares);
        self.shares -= shares;
        self.basis -= basis;
        Self {
            shares,
            basis,
            ..self.clone()
        }
    }
}

fn amount(parts: &[Part], person: usize) -> u64 {
    parts
        .iter()
        .find(|p| p.person == person)
        .map_or(0, |p| p.shares)
}

impl Books {
    fn read_us_parts(&self, book: &AccountBook, slot: usize, person: usize) -> Vec<UsTaxLot> {
        let lot = &book.lots[slot];
        if let Some(parts) = lot.us_parts.get(&person) {
            return parts.clone();
        }
        let (shares, basis) = self.proved.entry(US, person, Key::Lot(book.index, slot));
        if shares == 0 {
            return vec![];
        }
        vec![UsTaxLot {
            shares,
            basis,
            holding_start: lot.acquired_at,
            matched: false,
        }]
    }

    /// Current US tax portions in the order a sale of this custody lot consumes
    /// them. A single physical lot can have different portions for each owner.
    pub fn us_tax_lots(
        &self,
        account: AccountId,
        lot: LotId,
        owner: MemberId,
    ) -> Option<Vec<UsTaxLot>> {
        let book = self.accounts.get(&account)?;
        Some(self.read_us_parts(book, book.slot(lot)?, *self.people.get(&owner)?))
    }

    pub fn owned_acquisitions(&self) -> Vec<OwnedAcquisition> {
        let people = self.members();
        let mut acquisitions = Vec::new();
        for (&account, book) in &self.accounts {
            for (slot, lot) in book.lots.iter().enumerate() {
                let Some(acquired) = lot.acquired().filter(|_| !lot.inherited) else {
                    continue;
                };
                for owner in &lot.owners {
                    let person = owner.person;
                    let held = self.proved.owner_shares(book.index, slot, person);
                    if held == 0 {
                        continue;
                    }
                    let us = if lot.legacy_used[US] {
                        0
                    } else {
                        self.read_us_parts(book, slot, person)
                            .iter()
                            .filter(|p| !p.matched)
                            .map(|p| p.shares)
                            .sum()
                    };
                    let ca = if lot.legacy_used[CANADA] {
                        0
                    } else {
                        held.saturating_sub(lot.ca_used.get(&person).copied().unwrap_or(0))
                    };
                    acquisitions.push((
                        lot.order,
                        OwnedAcquisition {
                            account,
                            lot_id: lot.id,
                            symbol: lot.symbol.clone(),
                            acquired,
                            owner: people[&person],
                            free: [us, ca],
                        },
                    ));
                }
            }
        }
        acquisitions.sort_by_key(|(order, _)| *order);
        acquisitions
            .into_iter()
            .map(|(_, acquisition)| acquisition)
            .collect()
    }

    pub(super) fn sell_owned(
        &mut self,
        account: AccountId,
        index: usize,
        slot: usize,
        shares: u64,
        proceeds: u64,
    ) -> OwnedSale {
        let book = &self.accounts[&account];
        let lot = &book.lots[slot];
        let mut retained = lot.us_parts.clone();
        let owners: Vec<_> = lot
            .owners
            .iter()
            .map(|p| Part {
                person: p.person,
                shares: self.proved.owner_shares(index, slot, p.person),
            })
            .collect();
        let selected = books::divide(&owners, shares);
        let sold = self
            .proved
            .sell(index, slot, shares, proceeds)
            .expect("validated shares");
        let people = self.members();
        let mut rows = [vec![], vec![]];
        for owner in selected.into_iter().filter(|p| p.shares != 0) {
            let person = owner.person;
            let count = owner.shares;
            let cash = amount(&sold.proceeds, person);
            let basis = amount(&sold.costs[US], person);
            let mut used = vec![];
            if let Some(parts) = retained.get_mut(&person) {
                let mut left = count;
                for part in parts.iter_mut() {
                    if left == 0 {
                        break;
                    }
                    let take = left.min(part.shares);
                    used.push(part.take(take));
                    left -= take;
                }
                assert_eq!(left, 0);
                parts.retain(|p| p.shares != 0);
                let remaining_shares = self.proved.owner_shares(index, slot, person);
                if remaining_shares != 0 {
                    let remaining_basis = parts.iter().map(|part| part.basis).sum();
                    assert!(
                        self.proved
                            .rebase(
                                US,
                                person,
                                Key::Lot(index, slot),
                                remaining_shares,
                                remaining_basis
                            )
                            .is_some()
                    );
                }
            } else {
                used.push(UsTaxLot {
                    shares: count,
                    basis,
                    holding_start: lot.acquired_at,
                    matched: false,
                });
            }
            let mut apportioned = 0;
            let mut consumed = 0;
            for part in used {
                consumed += part.shares;
                let through = u64::part_of(cash, consumed, count);
                rows[US].push(SalePortion {
                    owner: people[&person],
                    shares: part.shares,
                    basis: part.basis,
                    proceeds: through - apportioned,
                    holding_start: part.holding_start,
                    matched: 0,
                    matched_loss: 0,
                    loss: None,
                });
                apportioned = through;
            }
            rows[CANADA].push(SalePortion {
                owner: people[&person],
                shares: count,
                basis: amount(&sold.costs[CANADA], person),
                proceeds: cash,
                holding_start: lot.acquired_at,
                matched: 0,
                matched_loss: 0,
                loss: None,
            });
        }
        OwnedSale {
            portions: rows,
            remaining_us: retained,
        }
    }
}

pub(super) fn apply(
    state: &mut Books,
    now: Date,
    source: usize,
    loss: u64,
    acquirer: MemberId,
    mut m: LossMatch,
) -> Result<(), ProjectionError> {
    let c = country_index(m.country);
    let sale = state
        .sales
        .get(&m.sale)
        .ok_or_else(|| prerequisite("Unknown source sale"))?;
    let sold = sale.portions[c]
        .get(source)
        .ok_or_else(|| prerequisite("Unknown source tax portion"))?;
    require(
        !sale.legacy_matched[c]
            && sale.at <= now
            && m.shares != 0
            && m.shares <= sold.shares - sold.matched,
        || "Match exceeds the source portion".into(),
    )?;
    require(
        loss > 0
            && sold.loss.is_none_or(|old| old == loss)
            && if c == US {
                sold.basis.checked_sub(sold.proceeds) == Some(loss)
            } else {
                loss <= sold.basis
            },
        || "Match disagrees with the source loss".into(),
    )?;
    let carried = u64::part_of(loss, sold.matched + m.shares, sold.shares)
        - u64::part_of(loss, sold.matched, sold.shares);
    require(carried == m.amount, || {
        "Match has an incorrect share of the source loss".into()
    })?;
    let person = *state
        .people
        .get(&acquirer)
        .ok_or_else(|| prerequisite("Unknown replacement owner"))?;
    let book = state.book(&m.account, "OwnedLossMatched")?;
    let index = book.index;
    let slot = book
        .slot(m.lot_id)
        .ok_or_else(|| prerequisite("Unknown replacement lot"))?;
    let lot = &book.lots[slot];
    let acquired = lot
        .acquired()
        .filter(|_| !lot.inherited)
        .ok_or_else(|| prerequisite("No replacement purchase evidence"))?;
    let held = state.proved.owner_shares(index, slot, person);
    require(
        acquired <= now && !lot.legacy_used[c] && held >= m.shares,
        || "Replacement owner lacks available shares".into(),
    )?;
    let key = state.key(c, book, slot);
    let (entry_shares, cost) = state.proved.entry(c, person, key);
    require(
        m.denied || (entry_shares > 0 && cost.checked_add(m.amount).is_some()),
        || "Replacement basis exceeds its bounds".into(),
    )?;
    let parts = if c == US {
        let original = state.read_us_parts(book, slot, person);
        let free: u64 = original
            .iter()
            .filter(|part| !part.matched)
            .map(|part| part.shares)
            .sum();
        require(m.shares <= free, || {
            "US replacement shares already used".into()
        })?;
        let holding_start = if m.denied {
            None
        } else {
            Some(
                crate::replacement::holding_start(sold.holding_start, sale.at, acquired)
                    .map_err(prerequisite)?,
            )
        };
        let mut left = m.shares;
        let mut allocated = 0;
        let mut parts = Vec::new();
        for mut part in original {
            if !part.matched && left != 0 {
                let n = left.min(part.shares);
                let mut piece = part.take(n);
                left -= n;
                piece.matched = true;
                if let Some(start) = holding_start {
                    let through = u64::part_of(m.amount, m.shares - left, m.shares);
                    piece.basis += through - allocated;
                    allocated = through;
                    piece.holding_start = start;
                }
                parts.push(piece);
            }
            if part.shares != 0 {
                parts.push(part);
            }
        }
        Some(parts)
    } else {
        let used = lot.ca_used.get(&person).copied().unwrap_or(0);
        require(m.shares <= held.saturating_sub(used), || {
            "Canadian replacement shares already used".into()
        })?;
        None
    };
    m.tax_year = sale.at.year();
    if !m.denied {
        assert!(state.proved.defer(c, person, key, m.amount));
    }
    let book = state.book_mut(&m.account, "OwnedLossMatched")?;
    let lot = &mut book.lots[slot];
    if let Some(parts) = parts {
        lot.us_parts.insert(person, parts);
    } else {
        *lot.ca_used.entry(person).or_default() += m.shares;
    }
    // US capacity lives on the portions that still hold shares. The legacy
    // summary can exceed live shares after a matched portion is sold.
    lot.used[c] = lot.used[c].saturating_add(m.shares);
    book.active = true;
    let sale = state.sales.get_mut(&m.sale).expect("validated source sale");
    let sold = &mut sale.portions[c][source];
    sold.loss = Some(loss);
    sold.matched += m.shares;
    sold.matched_loss += m.amount;
    sale.matched[c] += m.shares;
    sale.matched_loss[c] += m.amount;
    state.matches.push(m);
    Ok(())
}

fn prerequisite(reason: &str) -> ProjectionError {
    ProjectionError::MissingPrerequisite(reason.into())
}
