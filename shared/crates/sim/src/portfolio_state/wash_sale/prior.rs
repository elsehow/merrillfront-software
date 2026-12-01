//! US matches against known, still-owned in-model purchase parts. Original
//! broker history has unknown capacity and is never admitted through this path.
//! Canadian end-window ownership/finalization remains a separate operation.
use super::*;
use std::hash::{DefaultHasher, Hash, Hasher};

mod candidates;
use candidates::SaleCandidates;

impl ReplacementJournal {
    /// Caller stages journal, runtime account and pooled book together. Owned
    /// unmatched parts determine capacity, not a remaining-dollar balance or a
    /// reused creation-time cursor. Each matched share is permanently marked.
    pub(in crate::portfolio_state) fn match_prior_us_staged(
        &mut self,
        account_id: AccountId,
        account: &mut RuntimeAccount,
        at: Date,
        valuation: AccountingValuation,
        book: Option<&mut tax::ca::acb_book::Book>,
    ) -> Result<(), &'static str> {
        if self.household_us {
            if book.is_none() {
                return Err("household matching requires bound custody");
            }
            return Ok(());
        }
        let candidates = self.prior_sale_indices(account_id, at);
        let mut candidates = SaleCandidates::indexed(
            self.sales.get(&account_id).map_or(&[], Vec::as_slice),
            &candidates,
        );
        self.match_prior_us_candidates(account_id, account, at, valuation, book, &mut candidates)
    }

    fn prior_sale_indices(&self, account: AccountId, at: Date) -> Vec<usize> {
        self.sales
            .get(&account)
            .into_iter()
            .flatten()
            .enumerate()
            .filter(|(_, sale)| {
                // Available purchases are inside the same window ending at
                // `at`. An earlier sale cannot occur on/after any of them.
                // Retain future records rather than assume journal ordering;
                // the existing per-purchase checks still decide every match.
                sale.at > at || WINDOW.contains_delta(sale.at.days_until(&at))
            })
            .map(|(index, _)| index)
            .collect()
    }

    /// One matching implementation. Candidate indexing is an acceleration,
    /// never removal of historical evidence or a new matching/tax rule.
    /// Tests also run this with all indices to check exact state equivalence.
    fn match_prior_us_candidates(
        &mut self,
        account_id: AccountId,
        account: &mut RuntimeAccount,
        at: Date,
        valuation: AccountingValuation,
        mut book: Option<&mut tax::ca::acb_book::Book>,
        candidates: &mut SaleCandidates,
    ) -> Result<(), &'static str> {
        if !matches!(
            account.account_type,
            domain::AccountType::Taxable | domain::AccountType::CaNonRegistered
        ) || !self
            .sales
            .get(&account_id)
            .is_some_and(|sales| sales.iter().any(|s| s.us.shares > 0.))
        {
            return Ok(());
        }
        let mut available = Vec::new();
        for lot in account.lots_iter().filter(|l| l.quantity > 0.) {
            let Some(part) = self.parts.get(&(account_id, lot.id)) else {
                continue;
            };
            let acquisition = self
                .acquisitions
                .get(&(account_id, part.acquisition))
                .ok_or("prior replacement part has no acquisition")?;
            if !part.us_matched
                && acquisition.us_purchase_eligible
                && acquisition.at <= at
                && WINDOW.contains_delta(acquisition.at.days_until(&at))
            {
                available.push((
                    acquisition.at,
                    acquisition.order,
                    lot.id,
                    book.is_none().then(|| lot.clone()),
                    part.start,
                    part.exact_span.as_ref().map(|(start, _)| start.clone()),
                ));
            }
        }
        available.sort_by(|a, b| {
            // Lineage is immutable while collecting/sorting the roster. Cache
            // its ordering fields once rather than probing the large journal
            // twice for every sort comparison. Keep the old lookup in the
            // scanning oracle so equality tests also check this acceleration.
            #[cfg(test)]
            if matches!(candidates, SaleCandidates::Scanning(_)) {
                let x = &self.parts[&(account_id, a.2)];
                let y = &self.parts[&(account_id, b.2)];
                return a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then_with(|| {
                    match (&x.exact_span, &y.exact_span) {
                        (Some((x, _)), Some((y, _))) => x.cmp(y),
                        _ => x.start.total_cmp(&y.start),
                    }
                });
            }
            a.0.cmp(&b.0)
                .then(a.1.cmp(&b.1))
                .then_with(|| match (&a.5, &b.5) {
                    (Some(x), Some(y)) => x.cmp(y),
                    _ => a.4.total_cmp(&b.4),
                })
        });
        // Legacy (unbound) custody can create many parts in one pass. Track
        // live IDs once and update them after each replacement instead of
        // rebuilding the entire account-sized set for every purchase part.
        // Native pooled custody retains its own exact collision validation.
        let mut live_ids: Option<std::collections::HashSet<_>> = None;
        let mut legacy_parts = BTreeMap::new();
        for (purchased, _, id, original, _, _) in available {
            let original = match original {
                Some(original) => original,
                None => account
                    .lots_iter()
                    .find(|l| l.id == id)
                    .ok_or("prior replacement lot missing")?
                    .clone(),
            };
            let parent = self.parts[&(account_id, id)].clone();
            if original.purchased_at != Some(purchased)
                || (book.is_none() && original.quantity > parent.partition_quantity)
            {
                return Err("prior replacement differs from its original acquisition interval");
            }
            // Within a homogeneous part, dispositions remove its prefix.
            // Keeping the suffix never resurrects shares already disposed of.
            let origin = (parent.end - original.quantity).max(parent.start);
            if book.is_none() && (origin < parent.start || origin >= parent.end) {
                continue;
            }
            let exact = book
                .as_deref()
                .map(|b| {
                    crate::realization::pooled::ReplacementCustody::from_book(b, account_id, id)
                })
                .transpose()?;
            let exact_origin = if let Some(units) = exact {
                let span = parent
                    .exact_span
                    .as_ref()
                    .ok_or("native prior replacement lacks exact lineage")?;
                Some(super::lineage::retained_origin(span, units.units)?)
            } else {
                None
            };
            let mut partition = exact.map(|custody| {
                crate::realization::pooled::ReplacementPartition::new(custody, original.quantity)
            });
            let mut segments = Vec::new();
            let mut reversals = Vec::new();
            let mut cursor = 0.;
            let mut exact_cursor = ExactUnits::default();
            let sales = self
                .sales
                .get_mut(&account_id)
                .expect("checked sale account");
            let mut next = 0;
            while let Some((position, index)) =
                candidates.next(sales, &original.symbol, purchased, next, |shares| {
                    // Native custody validates owner/property even when a
                    // positive balance cannot make a representable match.
                    // Preserve those errors; geometric pruning is legacy-only.
                    exact.is_some()
                        || LossBalance::floating_matching_end(shares, cursor, original.quantity)
                            .is_some_and(|end| {
                                (origin + cursor).min(parent.end) < (origin + end).min(parent.end)
                            })
                })
            {
                next = position + 1;
                let sale = &mut sales[index];
                // Once this live part is exhausted, later sales cannot match it.
                if cursor >= original.quantity {
                    break;
                }
                if sale.us.shares <= 0.
                    || sale.source.tax.symbol != original.symbol
                    || purchased > sale.at
                    || !WINDOW.contains_delta(purchased.days_until(&sale.at))
                {
                    continue;
                }
                if let Some(book) = book.as_deref()
                    && (book.tax_owner(account_id)? != sale.member
                        || book.property_units(account_id, id)?
                            != book.property_units(account_id, sale.source.lot_id)?)
                {
                    return Err(
                        "prior replacement requires the same bound owner, property and native units",
                    );
                }
                let start = cursor;
                let (us, exact_span) = sale.us.consume_bound(
                    &mut cursor,
                    original.quantity,
                    partition.as_mut().map(|p| (&mut exact_cursor, p)),
                    |start, end| {
                        // Both the custody partition and original lineage must be
                        // representable. Never spend capacity for collapsed spans.
                        (origin + start).min(parent.end) < (origin + end).min(parent.end)
                    },
                );
                if us > 0. {
                    let holding_start = transferred_holding_start(sale, purchased);
                    segments.push(MatchedShares {
                        us_treatment: crate::portfolio_state::UsReplacementTreatment::TaxableBasis,
                        exact_span,
                        start,
                        end: cursor,
                        us,
                        ca: 0.,
                        holding_start: Some(holding_start),
                    });
                    for line in sale
                        .source
                        .tax
                        .us_loss_reversal(us)
                        .into_iter()
                        .filter(|l| l.amount > 0.)
                    {
                        reversals.push(AcquisitionReversal {
                            member: sale.member,
                            facet: line.facet,
                            amount: line.amount,
                            at,
                            source_at: Some(sale.at),
                            valuation,
                        });
                    }
                }
            }
            if segments.is_empty() {
                continue;
            }
            let mut hasher = DefaultHasher::new();
            ("prior-replacement-parts", account_id, id, at).hash(&mut hasher);
            let seed = hasher.finish();
            let parts = if let Some(book) = book.as_deref_mut() {
                crate::realization::pooled::apply_replacement_staged(
                    account_id,
                    account,
                    crate::realization::pooled::Replacement {
                        source: id,
                        segments,
                        valuation,
                        seed,
                    },
                    &mut 0,
                    book,
                )?
            } else {
                let parts = replacement_parts(original, &segments, seed, &mut 0)?;
                // Collision semantics are unchanged, but a purchase can be cut
                // into many fragments. Avoid scanning all live custody for
                // every generated part (quadratic in the number of lots).
                #[cfg(test)]
                if matches!(candidates, SaleCandidates::Scanning(_)) {
                    // Retain the former full scan as the equivalence oracle.
                    live_ids = None;
                }
                let live_ids = live_ids
                    .get_or_insert_with(|| account.lots_iter().map(|live| live.id).collect());
                if parts
                    .iter()
                    .any(|(part, _)| part.id != id && live_ids.contains(&part.id))
                {
                    return Err("prior replacement part collides with live custody");
                }
                live_ids.remove(&id);
                live_ids.extend(parts.iter().map(|(part, _)| part.id));
                let lineage = parts.iter().map(|(lot, p)| (lot.id, p.clone())).collect();
                let lots: Vec<_> = parts.into_iter().map(|(lot, _)| lot).collect();
                if candidates.stage_legacy_parts() {
                    // Each available source appears exactly once. Matching only
                    // mutates that source; its generated children are not in
                    // the available roster. Preserve original vector order in
                    // one final pass, avoiding a search and shifting the entire
                    // tail of a large lot vector for every replacement.
                    legacy_parts.insert(id, lots);
                } else {
                    let sleeve = if account.equity.lots.iter().any(|l| l.id == id) {
                        &mut account.equity
                    } else {
                        &mut account.bond
                    };
                    let index = sleeve
                        .lots
                        .iter()
                        .position(|l| l.id == id)
                        .ok_or("prior replacement sleeve missing")?;
                    sleeve.lots.splice(index..=index, lots);
                }
                lineage
            };
            for (part_id, mut part) in parts {
                if part_id != id
                    && (self.parts.contains_key(&(account_id, part_id))
                        || self.acquisitions.contains_key(&(account_id, part_id)))
                {
                    return Err("prior replacement part reused journal identity");
                }
                part.acquisition = parent.acquisition;
                if let Some(origin) = &exact_origin {
                    let local = part
                        .exact_span
                        .take()
                        .ok_or("native replacement lost exact lineage")?;
                    let (start, end) = super::lineage::translated(
                        local,
                        origin,
                        parent.exact_span.as_ref().unwrap(),
                    )?;
                    part.start = start
                        .to_f64()
                        .ok_or("replacement lineage cannot be displayed")?;
                    part.end = end
                        .to_f64()
                        .ok_or("replacement lineage cannot be displayed")?;
                    part.exact_span = Some((start, end));
                } else {
                    // Only coordinate rounding is clamped. Owned quantities and
                    // loss capacity stay in the original local share units.
                    part.start = (part.start + origin).min(parent.end);
                    part.end = (part.end + origin).min(parent.end);
                }
                part.ca_matched |= parent.ca_matched;
                self.parts.insert((account_id, part_id), part);
            }
            self.pending_reversals.extend(reversals);
        }
        if !legacy_parts.is_empty() {
            for sleeve in [&mut account.equity, &mut account.bond] {
                let mut replaced = Vec::with_capacity(sleeve.lots.len());
                for lot in std::mem::take(&mut sleeve.lots) {
                    if let Some(parts) = legacy_parts.remove(&lot.id) {
                        replaced.extend(parts);
                    } else {
                        replaced.push(lot);
                    }
                }
                sleeve.lots = replaced;
            }
            if !legacy_parts.is_empty() {
                return Err("prior replacement sleeve missing");
            }
        }
        if let Some(sales) = self.sales.get_mut(&account_id) {
            sales.retain(|s| s.us.shares > 0. || s.ca.shares > 0.);
            if sales.is_empty() {
                self.sales.remove(&account_id);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const START: f64 = 1.885_577_567_797_138_3e-5;
    const END: f64 = 1.885_609_609_950_914e-5;
    const OWNED: f64 = 3.204_215_377_559_469_4e-10;
    fn date(day: u32) -> Date {
        Date::from_ymd(2026, 6, day).unwrap()
    }
    fn valuation() -> AccountingValuation {
        AccountingValuation::new(rust_decimal::Decimal::ONE, rust_decimal::Decimal::ONE).unwrap()
    }
    fn fixture_at(
        start: f64,
        end: f64,
        owned: f64,
        quantity: f64,
    ) -> (ReplacementJournal, RuntimeAccount, AccountId, MemberId) {
        fixture_on(start, end, owned, quantity, date(2))
    }
    fn fixture_on(
        start: f64,
        end: f64,
        owned: f64,
        quantity: f64,
        purchased: Date,
    ) -> (ReplacementJournal, RuntimeAccount, AccountId, MemberId) {
        let mut state = PortfolioState::new(100., 1.);
        let (id, mut account) = state.accounts.pop_first().unwrap();
        account.account_type = domain::AccountType::Taxable;
        let lot = &mut account.equity.lots[0];
        lot.symbol = Symbol::new("A");
        lot.quantity = end;
        lot.purchased_at = Some(purchased);
        lot.acquired_at = purchased;
        let lot_id = lot.id;
        let mut journal = ReplacementJournal::default();
        journal
            .capture(
                id,
                &mut account,
                [(AssetClass::Equity, lot_id)],
                purchased,
                valuation(),
                None,
            )
            .unwrap();
        journal.parts.get_mut(&(id, lot_id)).unwrap().start = start;
        journal
            .parts
            .get_mut(&(id, lot_id))
            .unwrap()
            .partition_quantity = owned;
        // A surviving suffix after earlier dispositions/partitions. The two
        // independent float computations reproduce the real failed control.
        account.equity.lots[0].quantity = quantity;
        (journal, account, id, MemberId::new())
    }
    fn loss(quantity: f64) -> SellLine {
        SellLine {
            lot_id: LotId::new(),
            exact_quantity: None,
            acb_transaction: None,
            quantity,
            unit_proceeds: 1.,
            tax: crate::realization::SoldLotTax {
                symbol: Symbol::new("A"),
                acquired_at: date(1),
                purchased_at: Some(date(1)),
                us_short_term_loss_as_long_term: 0.,
                us_facet: TaxFacet::RealizedSTCGUS,
                us_gain: -1e-10,
                ca_gain: 0.,
            },
        }
    }

    #[test]
    fn prior_purchase_reverses_both_characters_without_double_basis_or_capacity() {
        let (mut journal, mut account, id, owner) = fixture_at(0., 25., 25., 25.);
        let original_basis = account.equity.lots[0].basis.us_per_unit;
        let mut sold = loss(100.);
        sold.tax.us_gain = -250.;
        sold.tax.ca_gain = 0.;
        sold.tax.us_short_term_loss_as_long_term = 200.;
        journal.record(id, owner, &[sold], date(3), valuation(), 1.);
        journal
            .match_prior_us_staged(id, &mut account, date(3), valuation(), None)
            .unwrap();
        let sum = |facet| {
            journal
                .pending_reversals
                .iter()
                .filter(|r| r.facet == facet)
                .map(|r| r.amount)
                .sum::<f64>()
        };
        assert_eq!(sum(TaxFacet::RealizedLTCGUS), 50.);
        assert_eq!(sum(TaxFacet::RealizedSTCGUS), 12.5);
        assert_eq!(
            account.equity.lots.iter().map(|l| l.quantity).sum::<f64>(),
            25.
        );
        assert!(
            account
                .equity
                .lots
                .iter()
                .all(|l| l.basis.us_per_unit == original_basis + 2.5)
        );
        let before = journal.clone();
        journal
            .match_prior_us_staged(id, &mut account, date(3), valuation(), None)
            .unwrap();
        assert_eq!(journal, before);
    }
    #[test]
    fn indexed_prior_matches_are_identical_to_scanning_all_retained_sales() {
        use chrono::Datelike;
        let day = |offset| {
            let d = chrono::NaiveDate::from_ymd_opt(2026, 6, 30).unwrap()
                + chrono::Duration::days(offset);
            Date::from_ymd(d.year(), d.month(), d.day()).unwrap()
        };
        // Cover inclusive/expired purchases, current and future records, and
        // deliberately unsorted sale history. The oracle executes the SAME
        // matching code, with its former unfiltered sale-index sequence.
        for purchased in [-31, -30, -29, -1, 0, 1] {
            for reverse in [false, true] {
                let (mut journal, mut account, id, owner) =
                    fixture_on(0., 4., 4., 4., day(purchased));
                for offset in (-350..-94).chain([-31, -30, -29, -1, 0, 1, 29, 30, 31, 400]) {
                    let mut sale = loss(0.25);
                    sale.tax.acquired_at = Date::from_ymd(2020, 1, 1).unwrap();
                    sale.tax.purchased_at = Some(sale.tax.acquired_at);
                    sale.tax.us_gain = -0.5;
                    if offset % 5 == 0 {
                        sale.tax.symbol = Symbol::new("OTHER");
                    }
                    journal.record(id, owner, &[sale], day(offset), valuation(), 1.);
                }
                if reverse {
                    journal.sales.get_mut(&id).unwrap().reverse();
                }
                let mut unfiltered = journal.clone();
                let mut unfiltered_account = account.clone();
                let all: Vec<_> = (0..journal.sales[&id].len()).collect();
                let candidates = journal.prior_sale_indices(id, day(0));
                assert_eq!(candidates.len(), 9);
                assert_eq!(all.len(), 266);
                let expired: Vec<_> = journal.sales[&id]
                    .iter()
                    .filter(|s| s.at < day(-30))
                    .cloned()
                    .collect();
                journal
                    .match_prior_us_staged(id, &mut account, day(0), valuation(), None)
                    .unwrap();
                unfiltered
                    .match_prior_us_candidates(
                        id,
                        &mut unfiltered_account,
                        day(0),
                        valuation(),
                        None,
                        &mut SaleCandidates::Scanning(all),
                    )
                    .unwrap();
                assert_eq!(journal, unfiltered);
                assert_eq!(account, unfiltered_account);
                assert_eq!(
                    journal.sales[&id]
                        .iter()
                        .filter(|s| s.at < day(-30))
                        .cloned()
                        .collect::<Vec<_>>(),
                    expired
                );
            }
        }
    }
    #[test]
    fn indexed_prior_matches_preserve_multi_purchase_order_and_both_tax_ledgers() {
        for reverse in [false, true] {
            let (mut journal, mut account, id, owner) = fixture_at(0., 1., 1., 1.);
            let template = account.equity.lots[0].clone();
            // Interleave properties and acquisition dates. Each sale retains
            // Canadian loss capacity after its US capacity is consumed, so the
            // journal cannot simply delete the records skipped by the index.
            for i in 1..256 {
                let mut lot = template.clone();
                lot.id = LotId::from_path_local(91, i);
                lot.symbol = Symbol::new(["A", "B", "C", "D"][i as usize % 4]);
                let purchased = date(1 + (i % 4) as u32);
                lot.purchased_at = Some(purchased);
                lot.acquired_at = purchased;
                let lot_id = lot.id;
                let asset = if i % 2 == 0 {
                    AssetClass::Equity
                } else {
                    AssetClass::Bond
                };
                lot.asset_class = asset;
                match asset {
                    AssetClass::Equity => account.equity.lots.push(lot),
                    AssetClass::Bond => account.bond.lots.push(lot),
                    _ => unreachable!(),
                }
                journal
                    .capture(
                        id,
                        &mut account,
                        [(asset, lot_id)],
                        purchased,
                        valuation(),
                        None,
                    )
                    .unwrap();
            }
            for i in 0..512 {
                let mut sale = loss(0.25);
                sale.tax.symbol = Symbol::new(["A", "B", "C", "D", "UNOWNED"][i % 5]);
                sale.tax.us_gain = if i % 7 == 0 { 0. } else { -0.5 };
                sale.tax.ca_gain = -0.75;
                if i % 2 == 0 {
                    sale.tax.acquired_at = Date::from_ymd(2020, 1, 1).unwrap();
                    sale.tax.us_facet = TaxFacet::RealizedLTCGUS;
                }
                journal.record(
                    id,
                    owner,
                    &[sale],
                    date(2 + (i % 4) as u32),
                    valuation(),
                    1.,
                );
            }
            if reverse {
                journal.sales.get_mut(&id).unwrap().reverse();
            }
            let mut reference = journal.clone();
            let mut reference_account = account.clone();
            let all = (0..journal.sales[&id].len()).collect();
            let canadian: Vec<_> = journal.sales[&id].iter().map(|s| s.ca.clone()).collect();
            journal
                .match_prior_us_staged(id, &mut account, date(6), valuation(), None)
                .unwrap();
            reference
                .match_prior_us_candidates(
                    id,
                    &mut reference_account,
                    date(6),
                    valuation(),
                    None,
                    &mut SaleCandidates::Scanning(all),
                )
                .unwrap();
            // Exact comparison includes order, identities, both unit bases,
            // holding dates, capacity, lineage and income reversal buckets.
            assert_eq!(journal, reference);
            assert_eq!(account, reference_account);
            assert_eq!(
                journal.sales[&id]
                    .iter()
                    .map(|s| s.ca.clone())
                    .collect::<Vec<_>>(),
                canadian
            );
            assert!(
                journal
                    .pending_reversals
                    .iter()
                    .any(|r| r.facet == TaxFacet::RealizedSTCGUS)
            );
            assert!(
                journal
                    .pending_reversals
                    .iter()
                    .any(|r| r.facet == TaxFacet::RealizedLTCGUS)
            );
            assert!(
                journal.sales[&id]
                    .iter()
                    .any(|s| s.us.shares == 0. && s.ca.shares > 0.)
            );
        }
    }

    #[test]
    fn indexed_prior_order_uses_lineage_even_when_custody_parts_are_reversed() {
        let (mut journal, mut account, id, owner) = fixture_at(0., 8., 8., 8.);
        let original = account.equity.lots[0].clone();
        let segments: Vec<_> = (0..8)
            .map(|i| MatchedShares {
                us_treatment: crate::portfolio_state::UsReplacementTreatment::TaxableBasis,
                exact_span: None,
                start: f64::from(i),
                end: f64::from(i + 1),
                us: 0.,
                ca: f64::from(i + 1),
                holding_start: None,
            })
            .collect();
        let parts = replacement_parts(original, &segments, 112, &mut 0).unwrap();
        assert_eq!(parts.len(), 8);
        account.equity.lots.clear();
        for (lot, part) in parts.into_iter().rev() {
            journal.parts.insert((id, lot.id), part);
            account.equity.lots.push(lot);
        }
        let mut sale = loss(3.5);
        sale.tax.us_gain = -7.;
        journal.record(id, owner, &[sale], date(3), valuation(), 1.);
        let mut scanned = journal.clone();
        let mut scanned_account = account.clone();
        journal
            .match_prior_us_staged(id, &mut account, date(3), valuation(), None)
            .unwrap();
        scanned
            .match_prior_us_candidates(
                id,
                &mut scanned_account,
                date(3),
                valuation(),
                None,
                &mut SaleCandidates::Scanning(vec![0]),
            )
            .unwrap();
        assert_eq!(journal, scanned);
        assert_eq!(account, scanned_account);
        for lot in account.lots_iter() {
            let part = &journal.parts[&(id, lot.id)];
            assert_eq!(part.us_matched, part.start < 3.5);
            assert!(part.ca_matched);
        }
        assert_eq!(
            journal
                .pending_reversals
                .iter()
                .map(|r| r.amount)
                .sum::<f64>(),
            7.
        );
    }

    #[test]
    fn indexed_geometry_retains_residuals_for_later_representable_purchases() {
        let (mut journal, mut account, id, owner) = fixture_at(1e10, 1e10 + 1., 1., 1.);
        let mut later = account.equity.lots[0].clone();
        later.id = LotId::new();
        later.quantity = 1e-18;
        let later_id = later.id;
        account.equity.lots.push(later);
        journal
            .capture(
                id,
                &mut account,
                [(AssetClass::Equity, later_id)],
                date(2),
                valuation(),
                None,
            )
            .unwrap();
        for i in 0..256 {
            let mut sale = loss(if i % 64 == 63 { 0.25 } else { 1e-20 });
            sale.tax.ca_gain = -1e-10;
            journal.record(id, owner, &[sale], date(3), valuation(), 1.);
        }
        let mut scanned = journal.clone();
        let mut scanned_account = account.clone();
        let all = (0..journal.sales[&id].len()).collect();
        journal
            .match_prior_us_staged(id, &mut account, date(3), valuation(), None)
            .unwrap();
        scanned
            .match_prior_us_candidates(
                id,
                &mut scanned_account,
                date(3),
                valuation(),
                None,
                &mut SaleCandidates::Scanning(all),
            )
            .unwrap();
        assert_eq!(journal, scanned);
        assert_eq!(account, scanned_account);
        // The first purchase cannot represent tiny lineage slices. The second
        // is small enough to partition them; they were not rounded away.
        assert!(journal.pending_reversals.len() > 4);
    }

    #[test]
    fn rounded_legacy_suffix_matches_once_without_minting_shares() {
        const {
            assert!(OWNED > END - START);
        } // Former assertion rejected this valid lot.
        assert_eq!(START + OWNED, END);
        let (mut journal, mut account, id, owner) = fixture_at(START, END, OWNED, OWNED);
        journal.record(id, owner, &[loss(OWNED)], date(3), valuation(), 1.);
        journal
            .match_prior_us_staged(id, &mut account, date(3), valuation(), None)
            .unwrap();
        assert_eq!(account.lots_iter().map(|l| l.quantity).sum::<f64>(), OWNED);
        assert_eq!(
            journal
                .pending_reversals
                .iter()
                .map(|r| r.amount)
                .sum::<f64>(),
            1e-10
        );
        assert!(account.lots_iter().all(|l| l.purchased_at == Some(date(2))));
        journal.pending_reversals.clear();
        journal.record(id, owner, &[loss(OWNED)], date(4), valuation(), 1.);
        journal
            .match_prior_us_staged(id, &mut account, date(4), valuation(), None)
            .unwrap();
        assert!(journal.pending_reversals.is_empty());
    }
    #[test]
    fn translated_endpoint_rounding_does_not_reject_a_valid_partition() {
        let start = 6.455_856_227_189_231e-2;
        let end = 0.246_209_364_469_986_79;
        let owned = 1.816_508_021_980_944_9e-1;
        assert!(start + owned > end);
        let (mut journal, mut account, id, owner) = fixture_at(start, end, owned, owned);
        journal.record(id, owner, &[loss(owned)], date(3), valuation(), 1.);
        journal
            .match_prior_us_staged(id, &mut account, date(3), valuation(), None)
            .unwrap();
        assert_eq!(account.lots_iter().map(|l| l.quantity).sum::<f64>(), owned);
        assert_eq!(
            journal
                .pending_reversals
                .iter()
                .map(|r| r.amount)
                .sum::<f64>(),
            1e-10
        );
        journal.pending_reversals.clear();
        journal.record(id, owner, &[loss(owned)], date(4), valuation(), 1.);
        journal
            .match_prior_us_staged(id, &mut account, date(4), valuation(), None)
            .unwrap();
        assert!(journal.pending_reversals.is_empty());
    }
    #[test]
    fn generated_prior_part_cannot_collide_with_existing_custody() {
        let (mut journal, mut account, id, owner) = fixture_at(START, END, OWNED, OWNED);
        let original = account.equity.lots[0].clone();
        let mut hasher = DefaultHasher::new();
        ("prior-replacement-parts", id, original.id, date(3)).hash(&mut hasher);
        let mut collision = original.clone();
        collision.id = LotId::from_path_local(hasher.finish(), 0);
        account.bond.lots.push(collision);
        journal.record(id, owner, &[loss(OWNED / 2.)], date(3), valuation(), 1.);
        assert_eq!(
            journal.match_prior_us_staged(id, &mut account, date(3), valuation(), None),
            Err("prior replacement part collides with live custody")
        );
    }
    #[test]
    fn genuinely_oversized_legacy_suffix_is_still_rejected() {
        let (mut journal, mut account, id, owner) = fixture_at(START, END, OWNED, OWNED * 2.);
        journal.record(id, owner, &[loss(OWNED)], date(3), valuation(), 1.);
        let before = journal.clone();
        assert!(
            journal
                .match_prior_us_staged(id, &mut account, date(3), valuation(), None)
                .is_err()
        );
        assert_eq!(journal, before);
    }
}
