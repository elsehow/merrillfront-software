//! Same-owner and declared-spouse US matching over declared property identities and exact custody.
//! Eligibility/order live here; monetary allocation and custody partitioning
//! remain the existing shared implementations. Imported capacity stays unknown.
use super::*;
use rust_decimal::Decimal;
use std::hash::{DefaultHasher, Hash, Hasher};
use tax::ca::acb_book::Book;

impl PortfolioState {
    /// Admit household US matching before any opening execution. This does not
    /// declare spousal related-party scope, imported purchase capacity, or CA
    /// retirement treatment. Canadian window accounting remains independent.
    pub fn begin_household_us_matching(&mut self) -> Result<(), &'static str> {
        let book = self
            .pooled_book
            .as_ref()
            .ok_or("household matching requires its book")?;
        super::super::pooled::validate_bound_accounts(&self.accounts, &self.accounts, book)?;
        let journal = &mut self.replacement_journal;
        if journal.household_us {
            return Ok(());
        }
        if journal.canadian_finalization.is_none()
            || journal.opening_seeded
            || !journal.sales.is_empty()
            || !journal.acquisitions.is_empty()
            || !journal.parts.is_empty()
            || !journal.pending_reversals.is_empty()
            || !journal.inherited_losses.is_empty()
            || !journal.closed_inherited_losses.is_empty()
        {
            return Err(
                "household US matching requires canonical CA accounting and an unexecuted journal",
            );
        }
        journal.household_us = true;
        Ok(())
    }
}

impl LossSale {
    fn use_property_coordinates(&mut self, scale: Decimal) -> Result<(), &'static str> {
        if scale <= Decimal::ZERO {
            return Err("invalid US property conversion");
        }
        if let Some(old) = self.us_property_scale {
            return if old == scale {
                Ok(())
            } else {
                Err("US loss property conversion changed")
            };
        }
        let units = self
            .us
            .exact_shares
            .as_ref()
            .ok_or("household US loss requires exact sale custody")?
            .multiply_decimal_units(scale)
            .ok_or("invalid US property conversion")?;
        let shares = display_units(&units)
            .filter(|n| *n > 0.)
            .ok_or("US property capacity cannot be displayed")?;
        self.us.exact_shares = Some(units);
        self.us.shares = shares;
        self.us_property_scale = Some(scale);
        Ok(())
    }
}

impl LossBalance {
    /// The loss is in common property coordinates; the partition and emitted
    /// segment stay in the replacement account's native units. Spend capacity
    /// only after the EXISTING exact allocator and partition admit both cuts.
    fn consume_property(
        &mut self,
        cursor: &mut ExactUnits,
        scale: Decimal,
        partition: &mut crate::realization::pooled::ReplacementPartition,
    ) -> Result<Option<(f64, lineage::ExactSpan)>, &'static str> {
        let mut property_cursor = cursor
            .multiply_decimal_units(scale)
            .ok_or("invalid US property scale")?;
        let property_quantity = partition
            .quantity()
            .multiply_decimal_units(scale)
            .ok_or("invalid US property scale")?;
        if property_cursor == property_quantity || self.shares == 0. {
            return Ok(None);
        }
        let mut native = None;
        let mut stage = "loss_amount_allocation";
        let matched = self.consume_exact(&mut property_cursor, &property_quantity, |a, b| {
            stage = "native_start_coordinate";
            let Some(start) = a.divide_decimal_units(scale) else {
                return false;
            };
            stage = "native_end_coordinate";
            let Some(end) = b.divide_decimal_units(scale) else {
                return false;
            };
            stage = "custody_partition";
            if !partition.admit_exact(&start, &end) {
                return false;
            }
            native = Some((start, end));
            true
        });
        let Some((amount, _)) = matched else {
            // Keep the failing geometry in the retained diagnostic stderr.
            // No account identities or source reports are needed to reproduce
            // the numerical case, and no capacity has been consumed on error.
            eprintln!(
                "ERROR us_replacement_partition: {}",
                serde_json::json!({
                    "stage":stage, "native_cursor":cursor.to_string(),
                    "native_quantity":partition.quantity().to_string(),
                    "property_scale":scale.to_string(),
                    "property_cursor":property_cursor.to_string(),
                    "property_quantity":property_quantity.to_string(),
                    "remaining_property_units":self.exact_shares.as_ref().map(ToString::to_string),
                    "remaining_display_shares":self.shares, "remaining_loss":self.loss,
                })
            );
            return Err("US replacement requires an unrepresentable exact custody partition");
        };
        let span = native.expect("admitted native property interval");
        *cursor = span.1.clone();
        Ok(Some((amount, span)))
    }
}

impl ReplacementJournal {
    /// Caller stages the entire household and book. Run after EACH sale/buy,
    /// before another account can dispose of a basis-adjusted replacement.
    pub(in crate::portfolio_state) fn match_household_us_staged(
        &mut self,
        accounts: &mut BTreeMap<AccountId, RuntimeAccount>,
        at: Date,
        valuation: AccountingValuation,
        book: &mut Book,
    ) -> Result<(), &'static str> {
        if !self.household_us {
            return Ok(());
        }
        if self.canadian_finalization.is_none() {
            return Err("household US matching requires canonical CA accounting");
        }
        let mut sales = Vec::new();
        for (account, records) in &self.sales {
            for (index, sale) in records.iter().enumerate() {
                if sale.us.shares <= 0.
                    || sale.at > at
                    || !WINDOW.contains_delta(sale.at.days_until(&at))
                {
                    continue;
                }
                let transaction = sale
                    .source
                    .acb_transaction
                    .ok_or("household loss lacks execution order")?;
                sales.push((sale.at, transaction, *account, index));
            }
        }
        if sales.is_empty() {
            return Ok(());
        }
        if book.accounting_date() != Some(at) {
            return Err("household US matching date differs from accounting clock");
        }
        sales.sort_unstable();
        if sales.windows(2).any(|w| w[0].1 == w[1].1) {
            return Err("household loss reuses an execution");
        }
        let mut available = Vec::new();
        for (account_id, account) in accounts.iter() {
            for lot in account.lots_iter().filter(|l| l.quantity > 0.) {
                let Some(part) = self.parts.get(&(*account_id, lot.id)) else {
                    continue;
                };
                let acquisition = self
                    .acquisitions
                    .get(&(*account_id, part.acquisition))
                    .ok_or("household replacement lost its acquisition")?;
                if part.us_matched
                    || !acquisition.us_purchase_eligible
                    || acquisition.at > at
                    || !WINDOW.contains_delta(acquisition.at.days_until(&at))
                {
                    continue;
                }
                let start = part
                    .exact_span
                    .as_ref()
                    .ok_or("household replacement lacks exact lineage")?
                    .0
                    .clone();
                available.push((
                    acquisition.at,
                    acquisition.order,
                    start,
                    *account_id,
                    lot.id,
                ));
            }
        }
        available.sort_unstable();
        if available.is_empty() {
            return Ok(());
        }
        // Resolve the recent loss roster in one history traversal. Repeating
        // a tail scan for every pending sale made account-wide events quadratic.
        let recorded = book.recorded_sales(sales.iter().map(|s| s.1))?;
        for (_, transaction, account, index) in &sales {
            let sale = &self.sales[account][*index];
            crate::realization::pooled::validate_accounted_sale(
                book,
                &recorded[transaction],
                *account,
                sale.member,
                sale.at,
                &sale.source,
                sale.valuation,
            )?;
        }
        for (purchased, _, _, account_id, lot_id) in available {
            let account = accounts
                .get_mut(&account_id)
                .ok_or("household replacement account missing")?;
            let treatment = match account.account_type {
                domain::AccountType::Taxable | domain::AccountType::CaNonRegistered => {
                    UsReplacementTreatment::TaxableBasis
                }
                domain::AccountType::RothIra | domain::AccountType::TraditionalIra => {
                    UsReplacementTreatment::IraPermanentDenial
                }
                _ => return Err("unadmitted household US replacement account"),
            };
            let owner = book.custody_owner(account_id)?;
            let (property, scale) = book.property_units(account_id, lot_id)?;
            let property = property.to_owned();
            let original = account
                .lots_iter()
                .find(|lot| lot.id == lot_id)
                .ok_or("household replacement lot missing")?
                .clone();
            if original.purchased_at != Some(purchased) {
                return Err("household replacement purchase date changed");
            }
            let parent = self.parts[&(account_id, lot_id)].clone();
            let custody = crate::realization::pooled::ReplacementCustody::from_book(
                book, account_id, lot_id,
            )?;
            let origin =
                lineage::retained_origin(parent.exact_span.as_ref().unwrap(), custody.units)?;
            let mut partition =
                crate::realization::pooled::ReplacementPartition::new(custody, original.quantity);
            let mut cursor = ExactUnits::default();
            let mut segments = Vec::new();
            for (_, _, sale_account, index) in &sales {
                let sale = &mut self.sales.get_mut(sale_account).unwrap()[*index];
                if sale.us.shares <= 0.
                    || (sale.member != owner
                        && !spousal::spouses(
                            self.spousal_scope.as_deref(),
                            sale.member,
                            owner,
                            sale.at,
                            purchased,
                        ))
                    || !WINDOW.contains_delta(purchased.days_until(&sale.at))
                {
                    continue;
                }
                let (sold_property, sold_scale) =
                    book.property_units(*sale_account, sale.source.lot_id)?;
                if sold_property != property {
                    continue;
                }
                if book.tax_owner(*sale_account)? != sale.member {
                    return Err("household loss owner changed");
                }
                sale.use_property_coordinates(sold_scale)?;
                let Some((us, span)) =
                    sale.us
                        .consume_property(&mut cursor, scale, &mut partition)?
                else {
                    continue;
                };
                if sale.member != owner
                    && treatment == UsReplacementTreatment::IraPermanentDenial
                    && self
                        .us_assumptions
                        .insert(spousal::SPOUSE_IRA_ASSUMPTION.into())
                {
                    eprintln!(
                        "WARN {}: applying modeled permanent denial to spouse IRA replacement",
                        spousal::SPOUSE_IRA_ASSUMPTION
                    );
                }
                segments.push(MatchedShares {
                    us_treatment: treatment,
                    start: display_units(&span.0)
                        .ok_or("US replacement coordinate cannot be displayed")?,
                    end: display_units(&span.1)
                        .ok_or("US replacement coordinate cannot be displayed")?,
                    exact_span: Some(span),
                    us,
                    ca: 0.,
                    holding_start: (treatment == UsReplacementTreatment::TaxableBasis)
                        .then(|| transferred_holding_start(sale, purchased)),
                });
                for line in sale
                    .source
                    .tax
                    .us_loss_reversal(us)
                    .into_iter()
                    .filter(|l| l.amount > 0.)
                {
                    self.pending_reversals.push(AcquisitionReversal {
                        member: sale.member,
                        facet: line.facet,
                        amount: line.amount,
                        at,
                        source_at: Some(sale.at),
                        valuation,
                    });
                }
            }
            if segments.is_empty() {
                continue;
            }
            let mut hasher = DefaultHasher::new();
            ("household-us-replacement", account_id, lot_id, at).hash(&mut hasher);
            let parts = crate::realization::pooled::apply_replacement_staged(
                account_id,
                account,
                crate::realization::pooled::Replacement {
                    source: lot_id,
                    segments,
                    valuation,
                    seed: hasher.finish(),
                },
                &mut 0,
                book,
            )?;
            for (id, mut part) in parts {
                if id != lot_id
                    && (self.parts.contains_key(&(account_id, id))
                        || self.acquisitions.contains_key(&(account_id, id)))
                {
                    return Err("household replacement reused lineage identity");
                }
                let span = lineage::translated(
                    part.exact_span
                        .take()
                        .ok_or("household replacement lost exact lineage")?,
                    &origin,
                    parent.exact_span.as_ref().unwrap(),
                )?;
                part.acquisition = parent.acquisition;
                part.start =
                    display_units(&span.0).ok_or("household lineage cannot be displayed")?;
                part.end = display_units(&span.1).ok_or("household lineage cannot be displayed")?;
                part.exact_span = Some(span);
                part.ca_matched |= parent.ca_matched;
                self.parts.insert((account_id, id), part);
            }
        }
        self.sales.retain(|_, records| {
            records.retain(|s| s.us.shares > 0. || s.ca.shares > 0.);
            !records.is_empty()
        });
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::purchases::{Instrument, PurchasePolicy};
    use domain::currency::Currency;

    fn date(day: u32) -> Date {
        Date::from_ymd(2026, 6, day).unwrap()
    }
    fn valuation() -> AccountingValuation {
        AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap()
    }
    fn fixture() -> (PortfolioState, Book, AccountId, AccountId) {
        fixture_with_owners(false)
    }
    fn fixture_with_owners(separate: bool) -> (PortfolioState, Book, AccountId, AccountId) {
        let (mut state, book, _, _, _) =
            super::super::tests::pooled_replacement_book_with_owners(separate);
        // Deliberately reverse UUID order relative to the first sale.
        let source = *state.accounts.keys().next_back().unwrap();
        let other = *state.accounts.keys().find(|id| **id != source).unwrap();
        state.accounts.get_mut(&other).unwrap().equity.lots[0]
            .basis
            .us_per_unit = 50.;
        state.accounts.get_mut(&source).unwrap().equity.lots[0]
            .basis
            .us_per_unit = 198.;
        for account in state.accounts.values_mut() {
            account.lot_selection =
                crate::lot_selection::LotSelection::UsHighestBasisWithinSecurity;
        }
        state.install_pooled_book(book).unwrap();
        state.begin_canadian_window_finalization().unwrap();
        state.begin_household_us_matching().unwrap();
        let mut book = state.pooled_book.take().unwrap();
        book.begin_accounting_date(date(3)).unwrap();
        (state, book, source, other)
    }
    fn buy(
        state: &mut PortfolioState,
        book: &mut Book,
        account: AccountId,
        day: u32,
        quantity: f64,
    ) -> LotId {
        buy_declared(state, book, account, day, quantity, ("A", "A-property"))
    }

    fn buy_declared(
        state: &mut PortfolioState,
        book: &mut Book,
        account: AccountId,
        day: u32,
        quantity: f64,
        identity: (&str, &str),
    ) -> LotId {
        buy_on(state, book, account, date(day), quantity, identity)
    }

    fn buy_on(
        state: &mut PortfolioState,
        book: &mut Book,
        account: AccountId,
        at: Date,
        quantity: f64,
        identity: (&str, &str),
    ) -> LotId {
        book.begin_accounting_date(at).unwrap();
        let valuation = state.accounting_valuation();
        let policy = PurchasePolicy {
            equity: [(
                Symbol::new(identity.0),
                Instrument {
                    fraction: 1.,
                    opening_price_usd: 98. * valuation.usd_price_level().to_f64().unwrap(),
                },
            )]
            .into(),
            bond: [(
                Symbol::new("BND"),
                Instrument {
                    fraction: 1.,
                    opening_price_usd: 100. * valuation.usd_price_level().to_f64().unwrap(),
                },
            )]
            .into(),
        };
        state
            .install_purchase_policies(&[(account, policy)].into())
            .unwrap();
        let lot = LotId::new();
        state
            .credit_pooled_purchase(
                account,
                crate::realization::pooled::Purchase {
                    asset: AssetClass::Equity,
                    amount: 98. * quantity,
                    at,
                    valuation,
                    bindings: [(
                        Symbol::new(identity.0),
                        tax::ca::acb_book::PropertyBinding {
                            account,
                            lot,
                            property: identity.1.into(),
                            shares_per_native_unit: Decimal::ONE,
                        },
                    )]
                    .into(),
                },
                book,
            )
            .unwrap();
        lot
    }
    fn sell(
        state: &mut PortfolioState,
        book: &mut Book,
        account: AccountId,
        day: u32,
        quantity: f64,
    ) -> crate::realization::AccountWithdrawal {
        book.begin_accounting_date(date(day)).unwrap();
        state
            .withdraw_pooled_for_tax(
                account,
                Currency::from_f64(98. * quantity),
                date(day),
                valuation(),
                book,
            )
            .unwrap()
    }
    fn matched(state: &PortfolioState, account: AccountId, acquisition: LotId) -> f64 {
        state.accounts[&account]
            .lots_iter()
            .filter(|lot| {
                state
                    .replacement_journal
                    .parts
                    .get(&(account, lot.id))
                    .is_some_and(|p| p.acquisition == acquisition && p.us_matched)
            })
            .map(|l| l.quantity)
            .sum()
    }

    #[test]
    fn household_us_retains_a_wide_remainder_after_a_tiny_exact_match() {
        let quantity: Decimal = "9213.31847492538".parse().unwrap();
        let tiny: Decimal = "0.000000000002976623005925668".parse().unwrap();
        let (mut state, mut book, source, other) = converted_fixture(tiny, Decimal::ONE);
        let purchased = buy(&mut state, &mut book, other, 3, quantity.to_f64().unwrap());
        let original = book.native_position(other, purchased).unwrap().1;
        assert_eq!(original, quantity);
        // A full source exit retains its exact reported quantity. A tiny
        // modeled partial order against a large source has different geometry.
        let sold = sell(
            &mut state,
            &mut book,
            source,
            4,
            2. * tiny.to_f64().unwrap(),
        );
        assert_eq!(sold.equity.sells[0].exact_quantity.unwrap().amount(), tiny);
        let parts: Vec<_> = state.accounts[&other]
            .lots_iter()
            .filter(|lot| {
                state
                    .replacement_journal
                    .parts
                    .get(&(other, lot.id))
                    .is_some_and(|p| p.acquisition == purchased)
            })
            .collect();
        assert!(parts.len() >= 3);
        let quantities: Vec<_> = parts
            .iter()
            .map(|lot| book.native_position(other, lot.id).unwrap().1)
            .collect();
        assert_eq!(ExactUnits::total(quantities).unwrap(), quantity);
        assert!((matched(&state, other, purchased) / tiny.to_f64().unwrap() - 1.).abs() < 1e-14);
        for lot in parts {
            let used = state.replacement_journal.parts[&(other, lot.id)].us_matched;
            assert!((lot.basis.us_per_unit - if used { 198. } else { 98. }).abs() < 1e-9);
        }
        state.pooled_book = Some(book);
        let restored = state.archive().unwrap().restore(None).unwrap();
        assert_eq!(restored, state);
    }

    #[test]
    fn household_us_captured_subquantum_loss_keeps_its_exact_capacity() {
        let mut loss = LossBalance {
            shares: 2.976623005925668e-12,
            loss: 2.6437723174460962e-27,
            exact_shares: Some("0.000000000002976623005925668".parse().unwrap()),
        };
        let original = loss.clone();
        let mut partition = crate::realization::pooled::ReplacementPartition::new(
            crate::realization::pooled::ReplacementCustody::isolated(
                "9213.31847492538".parse().unwrap(),
            ),
            9213.31847492538,
        );
        let mut cursor = ExactUnits::default();
        let (amount, span) = loss
            .consume_property(&mut cursor, Decimal::ONE, &mut partition)
            .unwrap()
            .unwrap();
        assert_eq!(amount, original.loss);
        assert_eq!(span.1, original.exact_shares.unwrap());
        assert_eq!(loss.loss, 0.);
        assert!(loss.exact_shares.as_ref().unwrap().is_zero());
        assert!(
            loss.consume_property(&mut cursor, Decimal::ONE, &mut partition)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn household_us_flows_preserve_unbound_accounts_without_admitting_replacements() {
        use crate::portfolio_state::accounting_flow::FlowAccounting;
        use domain::AccountType;

        for account_type in [
            AccountType::Cash,
            AccountType::Ucrp,
            AccountType::InsuranceCashValue,
            AccountType::RothIra,
            AccountType::TraditionalIra,
            AccountType::Plan457b,
        ] {
            let (mut state, mut book, source, _) = fixture();
            sell(&mut state, &mut book, source, 3, 1.);
            let id = AccountId::new();
            let mut account = state.accounts[&source].clone();
            account.account_type = account_type;
            account.purchase_policy = None;
            let before = account.balance();
            state.accounts.insert(id, account);
            let journal_before = state.replacement_journal.clone();
            let book_before = book.clone();
            let mut flow = FlowAccounting {
                at: date(3),
                valuation: valuation(),
                journal: &mut state.replacement_journal,
                book: Some(&mut book),
                cash_book: None,
                cad_cash_book: None,
                properties: &BTreeMap::new(),
            };
            flow.credit(id, &mut state.accounts, 25., "test-credit")
                .unwrap();
            flow.distribution(id, &mut state.accounts, 5., AssetClass::Bond)
                .unwrap();
            assert!((state.accounts[&id].balance() - before - 30.).abs() < 1e-9);
            assert_eq!(state.replacement_journal, journal_before);
            assert_eq!(book, book_before);
        }
    }

    #[test]
    fn opening_seed_binds_recorded_marriage_before_any_path_transaction() {
        let (mut state, book, source, other) = fixture_with_owners(true);
        let seller = book.tax_owner(source).unwrap();
        let buyer = book.tax_owner(other).unwrap();
        // Re-enter the actual opening initializer with pristine custody and no
        // preselected matching/finalization mode. Scope comes only from its log.
        state.replacement_journal = Default::default();
        state.pooled_book = Some(book);
        let household = domain::id::HouseholdId::new();
        let mut log = events::EventLog::in_memory();
        for event in [
            plan::HouseholdEvent::Founded {
                id: household,
                founding_member: seller,
            },
            plan::HouseholdEvent::MemberAdded {
                household,
                member: buyer,
                role: domain::household::HouseholdRole::Partner,
            },
            plan::HouseholdEvent::MarriageRecorded {
                household,
                members: (seller, buyer),
            },
        ] {
            log.append(plan::build_event(
                &event,
                domain::id::EventId::new(),
                domain::time::Timestamp::from_date(date(1)),
                events::Actor::System(events::SystemActor::InitialPlanIngest),
            ))
            .unwrap();
        }
        crate::opening_sales::seed(&mut state, &log, &BTreeMap::new(), Some(date(3))).unwrap();
        assert_eq!(state.us_replacement_status().spousal_relationships, 1);
        assert_eq!(
            state.us_replacement_status().mode,
            spousal::MATCHING_CONTRACT
        );
        let mut book = state.pooled_book.take().unwrap();
        sell(&mut state, &mut book, source, 3, 1.);
        buy(&mut state, &mut book, other, 4, 1.);
        assert_eq!(state.take_acquisition_reversals()[0].amount, 100.);
    }

    #[test]
    fn spouse_taxable_replacement_uses_original_seller_and_same_exact_allocator() {
        for prior in [false, true] {
            let (mut state, mut book, source, other) = fixture_with_owners(true);
            let seller = book.tax_owner(source).unwrap();
            let buyer = book.tax_owner(other).unwrap();
            let household = spousal::test_household(seller, buyer, date(1), None);
            state.bind_us_replacement_household(&household).unwrap();
            let mut purchase = None;
            if prior {
                purchase = Some(buy(&mut state, &mut book, other, 3, 1.));
            }
            sell(&mut state, &mut book, source, 4, 2.);
            if !prior {
                purchase = Some(buy(&mut state, &mut book, other, 5, 1.));
            }
            let posted = state.take_acquisition_reversals();
            assert_eq!(posted.len(), 1);
            assert_eq!(posted[0].member, seller);
            assert_eq!(posted[0].source_at, Some(date(4)));
            assert_eq!(posted[0].amount, 100.);
            let bought = purchase.unwrap();
            assert_eq!(matched(&state, other, bought), 1.);
            let lot = state.accounts[&other]
                .lots_iter()
                .find(|l| l.id == bought)
                .unwrap();
            assert_eq!(lot.basis.us_per_unit, 198.);
            let status = state.us_replacement_status();
            assert_eq!(status.mode, spousal::MATCHING_CONTRACT);
            assert_eq!(status.spousal_relationships, 1);
            assert!(status.assumptions_used.is_empty());
            state.pooled_book = Some(book);
            state = state.archive().unwrap().restore(None).unwrap();
            let mut book = state.pooled_book.take().unwrap();
            // A second purchase consumes the remaining share, then nothing.
            buy(&mut state, &mut book, other, 6, 2.);
            assert_eq!(state.take_acquisition_reversals()[0].amount, 100.);
            buy(&mut state, &mut book, other, 7, 1.);
            assert!(state.take_acquisition_reversals().is_empty());
        }
    }

    #[test]
    fn spousal_matching_requires_marriage_at_both_transactions_and_never_guesses_other_owners() {
        for (start, end, bind) in [
            (date(5), None, true),
            (date(1), Some(date(4)), true),
            (date(1), None, false),
        ] {
            let (mut state, mut book, source, other) = fixture_with_owners(true);
            if bind {
                state
                    .bind_us_replacement_household(&spousal::test_household(
                        book.tax_owner(source).unwrap(),
                        book.tax_owner(other).unwrap(),
                        start,
                        end,
                    ))
                    .unwrap();
            }
            sell(&mut state, &mut book, source, 3, 2.);
            buy(&mut state, &mut book, other, 5, 1.);
            assert!(state.take_acquisition_reversals().is_empty());
        }
    }

    #[test]
    fn spousal_scope_rebinding_and_ambiguous_marriages_reject_without_mutating_state() {
        let (mut state, book, source, other) = fixture_with_owners(true);
        let household = spousal::test_household(
            book.tax_owner(source).unwrap(),
            book.tax_owner(other).unwrap(),
            date(1),
            None,
        );
        let before = state.clone();
        let mut duplicate = household.clone();
        duplicate
            .relationships
            .push(duplicate.relationships[0].clone());
        assert!(state.bind_us_replacement_household(&duplicate).is_err());
        assert_eq!(state, before);
        state.bind_us_replacement_household(&household).unwrap();
        state.bind_us_replacement_household(&household).unwrap();
        let before = state.clone();
        let mut changed = household.clone();
        changed.relationships.clear();
        assert!(state.bind_us_replacement_household(&changed).is_err());
        assert_eq!(state, before);
        state
            .replacement_journal
            .close_spousal_scope(book.tax_owner(source).unwrap(), date(4));
        assert!(!spousal::spouses(
            state.replacement_journal.spousal_scope.as_deref(),
            book.tax_owner(source).unwrap(),
            book.tax_owner(other).unwrap(),
            date(3),
            date(4)
        ));
        state.pooled_book = Some(book);
        assert_eq!(state.archive().unwrap().restore(None).unwrap(), state);
    }

    #[test]
    fn january_replacement_reverses_december_loss_at_match_valuation() {
        use tax::numeraire::NominalReturnProjection;
        let (mut state, mut book, source, other) = fixture();
        let sold_at = Date::from_ymd(2026, 12, 15).unwrap();
        let matched_at = Date::from_ymd(2027, 1, 4).unwrap();
        book.begin_accounting_date(sold_at).unwrap();
        let sale = state
            .withdraw_pooled_for_tax(
                source,
                Currency::from_f64(196.),
                sold_at,
                valuation(),
                &mut book,
            )
            .unwrap();
        assert_eq!(sale.equity.sells[0].tax.us_gain, -200.);
        assert!(state.take_acquisition_reversals().is_empty());
        // Change reporting units between loss and replacement. The $100
        // nominal partial denial is now $50 real; neither the sale price nor
        // the January tax year may be substituted for its retained receipt.
        state.reexpress_basis(1.);
        let purchase = buy_on(
            &mut state,
            &mut book,
            other,
            matched_at,
            1.,
            ("A", "A-property"),
        );
        state.pooled_book = Some(book);
        let archived = serde_json::to_value(state.archive().unwrap()).unwrap();
        let mut restored = state.archive().unwrap().restore(None).unwrap();
        assert_eq!(restored, state);
        let reversals = restored.take_acquisition_reversals();
        assert_eq!(reversals.len(), 1);
        let reversal = &reversals[0];
        assert_eq!(reversal.source_at, Some(sold_at));
        assert_eq!(reversal.at, matched_at);
        assert_eq!(reversal.amount, 50.);
        assert_eq!(reversal.valuation.usd_price_level(), Decimal::from(2));
        let lot = restored.accounts[&other]
            .lots_iter()
            .find(|l| l.id == purchase)
            .unwrap();
        assert_eq!(lot.basis.us_per_unit, 148.);
        let event = reversal.income_event();
        let mut projection = NominalReturnProjection::<domain::currency::USD>::new(
            tax::TaxReturnProjection::new(tax::Jurisdiction::Us),
        );
        projection.observe_accounted(&event, reversal.valuation);
        assert_eq!(
            projection
                .return_for_year(tax::TaxYear(2026))
                .as_nominal()
                .line(tax::lines::US_1040_SCH_D_SHORT_TERM)
                .amount(),
            Decimal::from(100)
        );
        assert_eq!(
            projection
                .return_for_year(tax::TaxYear(2027))
                .as_nominal()
                .line(tax::lines::US_1040_SCH_D_SHORT_TERM)
                .amount(),
            Decimal::ZERO
        );
        assert!(restored.take_acquisition_reversals().is_empty());
        // Losing the source date in a native checkpoint must fail admission,
        // including old archives whose pending reversals were ambiguous.
        for wrong in [serde_json::Value::Null, serde_json::json!("2027-01-05")] {
            let mut invalid = archived.clone();
            invalid["replacement_journal"]["pending_reversals"][0]["source_at"] = wrong;
            let archive: crate::portfolio_state::archive::Archive =
                serde_json::from_value(invalid).unwrap();
            assert!(archive.restore(None).is_err());
        }
    }

    #[test]
    fn household_match_preserves_established_mixed_sale_character() {
        let (mut state, mut book, source, other) = fixture();
        let receipt = sell(&mut state, &mut book, source, 3, 2.);
        assert_eq!(receipt.equity.sells[0].tax.us_gain, -200.);
        // Supply the established split at the immutable-receipt boundary.
        // Generation from fund payout history is a separate upstream concern.
        let pending = &mut state.replacement_journal.sales.get_mut(&source).unwrap()[0];
        pending.source.tax.us_facet = TaxFacet::RealizedSTCGUS;
        pending.source.tax.us_short_term_loss_as_long_term = 150.;
        let purchased = buy(&mut state, &mut book, other, 4, 1.);
        let posted = state.take_acquisition_reversals();
        let sum = |facet| {
            posted
                .iter()
                .filter(|r| r.facet == facet)
                .map(|r| r.amount)
                .sum::<f64>()
        };
        assert_eq!(sum(TaxFacet::RealizedLTCGUS), 75.);
        assert_eq!(sum(TaxFacet::RealizedSTCGUS), 25.);
        assert_eq!(matched(&state, other, purchased), 1.);
        let lot = state.accounts[&other]
            .lots_iter()
            .find(|l| l.id == purchased)
            .unwrap();
        assert_eq!(lot.basis.us_per_unit, 198.);
        state.pooled_book = Some(book);
        assert_eq!(state.archive().unwrap().restore(None).unwrap(), state);
    }

    #[test]
    fn household_us_earlier_other_account_purchase_precedes_later_local_purchase() {
        let (mut state, mut book, source, other) = fixture();
        let first = buy(&mut state, &mut book, other, 3, 2.);
        let later = buy(&mut state, &mut book, source, 4, 2.);
        let sale = sell(&mut state, &mut book, source, 5, 2.);
        assert_eq!(sale.equity.sells.len(), 1);
        assert!((sale.equity.sells[0].tax.us_gain + 200.).abs() < 1e-9);
        assert!((matched(&state, other, first) - 2.).abs() < 1e-9);
        assert_eq!(matched(&state, source, later), 0.);
        let adjusted = state.accounts[&other]
            .lots_iter()
            .find(|l| l.id == first)
            .unwrap();
        assert!((adjusted.basis.us_per_unit - 198.).abs() < 1e-9);
        // A following account's sale must see the adjusted basis immediately.
        let second = sell(&mut state, &mut book, other, 5, 2.);
        assert!((second.equity.sells[0].tax.us_gain + 200.).abs() < 1e-9);
        assert!((matched(&state, source, later) - 2.).abs() < 1e-9);
    }

    #[test]
    fn household_us_pending_sales_follow_execution_order_and_never_reuse_capacity() {
        let (mut state, mut book, source, other) = fixture();
        state.accounts.get_mut(&other).unwrap().equity.lots[0]
            .basis
            .us_per_unit = 298.;
        sell(&mut state, &mut book, source, 3, 1.);
        sell(&mut state, &mut book, other, 3, 1.);
        let purchase = buy(&mut state, &mut book, other, 4, 1.);
        let reversals = state.take_acquisition_reversals();
        assert_eq!(reversals.len(), 1);
        assert!((reversals[0].amount - 100.).abs() < 1e-9);
        assert!((matched(&state, other, purchase) - 1.).abs() < 1e-9);
        buy(&mut state, &mut book, source, 5, 1.);
        let reversals = state.take_acquisition_reversals();
        assert_eq!(reversals.len(), 1);
        assert!((reversals[0].amount - 200.).abs() < 1e-9);
        assert!(state.replacement_journal.sales.is_empty());
    }

    #[test]
    fn household_us_matches_declared_property_not_ticker_spelling() {
        for (symbol, property, expected) in [
            ("A_PROXY", "A-property", 2.),
            ("A", "different-property", 0.),
        ] {
            let (mut state, mut book, source, other) = fixture();
            let bought = buy_declared(&mut state, &mut book, other, 3, 2., (symbol, property));
            sell(&mut state, &mut book, source, 4, 2.);
            assert!((matched(&state, other, bought) - expected).abs() < 1e-9);
        }
    }

    fn converted_fixture(
        source_units: Decimal,
        scale: Decimal,
    ) -> (PortfolioState, Book, AccountId, AccountId) {
        use domain::{AccountType, quantity::Quantity, tax_attribution::TaxAttribution};
        let (old, old_book, source, owner, mut holdings) =
            super::super::tests::pooled_replacement_book();
        let other = *old.accounts.keys().find(|id| **id != source).unwrap();
        let accounts: BTreeMap<_, _> = old
            .accounts
            .iter()
            .map(|(id, a)| {
                (
                    *id,
                    portfolio::Account {
                        id: *id,
                        legal_owners: [owner].into(),
                        tax_attribution: TaxAttribution::SoleOwner(owner),
                        account_type: AccountType::Taxable,
                        brokerage: None,
                        opened_at: date(1),
                        closed_at: None,
                        currency: a.currency,
                    },
                )
            })
            .collect();
        assert_eq!(old_book.tax_owner(other).unwrap(), owner);
        let lot = &mut holdings.per_account.get_mut(&source).unwrap().lots[0];
        lot.quantity = Quantity::new(source_units);
        lot.market_unit_price = Currency::new(Decimal::from(98) * scale);
        lot.basis.us_per_unit = Currency::new(Decimal::from(198) * scale);
        lot.basis.ca_per_unit = Currency::new(Decimal::from(98) * scale);
        holdings.per_account.get_mut(&source).unwrap().balance =
            Currency::new(source_units * Decimal::from(98) * scale);
        let bindings: Vec<_> = holdings
            .per_account
            .iter()
            .flat_map(|(account, held)| {
                held.lots
                    .iter()
                    .map(move |l| tax::ca::acb_book::PropertyBinding {
                        account: *account,
                        lot: l.id,
                        property: "A-property".into(),
                        shares_per_native_unit: if *account == source {
                            scale
                        } else {
                            Decimal::ONE
                        },
                    })
            })
            .collect();
        let book = Book::from_holdings(&accounts, &holdings, &bindings).unwrap();
        let mut state = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
        state.install_pooled_book(book).unwrap();
        state.begin_canadian_window_finalization().unwrap();
        state.begin_household_us_matching().unwrap();
        let mut book = state.pooled_book.take().unwrap();
        book.begin_accounting_date(date(3)).unwrap();
        (state, book, source, other)
    }

    #[test]
    fn household_us_synthetic_source_units_survive_partial_matching_and_restore() {
        let (mut state, mut book, source, other) =
            converted_fixture(Decimal::from(1000), Decimal::new(1, 2));
        let receipt = sell(&mut state, &mut book, source, 3, 2.);
        assert!((receipt.equity.sells[0].quantity - 200.).abs() < 1e-9);
        buy(&mut state, &mut book, other, 4, 1.);
        assert!((state.take_acquisition_reversals()[0].amount - 100.).abs() < 1e-8);
        let remaining = &state.replacement_journal.sales[&source][0];
        assert_eq!(remaining.us_property_scale, Some(Decimal::new(1, 2)));
        assert_eq!(
            remaining.us.exact_shares,
            Some(ExactUnits::from_decimal(Decimal::ONE))
        );
        state.pooled_book = Some(book);
        let restored = state.archive().unwrap().restore(None).unwrap();
        assert_eq!(restored, state);
        state = restored;
        let mut book = state.pooled_book.take().unwrap();
        buy(&mut state, &mut book, other, 5, 1.);
        assert!((state.take_acquisition_reversals()[0].amount - 100.).abs() < 1e-8);
        assert!(state.replacement_journal.sales.is_empty());
    }

    #[test]
    fn household_us_only_matches_live_unused_parts_inside_the_calendar_window() {
        for (disposed, july_day, expected) in [(false, 3, 2.), (false, 4, 0.), (true, 3, 0.)] {
            let (mut state, mut book, source, other) = fixture();
            let bought = buy(&mut state, &mut book, other, 3, 2.);
            if disposed {
                sell(&mut state, &mut book, other, 4, 2.);
            }
            let at = Date::from_ymd(2026, 7, july_day).unwrap();
            book.begin_accounting_date(at).unwrap();
            state
                .withdraw_pooled_for_tax(
                    source,
                    Currency::from_f64(196.),
                    at,
                    valuation(),
                    &mut book,
                )
                .unwrap();
            assert!((matched(&state, other, bought) - expected).abs() < 1e-9);
            if expected == 0. {
                assert!(state.take_acquisition_reversals().is_empty());
            }
        }
    }
}
