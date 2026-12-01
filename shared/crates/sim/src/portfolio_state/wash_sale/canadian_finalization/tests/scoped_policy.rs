use super::*;
use crate::opening_sales::history::{
    AcquisitionHistory, canadian_evidence::DeclaredScope, canadian_policy::Policy,
};

fn policy(p: &PortfolioState, owner: MemberId) -> Policy {
    Policy::new(
        "c".repeat(64),
        AcquisitionHistory::default(),
        vec![DeclaredScope {
            source_member: owner,
            property: "A-property".into(),
            accounts: p
                .pooled_book()
                .unwrap()
                .tax_accounts()
                .map(|(id, _)| id)
                .collect(),
            from: at(2026, 11, 1),
            through: at(2027, 12, 31),
            source_sha256: "d".repeat(64),
        }],
    )
    .unwrap()
}

fn bound() -> (PortfolioState, AccountId, MemberId, LotId) {
    let (mut p, account, owner, bought) = initial();
    p.begin_canadian_finalization_from_opening(Some(&"c".repeat(64)), at(2026, 11, 1), &[], &[])
        .unwrap();
    (p, account, owner, bought)
}

fn sell_one(p: &mut PortfolioState, account: AccountId, day: Date, value: f64) -> u64 {
    p.accounts
        .get_mut(&account)
        .unwrap()
        .equity
        .set_value(value);
    p.recompute_aggregate_cache();
    p.close_canadian_windows_before_turn(day).unwrap();
    let valuation = p.accounting_valuation();
    p.with_pooled_book(|p, book| {
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: value / 10.,
                priority: SleevePriority::EquityFirst,
                at: day,
                valuation,
                charitable_inkind: 0.,
            },
            book,
        )
    })
    .unwrap()
    .equity
    .sells[0]
        .acb_transaction
        .unwrap()
}

#[test]
fn older_affiliate_holdings_do_not_receive_the_sellers_deferred_cost() {
    for reduce_seller_below_affected_units in [false, true] {
        let (mut p, account, owner, bought) = initial_with_owners(true);
        let (other, other_lot) = p
            .pooled_book()
            .unwrap()
            .tax_accounts()
            .find_map(|(a, member)| {
                (member != owner).then(|| {
                    let lot = p
                        .pooled_book()
                        .unwrap()
                        .account_positions(a)
                        .unwrap()
                        .next()
                        .unwrap()
                        .0;
                    (a, lot)
                })
            })
            .unwrap();
        let other_basis = p
            .pooled_book()
            .unwrap()
            .basis_for_lot(other, other_lot)
            .unwrap();
        p.begin_canadian_finalization_from_opening(
            Some(&"c".repeat(64)),
            at(2026, 11, 1),
            &[],
            &[],
        )
        .unwrap();
        p.close_canadian_windows_before_turn(at(2026, 11, 1))
            .unwrap();
        let source = sell_one(&mut p, account, at(2026, 12, 15), 490.);
        assert_eq!(
            p.pooled_book().unwrap().recorded_sale(source).unwrap().gain,
            Currency::from_f64(-49.)
        );
        p.close_canadian_windows_before_turn(at(2026, 12, 16))
            .unwrap();
        let valuation = p.accounting_valuation();
        p.with_pooled_book(|p, book| {
            p.credit_pooled_purchase(
                account,
                Purchase {
                    asset: AssetClass::Equity,
                    amount: 49.,
                    at: at(2026, 12, 16),
                    valuation,
                    bindings: [(
                        Symbol::new("A"),
                        PropertyBinding {
                            account,
                            lot: bought,
                            property: "A-property".into(),
                            shares_per_native_unit: Decimal::ONE,
                        },
                    )]
                    .into(),
                },
                book,
            )
        })
        .unwrap();
        if reduce_seller_below_affected_units {
            p.close_canadian_windows_before_turn(at(2026, 12, 17))
                .unwrap();
            p.with_pooled_book(|p, book| {
                p.withdraw_pooled_for_consumption(
                    account,
                    Withdrawal {
                        amount: 465.5,
                        priority: SleevePriority::EquityFirst,
                        at: at(2026, 12, 17),
                        valuation,
                        charitable_inkind: 0.,
                    },
                    book,
                )
            })
            .unwrap();
        }
        p.close_canadian_windows_before_turn(at(2027, 1, 18))
            .unwrap();
        let authority = if reduce_seller_below_affected_units {
            policy(&p, owner).assuming_window_close()
        } else {
            policy(&p, owner)
        };
        let cash = p.usd_cash_book().cloned();
        let balance = p.total_balance();
        let corrections = p
            .finalize_closed_canadian_losses(at(2027, 1, 18), Some(&authority))
            .unwrap();
        assert_eq!(
            p.pooled_book()
                .unwrap()
                .basis_for_lot(other, other_lot)
                .unwrap(),
            other_basis
        );
        assert_eq!(p.usd_cash_book(), cash.as_ref());
        assert_eq!(p.total_balance(), balance);
        assert_eq!(p.canadian_tax_assumptions().count(), 0);
        if reduce_seller_below_affected_units {
            assert!(corrections.is_empty());
            assert_eq!(p.canadian_finalization_records().count(), 0);
            let unchanged = p.clone();
            let blocker = p
                .canadian_finalization_blocker(Some(&authority))
                .unwrap()
                .unwrap();
            assert_eq!(blocker.transaction, Some(source));
            assert_eq!(
                blocker.reason,
                "unsupported_basis_recipient_or_ownership_change"
            );
            let window = blocker.basis_window.as_ref().unwrap();
            assert_eq!(window.modeled.source_transaction, source);
            assert_eq!(window.modeled.property, "A-property");
            assert!(!window.modeled.pool_reductions_after_sale.is_empty());
            assert!(window.modeled.ownership_changes.is_empty());
            assert!(
                window
                    .modeled
                    .acquisitions
                    .iter()
                    .all(|a| a.member == owner)
            );
            assert!(
                window
                    .modeled
                    .closing_positions
                    .iter()
                    .any(|p| p.account == other)
            );
            assert!(window.reported.is_empty());
            assert_eq!(
                serde_json::to_value(&blocker).unwrap()["basis_window"],
                serde_json::to_value(window).unwrap()
            );
            assert_eq!(
                p.canadian_finalization_blocker(Some(&authority)).unwrap(),
                Some(blocker)
            );
            assert_eq!(
                p, unchanged,
                "diagnostic must not finalize or alter custody"
            );
        } else {
            assert_eq!(corrections.len(), 1);
            let records = p.canadian_finalization_records().collect::<Vec<_>>();
            assert_eq!(records.len(), 1);
            let record = &records[0];
            assert_eq!(record.source.transaction, source);
            assert_eq!(
                record.assessment.unwrap().denied_nominal_cad,
                Currency::from_f64(49.)
            );
            assert_eq!(record.treatment.destinations.len(), 1);
            assert_eq!(record.treatment.destinations[0].account, account);
            assert_eq!(
                record.treatment.destinations[0].amount,
                Currency::from_f64(49.)
            );
            // Nine old shares at98 plus one at49, with the49 deferred loss,
            // restore98 per share ONLY in the seller's taxpayer pool.
            assert_eq!(
                p.pooled_book()
                    .unwrap()
                    .basis_for_lot(account, bought)
                    .unwrap(),
                Currency::from_f64(98.)
            );
            assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 0);
            assert_eq!(
                p.archive()
                    .unwrap()
                    .restore(p.original_acquisition_history())
                    .unwrap(),
                p
            );
        }
    }
}

#[test]
fn verified_zero_closing_ownership_can_resolve_missing_acquisition_prefix() {
    for (liquidate_all, declare_scope) in [(false, true), (true, false), (true, true)] {
        let (mut p, account, owner, _) = bound();
        let authority = if declare_scope {
            policy(&p, owner)
        } else {
            Policy::new(
                "c".repeat(64),
                AcquisitionHistory::default(),
                vec![DeclaredScope {
                    source_member: owner,
                    property: "undeclared-property".into(),
                    accounts: p.accounts.keys().copied().collect(),
                    from: at(2026, 11, 1),
                    through: at(2027, 12, 31),
                    source_sha256: "d".repeat(64),
                }],
            )
            .unwrap()
        };
        let accounts: Vec<_> = if liquidate_all {
            p.accounts.keys().copied().collect()
        } else {
            vec![account]
        };
        // The first observed day is the sale date. Acquisition history before
        // that checkpoint is genuinely absent, even though closing custody is
        // fully observable for the independently declared affiliated scope.
        p.close_canadian_windows_before_turn(at(2026, 12, 15))
            .unwrap();
        let valuation = p.accounting_valuation();
        for account in &accounts {
            p.accounts.get_mut(account).unwrap().equity.set_value(490.);
            p.recompute_aggregate_cache();
            p.with_pooled_book(|p, book| {
                p.withdraw_pooled_for_consumption(
                    *account,
                    Withdrawal {
                        amount: 490.,
                        priority: SleevePriority::EquityFirst,
                        at: at(2026, 12, 15),
                        valuation,
                        charitable_inkind: 0.,
                    },
                    book,
                )
            })
            .unwrap();
        }
        p.close_canadian_windows_before_turn(at(2027, 1, 14))
            .unwrap();
        assert!(
            p.finalize_closed_canadian_losses(at(2027, 1, 14), Some(&authority))
                .unwrap()
                .is_empty()
        );
        assert_eq!(p.canadian_finalization_records().count(), 0);
        p.close_canadian_windows_before_turn(at(2027, 1, 15))
            .unwrap();
        let before = p.clone();
        assert!(
            p.finalize_closed_canadian_losses(at(2027, 1, 15), Some(&authority))
                .unwrap()
                .is_empty()
        );
        let records = p.canadian_finalization_records().collect::<Vec<_>>();
        if liquidate_all && declare_scope {
            assert_eq!(records.len(), accounts.len());
            assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 0);
            assert_eq!(
                p.canadian_finalization_blocker(Some(&authority)).unwrap(),
                None
            );
            for record in records {
                assert!(record.source.gain.amount() < Decimal::ZERO);
                assert!(record.evidence.purchases.is_none());
                assert_eq!(
                    record
                        .evidence
                        .closing_ownership
                        .as_ref()
                        .unwrap()
                        .units
                        .amount(),
                    Decimal::ZERO
                );
                let assessment = record.assessment.unwrap();
                assert_eq!(
                    assessment.basis,
                    tax::ca::superficial_loss::AssessmentBasis::NoClosingOwnership
                );
                assert_eq!(assessment.denied_nominal_cad.amount(), Decimal::ZERO);
                assert_eq!(record.treatment, &BasisTreatment::none());
            }
        } else {
            // Other-account holdings or absent household scope leave this
            // unresolved; an account-local zero is never enough.
            assert!(records.is_empty());
            assert_eq!(
                p.canadian_finalization_status().closed_unresolved_sales,
                accounts.len()
            );
            assert_eq!(
                p.canadian_finalization_blocker(Some(&authority))
                    .unwrap()
                    .unwrap()
                    .reason,
                if declare_scope {
                    "incomplete_replacement_evidence"
                } else {
                    "missing_declared_property_scope"
                }
            );
        }
        assert_eq!(p.pooled_book(), before.pooled_book());
        assert_eq!(p.accounts, before.accounts);
        assert_eq!(p.usd_cash_book(), before.usd_cash_book());
        let bytes = serde_json::to_vec(&p.archive().unwrap()).unwrap();
        let saved: crate::portfolio_state::archive::Archive =
            serde_json::from_slice(&bytes).unwrap();
        let restored = saved.restore(p.original_acquisition_history()).unwrap();
        assert_eq!(restored, p);
        p = restored;
        let done = p.clone();
        assert!(
            p.finalize_closed_canadian_losses(at(2027, 1, 15), Some(&authority))
                .unwrap()
                .is_empty()
        );
        assert_eq!(p, done);
    }
}

#[test]
fn nonloss_finalizes_without_inventing_missing_scope_or_purchase_history() {
    for value in [740., 980.] {
        let (mut p, account, _, _) = bound();
        // Model observations start on the sale date. The earlier acquisition
        // prefix is missing, and this authority declares no property scopes.
        let id = sell_one(&mut p, account, at(2026, 12, 15), value);
        let source = p.pooled_book().unwrap().recorded_sale(id).unwrap();
        assert_eq!(
            source.gain.amount(),
            Decimal::from_f64_retain(value / 10. - 74.).unwrap()
        );
        let authority = Policy::new("c".repeat(64), AcquisitionHistory::default(), vec![]).unwrap();
        p.close_canadian_windows_before_turn(at(2027, 1, 14))
            .unwrap();
        assert_eq!(p.canadian_finalization_status().open_sale_windows, 1);
        assert!(
            p.finalize_closed_canadian_losses(at(2027, 1, 14), Some(&authority))
                .unwrap()
                .is_empty()
        );
        assert_eq!(p.canadian_finalization_records().count(), 0);
        p.close_canadian_windows_before_turn(at(2027, 1, 15))
            .unwrap();
        let before = p.clone();
        assert!(
            p.finalize_closed_canadian_losses(at(2027, 1, 15), Some(&authority))
                .unwrap()
                .is_empty()
        );
        assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 0);
        let records = p.canadian_finalization_records().collect::<Vec<_>>();
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].source, &source);
        assert!(records[0].assessment.is_none());
        assert!(records[0].evidence.purchases.is_none());
        assert!(records[0].evidence.closing_ownership.is_none());
        assert_eq!(records[0].treatment, &BasisTreatment::none());
        assert_eq!(p.pooled_book(), before.pooled_book());
        assert_eq!(p.accounts, before.accounts);
        assert_eq!(p.usd_cash_book(), before.usd_cash_book());
        let done = p.clone();
        assert!(
            p.finalize_closed_canadian_losses(at(2027, 1, 15), Some(&authority))
                .unwrap()
                .is_empty()
        );
        assert_eq!(p, done);
    }
}

#[test]
fn empty_scope_policy_stops_at_loss_without_skipping_to_a_later_gain() {
    let (mut p, account, _, _) = bound();
    let first = sell_one(&mut p, account, at(2026, 12, 14), 980.);
    let loss = sell_one(&mut p, account, at(2026, 12, 15), 490.);
    let later = sell_one(&mut p, account, at(2026, 12, 16), 980.);
    let authority = Policy::new("c".repeat(64), AcquisitionHistory::default(), vec![]).unwrap();
    p.close_canadian_windows_before_turn(at(2027, 1, 16))
        .unwrap();
    let before = p.clone();
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 16), Some(&authority))
            .unwrap()
            .is_empty()
    );
    let records = p.canadian_finalization_records().collect::<Vec<_>>();
    assert_eq!(records.len(), 1);
    assert_eq!(records[0].source.transaction, first);
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 2);
    let blocker = p
        .canadian_finalization_blocker(Some(&authority))
        .unwrap()
        .unwrap();
    assert_eq!(blocker.transaction, Some(loss));
    assert_eq!(blocker.reason, "missing_declared_property_scope");
    assert_eq!(
        blocker.source.as_ref().unwrap(),
        &p.pooled_book().unwrap().recorded_sale(loss).unwrap()
    );
    assert_eq!(blocker.property.as_deref(), Some("A-property"));
    assert!(blocker.source.as_ref().unwrap().gain.amount() < Decimal::ZERO);
    assert!(
        p.pooled_book()
            .unwrap()
            .recorded_sale(later)
            .unwrap()
            .gain
            .amount()
            > Decimal::ZERO
    );
    assert_eq!(p.pooled_book(), before.pooled_book());
    assert_eq!(p.accounts, before.accounts);
    assert_eq!(p.usd_cash_book(), before.usd_cash_book());
    let done = p.clone();
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 16), Some(&authority))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p, done);
}

#[test]
fn missing_property_history_does_not_hold_up_an_independent_property() {
    let (mut p, account, owner, _) = bound();
    let loss = sell_one(&mut p, account, at(2026, 12, 15), 490.);
    let valuation = p.accounting_valuation();
    p.with_pooled_book(|p, book| {
        p.credit_pooled_purchase(
            account,
            Purchase {
                asset: AssetClass::Bond,
                amount: 100.,
                at: at(2026, 12, 15),
                valuation,
                bindings: [(
                    Symbol::new("BND"),
                    PropertyBinding {
                        account,
                        lot: LotId::new(),
                        property: "B-property".into(),
                        shares_per_native_unit: Decimal::ONE,
                    },
                )]
                .into(),
            },
            book,
        )
    })
    .unwrap();
    let same_property_gain = sell_one(&mut p, account, at(2026, 12, 16), 980.);
    p.close_canadian_windows_before_turn(at(2026, 12, 17))
        .unwrap();
    p.accounts.get_mut(&account).unwrap().bond.set_value(200.);
    p.recompute_aggregate_cache();
    let valuation = p.accounting_valuation();
    let independent = p
        .with_pooled_book(|p, book| {
            p.withdraw_pooled_for_consumption(
                account,
                Withdrawal {
                    amount: 20.,
                    priority: SleevePriority::BondFirst,
                    at: at(2026, 12, 17),
                    valuation,
                    charitable_inkind: 0.,
                },
                book,
            )
        })
        .unwrap()
        .bond
        .sells[0]
        .acb_transaction
        .unwrap();
    assert!(
        p.pooled_book()
            .unwrap()
            .recorded_sale(independent)
            .unwrap()
            .gain
            .amount()
            > Decimal::ZERO
    );
    p.close_canadian_windows_before_turn(at(2027, 1, 17))
        .unwrap();
    let authority = policy(&p, owner);
    let before_diagnostic = p.clone();
    let groups = p.canadian_property_blockers(Some(&authority)).unwrap();
    assert_eq!(groups.len(), 2);
    let a = groups
        .iter()
        .find(|g| g.first.property.as_deref() == Some("A-property"))
        .unwrap();
    assert_eq!(a.pending_sales, 2);
    assert_eq!(a.first.transaction, Some(loss));
    assert_eq!(a.first.reason, "incomplete_replacement_evidence");
    let b = groups
        .iter()
        .find(|g| g.first.property.as_deref() == Some("B-property"))
        .unwrap();
    assert_eq!(b.pending_sales, 1);
    assert_eq!(b.first.transaction, Some(independent));
    assert_eq!(b.first.reason, "ready_pending_finalization");
    assert_eq!(p, before_diagnostic);
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 17), Some(&authority))
            .unwrap()
            .is_empty()
    );
    let records: Vec<_> = p
        .canadian_finalization_records()
        .map(|r| r.source.transaction)
        .collect();
    assert_eq!(records, [independent]);
    let pending: Vec<_> = p
        .pending_canadian_finalizations()
        .map(|o| o.source_sale.acb_transaction.unwrap())
        .collect();
    assert_eq!(pending, [loss, same_property_gain]);
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 2);
    let remaining = p.canadian_property_blockers(Some(&authority)).unwrap();
    assert_eq!(remaining, vec![a.clone()]);
    let blocker = p
        .canadian_finalization_blocker(Some(&authority))
        .unwrap()
        .unwrap();
    assert_eq!(blocker.transaction, Some(loss));
    assert_eq!(blocker.reason, "incomplete_replacement_evidence");
    let before = p.clone();
    let saved = p.archive().unwrap();
    let mut restored = saved.restore(p.original_acquisition_history()).unwrap();
    assert_eq!(restored, before);
    assert_eq!(
        restored
            .canadian_property_blockers(Some(&authority))
            .unwrap(),
        remaining
    );
    assert!(
        restored
            .finalize_closed_canadian_losses(at(2027, 1, 17), Some(&authority))
            .unwrap()
            .is_empty()
    );
    assert_eq!(restored, before);
}

#[test]
fn missing_loss_history_still_blocks_a_later_gain_in_the_same_queue() {
    let (mut p, account, owner, _) = bound();
    let loss = sell_one(&mut p, account, at(2026, 12, 15), 490.);
    let gain = sell_one(&mut p, account, at(2026, 12, 16), 980.);
    assert!(
        p.pooled_book()
            .unwrap()
            .recorded_sale(loss)
            .unwrap()
            .gain
            .amount()
            < Decimal::ZERO
    );
    assert!(
        p.pooled_book()
            .unwrap()
            .recorded_sale(gain)
            .unwrap()
            .gain
            .amount()
            > Decimal::ZERO
    );
    p.close_canadian_windows_before_turn(at(2027, 1, 16))
        .unwrap();
    let authority = policy(&p, owner);
    let before = p.clone();
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 16), Some(&authority))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p.canadian_finalization_records().count(), 0);
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 2);
    let blocker = p
        .canadian_finalization_blocker(Some(&authority))
        .unwrap()
        .unwrap();
    assert_eq!(blocker.transaction, Some(loss));
    assert_eq!(blocker.at, at(2026, 12, 15));
    assert_eq!(blocker.reason, "incomplete_replacement_evidence");
    let gaps = blocker.missing_history.as_ref().unwrap();
    assert_eq!(gaps.requested_from, at(2026, 11, 15));
    assert_eq!(gaps.through, at(2027, 1, 14));
    assert_eq!(gaps.checkpoint, at(2026, 12, 15));
    let bounds = blocker.missing_purchase_bounds.as_ref().unwrap();
    assert_eq!(
        bounds.scope,
        "current_recorded_loss_and_closing_ownership_only"
    );
    assert_eq!(bounds.minimum_denied_nominal_cad.amount(), Decimal::ZERO);
    assert!(bounds.observed_acquisitions.amount().is_zero());
    assert_eq!(
        bounds.maximum_denied_nominal_cad.amount(),
        -p.pooled_book()
            .unwrap()
            .recorded_sale(loss)
            .unwrap()
            .gain
            .amount()
    );
    let serialized = serde_json::to_value(&blocker).unwrap();
    assert_eq!(serialized["missing_purchase_bounds"]["scope"], bounds.scope);
    assert_eq!(serialized["reason"], "incomplete_replacement_evidence");
    assert!(gaps.accounts[&account].report.is_none());
    assert_eq!(
        gaps.accounts[&account].gaps,
        vec![crate::opening_sales::history::property_window::Gap::MissingReport]
    );
    assert_eq!(p, before, "diagnostic must not mutate accounting");
    let carry_assumption = authority
        .clone()
        .assuming_recorded_carries_at_window_close();
    assert_eq!(
        p.canadian_finalization_blocker(Some(&carry_assumption))
            .unwrap()
            .unwrap(),
        blocker,
        "ownership assumptions cannot supply missing household purchase history"
    );
    let other = Policy::new(
        "e".repeat(64),
        AcquisitionHistory::default(),
        vec![DeclaredScope {
            source_member: owner,
            property: "A-property".into(),
            accounts: [account].into(),
            from: at(2026, 11, 1),
            through: at(2027, 12, 31),
            source_sha256: "d".repeat(64),
        }],
    )
    .unwrap();
    assert!(p.canadian_finalization_blocker(Some(&other)).is_err());
    assert_eq!(
        p.canadian_finalization_blocker(None)
            .unwrap()
            .unwrap()
            .reason,
        "no_bound_policy"
    );
    assert_eq!(p, before);
}

#[test]
fn original_gain_revised_to_a_loss_still_requires_replacement_evidence() {
    let (mut p, account, owner, _) = bound();
    let id = sell_one(&mut p, account, at(2026, 12, 15), 980.);
    let original = p.pooled_book().unwrap().recorded_sale(id).unwrap();
    assert_eq!(original.gain.amount(), Decimal::from(24));
    // An independently established earlier basis correction turns the original
    // gain into a loss. The source receipt must stay immutable, while admission
    // must use the current Book gain (and still needs the missing report prefix).
    p.with_pooled_book(|_, book| {
        book.revise_basis(tax::ca::acb_book::audit::BasisAddition {
            id: "synthetic-original-cost-correction".into(),
            effective: Point::Opening,
            account,
            lot: original.lot,
            amount: Currency::from_f64(600.),
        })
    })
    .unwrap();
    p.close_canadian_windows_before_turn(at(2027, 1, 15))
        .unwrap();
    let observation = p.pending_canadian_finalizations().next().unwrap();
    assert_eq!(observation.source_sale.tax.ca_gain, 24.);
    assert_eq!(
        observation
            .accounted_sale(p.pooled_book().unwrap())
            .unwrap()
            .gain
            .amount(),
        Decimal::from(-6)
    );
    let authority = policy(&p, owner);
    let before = p.clone();
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 15), Some(&authority))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p.canadian_finalization_records().count(), 0);
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 1);
    let blocker = p
        .canadian_finalization_blocker(Some(&authority))
        .unwrap()
        .unwrap();
    assert_eq!(blocker.source.unwrap().gain.amount(), Decimal::from(-6));
    assert_eq!(p, before);
}

#[test]
fn derived_single_owner_basis_matches_earlier_addition_when_no_pool_reduction_intervenes() {
    let (mut p, account, owner, bought) = bound();
    let (id, earlier_point) = execute(&mut p, account, bought);
    let source_lot = p.pooled_book().unwrap().recorded_sale(id).unwrap().lot;
    // A further identical-property acquisition changes the average pool cost.
    // An unrelated bond acquisition must not count as another replacement.
    p.close_canadian_windows_before_turn(at(2026, 12, 17))
        .unwrap();
    let valuation = p.accounting_valuation();
    for (asset, symbol, property, amount) in [
        (AssetClass::Equity, "A", "A-property", 49.),
        (AssetClass::Bond, "BND", "B-property", 100.),
    ] {
        p.with_pooled_book(|p, book| {
            p.credit_pooled_purchase(
                account,
                Purchase {
                    asset,
                    amount,
                    at: at(2026, 12, 17),
                    valuation,
                    bindings: [(
                        Symbol::new(symbol),
                        PropertyBinding {
                            account,
                            lot: LotId::new(),
                            property: property.into(),
                            shares_per_native_unit: Decimal::ONE,
                        },
                    )]
                    .into(),
                },
                book,
            )
        })
        .unwrap();
    }
    p.close_canadian_windows_before_turn(at(2027, 1, 15))
        .unwrap();
    let authority = policy(&p, owner);
    let mut earlier = p.clone();
    let mut expected = evidence(id);
    expected.purchases.as_mut().unwrap().units = Quantity::new(Decimal::from(2)).into();
    expected.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::from(20)).into();
    earlier
        .finalize_canadian_loss(expected, |_| {
            let mut basis = treatment(account, bought, earlier_point);
            basis.destinations[0].amount = Currency::from_f64(50.);
            Ok(basis)
        })
        .unwrap();
    let corrections = p
        .finalize_closed_canadian_losses(at(2027, 1, 15), Some(&authority))
        .unwrap();
    assert_eq!(corrections.len(), 1);
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 0);
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 15), Some(&authority))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p.usd_cash_book(), earlier.usd_cash_book());
    assert_eq!(p.total_balance(), earlier.total_balance());
    let gain = |portfolio: &PortfolioState| {
        let mut book = portfolio.pooled_book().unwrap().clone();
        book.begin_accounting_date(at(2027, 1, 16)).unwrap();
        book.dispose(account, source_lot, Decimal::ONE, Currency::from_f64(49.))
            .unwrap()
            .gain
    };
    assert_eq!(gain(&p), gain(&earlier));
}

#[test]
fn intervening_sale_does_not_get_an_invented_basis_date() {
    let (mut p, account, owner, bought) = bound();
    let (source, acquired) = execute(&mut p, account, bought);
    p.close_canadian_windows_before_turn(at(2026, 12, 17))
        .unwrap();
    let valuation = p.accounting_valuation();
    p.with_pooled_book(|p, book| {
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: 49.,
                priority: SleevePriority::EquityFirst,
                at: at(2026, 12, 17),
                valuation,
                charitable_inkind: 0.,
            },
            book,
        )
    })
    .unwrap();
    p.close_canadian_windows_before_turn(at(2027, 1, 18))
        .unwrap();
    let authority = policy(&p, owner);
    let before = p.clone();
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 18), Some(&authority))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p, before);
    // The intervening withdrawal spans two lots; neither later sale may skip
    // the unresolved original disposition in the chronological ledger.
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 3);
    let blocker = p
        .canadian_finalization_blocker(Some(&authority))
        .unwrap()
        .unwrap();
    assert_eq!(blocker.transaction, Some(source));
    assert_eq!(blocker.reason, "intervening_pool_reduction_basis_timing");
    assert_eq!(p, before);

    // The explicitly selected assumption resolves this case while retaining
    // its uncertainty, rather than certifying a statutory effective date.
    let mut assumed = p.clone();
    let assumed_policy = policy(&assumed, owner).assuming_window_close();
    assumed
        .finalize_closed_canadian_losses(at(2027, 1, 18), Some(&assumed_policy))
        .unwrap();
    assert_eq!(
        assumed
            .canadian_finalization_status()
            .closed_unresolved_sales,
        0
    );
    let warning = assumed
        .canadian_tax_assumptions()
        .find(|w| w.transaction == source)
        .unwrap();
    assert_eq!(
        warning.code,
        crate::opening_sales::history::canadian_policy::TIMING_ASSUMPTION
    );
    assert_eq!(warning.denied_nominal_cad, Currency::from_f64(25.));
    let saved = assumed.archive().unwrap();
    assert_eq!(
        saved
            .restore(assumed.original_acquisition_history())
            .unwrap(),
        assumed
    );
    let count = assumed.canadian_tax_assumptions().count();
    assert!(
        assumed
            .finalize_closed_canadian_losses(at(2027, 1, 18), Some(&assumed_policy))
            .unwrap()
            .is_empty()
    );
    assert_eq!(assumed.canadian_tax_assumptions().count(), count);
    let mut damaged = serde_json::to_value(saved).unwrap();
    damaged["replacement_journal"]["canadian_finalization"]["assumptions"][0]["transaction"] =
        serde_json::json!(u64::MAX);
    let damaged: crate::portfolio_state::archive::Archive =
        serde_json::from_value(damaged).unwrap();
    assert!(damaged.restore(None).is_err());

    // Counterfactual accounting, NOT admission of either date as tax law.
    // A C$25 cost addition before a one-share sale from a 19-share pool
    // changes that sale's gain by C$25/19. Waiting until the close does not.
    // Equal denial amounts and equal final custody therefore do not establish
    // equal tax consequences; removing the resolver guard is not a valid fix.
    let mut facts = evidence(source);
    facts.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::from(18)).into();
    let mut earlier = p.clone();
    let mut later = p.clone();
    let closed = p.pooled_book().unwrap().accounting_point().unwrap();
    let Outcome::Finalized {
        raw_gain_corrections: early_changes,
        ..
    } = earlier
        .finalize_canadian_loss(facts.clone(), |_| Ok(treatment(account, bought, acquired)))
        .unwrap()
    else {
        panic!("explicit counterfactual must finalize")
    };
    let Outcome::Finalized {
        raw_gain_corrections: late_changes,
        ..
    } = later
        .finalize_canadian_loss(facts, |_| Ok(treatment(account, bought, closed)))
        .unwrap()
    else {
        panic!("explicit counterfactual must finalize")
    };
    assert_eq!(early_changes.len(), 2);
    assert!(late_changes.is_empty());
    let gain_change: Decimal = early_changes
        .iter()
        .map(|c| c.after.amount() - c.before.amount())
        .sum();
    // Native lot quantities come from f64 execution; this oracle tolerance
    // only compares the hand-calculated ratio, never changes accounting rules.
    let expected = -Decimal::from(25) / Decimal::from(19);
    assert!((gain_change - expected).abs() < Decimal::new(1, 12));
    assert_eq!(earlier.accounts, later.accounts);
    assert_eq!(earlier.usd_cash_book(), later.usd_cash_book());
    assert_ne!(
        earlier
            .pooled_book()
            .unwrap()
            .basis_for_lot(account, bought),
        later.pooled_book().unwrap().basis_for_lot(account, bought)
    );
}

#[test]
fn ownership_change_or_non_sale_removal_cannot_be_promoted_to_safe_basis() {
    let (mut p, account, owner, bought) = bound();
    let (source, _) = execute(&mut p, account, bought);
    let authority = policy(&p, owner);
    let original_book = p.pooled_book().unwrap().clone();
    p.close_canadian_windows_before_turn(at(2027, 1, 15))
        .unwrap();
    let observation = p.pending_canadian_finalizations().next().unwrap();
    for transfer in [false, true] {
        let mut changed = original_book.clone();
        changed.begin_accounting_date(at(2026, 12, 20)).unwrap();
        if transfer {
            changed.carry_owner_cost(owner, MemberId::new()).unwrap();
        } else {
            let lot = changed.recorded_sale(source).unwrap().lot;
            changed.remove_units(account, lot, Decimal::ONE).unwrap();
        }
        changed.begin_accounting_date(at(2027, 1, 15)).unwrap();
        assert!(matches!(
            authority
                .resolve(&changed, observation, at(2027, 1, 15))
                .unwrap(),
            CanadianLossResolution::Unresolved(_)
        ));
    }
    // A declaration that ends before the full window is unavailable evidence,
    // not an instruction to extend the declaration or stop the simulation.
    let expired = Policy::new(
        "c".repeat(64),
        AcquisitionHistory::default(),
        vec![DeclaredScope {
            source_member: owner,
            property: "A-property".into(),
            accounts: p
                .pooled_book()
                .unwrap()
                .tax_accounts()
                .map(|(id, _)| id)
                .collect(),
            from: at(2026, 11, 1),
            through: at(2027, 1, 13),
            source_sha256: "d".repeat(64),
        }],
    )
    .unwrap();
    assert!(matches!(
        expired
            .resolve(p.pooled_book().unwrap(), observation, at(2027, 1, 15))
            .unwrap(),
        CanadianLossResolution::Unresolved(_)
    ));
    assert!(
        authority
            .resolve(p.pooled_book().unwrap(), observation, at(2027, 1, 16))
            .is_err()
    );
}

#[test]
fn inheritance_distinguishes_incoming_older_holdings_from_outgoing_source_or_buyer() {
    // Real inheritance, sale and purchase in both directions and four orders.
    // Incoming older holdings leave the surviving source/acquirer unchanged.
    // An outgoing source/acquirer after their operation remains unresolved.
    for (transfer_phase, outgoing) in
        (0..4).flat_map(|phase| [false, true].map(move |outgoing| (phase, outgoing)))
    {
        let (mut p, account, owner, _) = initial_with_owners(true);
        let other_owner = p
            .pooled_book()
            .unwrap()
            .tax_accounts()
            .find(|(_, member)| *member != owner)
            .unwrap()
            .1;
        p.begin_canadian_finalization_from_opening(
            Some(&"c".repeat(64)),
            at(2026, 11, 1),
            &[],
            &[],
        )
        .unwrap();
        p.close_canadian_windows_before_turn(at(2026, 11, 1))
            .unwrap();
        let carry = |p: &mut PortfolioState, day| {
            p.close_canadian_windows_before_turn(day).unwrap();
            let mut structure = p
                .pooled_book()
                .unwrap()
                .tax_accounts()
                .map(|(id, member)| {
                    (
                        id,
                        portfolio::Account {
                            id,
                            legal_owners: [member].into(),
                            tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(
                                member,
                            ),
                            account_type: p.accounts[&id].account_type,
                            currency: p.accounts[&id].currency,
                            brokerage: None,
                            opened_at: at(2026, 1, 1),
                            closed_at: None,
                        },
                    )
                })
                .collect();
            p.with_pooled_book(|p, book| {
                let (from, to) = if outgoing {
                    (owner, other_owner)
                } else {
                    (other_owner, owner)
                };
                p.roll_over_pooled_accounts(from, to, day, &mut structure, book)
            })
            .unwrap();
        };
        let buy = |p: &mut PortfolioState, day| {
            p.close_canadian_windows_before_turn(day).unwrap();
            let valuation = p.accounting_valuation();
            p.with_pooled_book(|p, book| {
                p.credit_pooled_purchase(
                    account,
                    Purchase {
                        asset: AssetClass::Equity,
                        amount: 49.,
                        at: day,
                        valuation,
                        bindings: [(
                            Symbol::new("A"),
                            PropertyBinding {
                                account,
                                lot: LotId::new(),
                                property: "A-property".into(),
                                shares_per_native_unit: Decimal::ONE,
                            },
                        )]
                        .into(),
                    },
                    book,
                )
            })
            .unwrap();
        };
        if transfer_phase == 0 {
            carry(&mut p, at(2026, 12, 15));
        }
        if transfer_phase == 1 {
            buy(&mut p, at(2026, 12, 1));
            carry(&mut p, at(2026, 12, 2));
        }
        let value = p.accounts[&account].equity.value();
        let source = sell_one(&mut p, account, at(2026, 12, 15), value);
        if transfer_phase == 2 {
            carry(&mut p, at(2026, 12, 15));
        }
        if transfer_phase != 1 {
            buy(
                &mut p,
                at(2026, 12, if transfer_phase == 0 { 15 } else { 16 }),
            );
        }
        if transfer_phase == 3 {
            carry(&mut p, at(2026, 12, 17));
        }
        p.close_canadian_windows_before_turn(at(2027, 1, 18))
            .unwrap();
        let source_owner = p
            .pooled_book()
            .unwrap()
            .recorded_sale(source)
            .unwrap()
            .member;
        let authority = policy(&p, source_owner).assuming_affiliated_owners_at_window_close();
        let observation = p
            .pending_canadian_finalizations()
            .find(|o| o.source_sale.acb_transaction == Some(source))
            .unwrap();
        let window = authority
            .basis_window(p.pooled_book().unwrap(), observation, at(2027, 1, 18))
            .unwrap()
            .unwrap();
        assert_eq!(window.modeled.ownership_changes.len(), 1);
        let transfer = &window.modeled.ownership_transfers[0];
        assert_eq!(transfer.transaction, window.modeled.ownership_changes[0]);
        assert_eq!(transfer.from, if outgoing { owner } else { other_owner });
        assert_eq!(transfer.to, if outgoing { other_owner } else { owner });
        assert_eq!(
            transfer.scope,
            tax::ca::acb_book::audit::property_window::OwnershipTransferKind::TaxablePoolCarry
        );
        assert_eq!(window.modeled.acquisitions.len(), 1);
        assert!(window.reported.is_empty());
        let result = authority
            .resolve(p.pooled_book().unwrap(), observation, at(2027, 1, 18))
            .unwrap();
        if transfer_phase == 0 || !outgoing {
            let strict_result = policy(&p, source_owner)
                .resolve(p.pooled_book().unwrap(), observation, at(2027, 1, 18))
                .unwrap();
            // Buying before the split-lot withdrawal creates another recorded
            // source-pool sale after the first receipt. Receiving an older pool
            // must not waive that independent timing requirement.
            if transfer_phase == 1 {
                assert!(!window.modeled.pool_reductions_after_sale.is_empty());
                assert!(matches!(
                    strict_result,
                    CanadianLossResolution::Unresolved("intervening_pool_reduction_basis_timing")
                ));
            } else {
                assert!(
                    matches!(&strict_result, CanadianLossResolution::Ready(_, _, codes) if codes.is_empty()),
                    "phase={transfer_phase}, outgoing={outgoing}, strict={strict_result:?}"
                );
            }
            let CanadianLossResolution::Ready(_, treatment, assumption) = result else {
                panic!("source/acquirer ownership remains established: {result:?}");
            };
            assert_eq!(treatment.destinations.len(), 1);
            assert_eq!(
                p.pooled_book()
                    .unwrap()
                    .tax_owner(treatment.destinations[0].account)
                    .unwrap(),
                source_owner
            );
            assert_eq!(
                assumption,
                (transfer_phase == 1)
                    .then_some(crate::opening_sales::history::canadian_policy::TIMING_ASSUMPTION)
                    .into_iter()
                    .collect()
            );
            p.finalize_closed_canadian_losses(at(2027, 1, 18), Some(&authority))
                .unwrap();
            assert!(
                p.canadian_finalization_records()
                    .any(|r| r.source.transaction == source)
            );
        } else {
            assert!(matches!(
                result,
                CanadianLossResolution::Unresolved(
                    "unsupported_basis_recipient_or_ownership_change"
                )
            ));
            // Explicitly declared carry mode follows the modeled replacement
            // purchase into its surviving owner. Strict policy above remains
            // unresolved; resolution alone mutates neither ledger nor custody.
            use crate::opening_sales::history::canadian_policy::CARRY_ASSUMPTION;
            let assumed = policy(&p, source_owner).assuming_recorded_carries_at_window_close();
            let unchanged = p.clone();
            let CanadianLossResolution::Ready(evidence, treatment, codes) = assumed
                .resolve(p.pooled_book().unwrap(), observation, at(2027, 1, 18))
                .unwrap()
            else {
                panic!("recorded outgoing carry must be supported by its declared assumption")
            };
            assert_eq!(p, unchanged);
            assert!(codes.contains(CARRY_ASSUMPTION));
            assert_eq!(treatment.destinations.len(), 1);
            assert_eq!(
                p.pooled_book()
                    .unwrap()
                    .tax_owner(treatment.destinations[0].account)
                    .unwrap(),
                other_owner
            );
            let tax::ca::superficial_loss::Outcome::Assessed(assessment) =
                tax::ca::superficial_loss::finalize::assess_evidence(
                    p.pooled_book().unwrap(),
                    &evidence,
                )
                .unwrap()
                .unwrap()
            else {
                panic!("complete evidence")
            };
            assert_eq!(
                treatment.destinations[0].amount,
                assessment.denied_nominal_cad
            );
            let point = p.pooled_book().unwrap().accounting_point();
            p.finalize_closed_canadian_losses(at(2027, 1, 18), Some(&assumed))
                .unwrap();
            assert!(
                p.canadian_finalization_records()
                    .any(|r| r.source.transaction == source)
            );
            assert!(
                p.canadian_tax_assumptions()
                    .any(|a| a.code == CARRY_ASSUMPTION)
            );
            assert_ne!(p.pooled_book().unwrap().accounting_point(), point);
            let once = p.clone();
            p.finalize_closed_canadian_losses(at(2027, 1, 18), Some(&assumed))
                .unwrap();
            assert_eq!(p, once);
        }
    }
}

#[test]
fn affiliated_owner_assumption_posts_one_denial_to_both_pools_and_survives_restore() {
    use crate::opening_sales::history::canadian_policy::{RECIPIENT_ASSUMPTION, TIMING_ASSUMPTION};
    let (mut p, account, owner, _) = initial_with_owners(true);
    let (other, other_owner) = p
        .pooled_book()
        .unwrap()
        .tax_accounts()
        .find(|(_, member)| *member != owner)
        .unwrap();
    p.accounts.get_mut(&other).unwrap().equity.set_value(490.);
    p.recompute_aggregate_cache();
    let basket = p.accounts[&account]
        .purchase_policy
        .as_ref()
        .unwrap()
        .as_ref()
        .clone();
    p.install_purchase_policies(&[(other, basket)].into())
        .unwrap();
    p.begin_canadian_finalization_from_opening(Some(&"c".repeat(64)), at(2026, 11, 1), &[], &[])
        .unwrap();
    p.close_canadian_windows_before_turn(at(2026, 11, 1))
        .unwrap();
    let source = sell_one(&mut p, account, at(2026, 12, 15), 490.);
    p.close_canadian_windows_before_turn(at(2026, 12, 16))
        .unwrap();
    let valuation = p.accounting_valuation();
    for (id, amount) in [(account, 49.), (other, 98.)] {
        p.with_pooled_book(|p, book| {
            p.credit_pooled_purchase(
                id,
                Purchase {
                    asset: AssetClass::Equity,
                    amount,
                    at: at(2026, 12, 16),
                    valuation,
                    bindings: [(
                        Symbol::new("A"),
                        PropertyBinding {
                            account: id,
                            lot: LotId::new(),
                            property: "A-property".into(),
                            shares_per_native_unit: Decimal::ONE,
                        },
                    )]
                    .into(),
                },
                book,
            )
        })
        .unwrap();
    }
    p.close_canadian_windows_before_turn(at(2026, 12, 17))
        .unwrap();
    p.with_pooled_book(|p, book| {
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: 49.,
                priority: SleevePriority::EquityFirst,
                at: at(2026, 12, 17),
                valuation,
                charitable_inkind: 0.,
            },
            book,
        )
    })
    .unwrap();
    p.close_canadian_windows_before_turn(at(2027, 1, 18))
        .unwrap();
    let strict = policy(&p, owner).assuming_window_close();
    let before = p.clone();
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 18), Some(&strict))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p, before);
    assert_eq!(
        p.canadian_finalization_blocker(Some(&strict))
            .unwrap()
            .unwrap()
            .reason,
        "unsupported_basis_recipient_or_ownership_change"
    );
    let authority = policy(&p, owner).assuming_affiliated_owners_at_window_close();
    let value = p.total_balance();
    let cash = p.usd_cash_book().cloned();
    let us_lots = |p: &PortfolioState| {
        p.accounts
            .iter()
            .flat_map(|(account, a)| {
                a.equity
                    .lots
                    .iter()
                    .map(move |l| (*account, l.id, l.quantity, l.basis.us_per_unit))
            })
            .collect::<Vec<_>>()
    };
    let us_before = us_lots(&p);
    let corrections = p
        .finalize_closed_canadian_losses(at(2027, 1, 18), Some(&authority))
        .unwrap();
    assert!(!corrections.is_empty());
    let first = p
        .canadian_finalization_records()
        .find(|r| r.source.transaction == source)
        .unwrap();
    assert_eq!(
        first.assessment.unwrap().denied_nominal_cad,
        Currency::from_f64(49.)
    );
    let destinations = &first.treatment.destinations;
    assert_eq!(destinations.len(), 2);
    assert_eq!(
        destinations
            .iter()
            .map(|d| d.amount.amount())
            .sum::<Decimal>(),
        Decimal::from(49)
    );
    let seller = destinations
        .iter()
        .find(|d| p.pooled_book().unwrap().tax_owner(d.account).unwrap() == owner)
        .unwrap()
        .amount
        .amount();
    let affiliated = destinations
        .iter()
        .find(|d| p.pooled_book().unwrap().tax_owner(d.account).unwrap() == other_owner)
        .unwrap()
        .amount
        .amount();
    assert!((affiliated - seller * Decimal::from(2)).abs() < Decimal::new(1, 24));
    let warnings: Vec<_> = p
        .canadian_tax_assumptions()
        .filter(|w| w.transaction == source)
        .collect();
    assert_eq!(
        warnings
            .iter()
            .map(|w| w.code.as_str())
            .collect::<BTreeSet<_>>(),
        [RECIPIENT_ASSUMPTION, TIMING_ASSUMPTION].into()
    );
    assert!(
        warnings
            .iter()
            .all(|w| w.denied_nominal_cad == Currency::from_f64(49.))
    );
    assert_eq!(p.total_balance(), value);
    assert_eq!(p.usd_cash_book(), cash.as_ref());
    assert_eq!(us_lots(&p), us_before);
    let mut restored = p
        .archive()
        .unwrap()
        .restore(p.original_acquisition_history())
        .unwrap();
    assert_eq!(restored, p);
    assert!(
        restored
            .finalize_closed_canadian_losses(at(2027, 1, 18), Some(&authority))
            .unwrap()
            .is_empty()
    );
    assert_eq!(restored, p);
}

#[test]
fn explicit_relative_weights_allocate_full_denial_after_one_buyer_exits() {
    use crate::opening_sales::history::canadian_policy::{
        NORMALIZATION_ASSUMPTION, RECIPIENT_ASSUMPTION, TIMING_ASSUMPTION,
    };
    let (mut p, account, owner, _) = initial_with_owners(true);
    let (other, _) = p
        .pooled_book()
        .unwrap()
        .tax_accounts()
        .find(|(_, member)| *member != owner)
        .unwrap();
    p.accounts.get_mut(&other).unwrap().equity.set_value(490.);
    p.recompute_aggregate_cache();
    let basket = p.accounts[&account]
        .purchase_policy
        .as_ref()
        .unwrap()
        .as_ref()
        .clone();
    p.install_purchase_policies(&[(other, basket)].into())
        .unwrap();
    p.begin_canadian_finalization_from_opening(Some(&"c".repeat(64)), at(2026, 11, 1), &[], &[])
        .unwrap();
    p.close_canadian_windows_before_turn(at(2026, 11, 1))
        .unwrap();
    p.close_canadian_windows_before_turn(at(2026, 12, 15))
        .unwrap();
    let valuation = p.accounting_valuation();
    let source = p
        .with_pooled_book(|p, book| {
            p.withdraw_pooled_for_consumption(
                account,
                Withdrawal {
                    amount: 98.,
                    priority: SleevePriority::EquityFirst,
                    at: at(2026, 12, 15),
                    valuation,
                    charitable_inkind: 0.,
                },
                book,
            )
        })
        .unwrap()
        .equity
        .sells[0]
        .acb_transaction
        .unwrap();
    assert_eq!(
        p.pooled_book().unwrap().recorded_sale(source).unwrap().gain,
        Currency::from_f64(-98.)
    );
    p.close_canadian_windows_before_turn(at(2026, 12, 16))
        .unwrap();
    for id in [account, other] {
        p.with_pooled_book(|p, book| {
            p.credit_pooled_purchase(
                id,
                Purchase {
                    asset: AssetClass::Equity,
                    amount: 49.,
                    at: at(2026, 12, 16),
                    valuation,
                    bindings: [(
                        Symbol::new("A"),
                        PropertyBinding {
                            account: id,
                            lot: LotId::new(),
                            property: "A-property".into(),
                            shares_per_native_unit: Decimal::ONE,
                        },
                    )]
                    .into(),
                },
                book,
            )
        })
        .unwrap();
    }
    p.close_canadian_windows_before_turn(at(2026, 12, 17))
        .unwrap();
    let remaining = p.accounts[&account].equity.value();
    p.with_pooled_book(|p, book| {
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: remaining,
                priority: SleevePriority::EquityFirst,
                at: at(2026, 12, 17),
                valuation,
                charitable_inkind: 0.,
            },
            book,
        )
    })
    .unwrap();
    p.close_canadian_windows_before_turn(at(2027, 1, 18))
        .unwrap();
    // Old affiliated method cannot cover two affected units with one positive
    // recipient weight. No mutation or implicit adoption of the new assumption.
    let old = policy(&p, owner).assuming_affiliated_owners_at_window_close();
    let before = p.clone();
    assert!(
        p.finalize_closed_canadian_losses(at(2027, 1, 18), Some(&old))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p, before);
    assert_eq!(
        p.canadian_finalization_blocker(Some(&old))
            .unwrap()
            .unwrap()
            .reason,
        "unsupported_basis_recipient_or_ownership_change"
    );
    let authority = policy(&p, owner).assuming_relative_owner_weights_at_window_close();
    let us_lots = |p: &PortfolioState| {
        p.accounts
            .iter()
            .flat_map(|(account, a)| {
                a.equity
                    .lots
                    .iter()
                    .map(move |l| (*account, l.id, l.quantity, l.basis.us_per_unit))
            })
            .collect::<Vec<_>>()
    };
    let us_before = us_lots(&p);
    let cash = p.usd_cash_book().cloned();
    let balance = p.total_balance();
    assert!(
        !p.finalize_closed_canadian_losses(at(2027, 1, 18), Some(&authority))
            .unwrap()
            .is_empty()
    );
    let first = p
        .canadian_finalization_records()
        .find(|r| r.source.transaction == source)
        .unwrap();
    let assessment = first.assessment.unwrap();
    assert_eq!(assessment.denied_nominal_cad, Currency::from_f64(98.));
    assert_eq!(
        assessment.affected_units.amount(),
        tax::quantity::ExactUnits::from_decimal(Decimal::from(2))
    );
    assert_eq!(first.treatment.destinations.len(), 1);
    assert_eq!(first.treatment.destinations[0].account, other);
    assert_eq!(
        first.treatment.destinations[0].amount,
        Currency::from_f64(98.)
    );
    assert_eq!(first.treatment.uncapitalized, Currency::zero());
    let warnings: Vec<_> = p
        .canadian_tax_assumptions()
        .filter(|w| w.transaction == source)
        .collect();
    assert_eq!(
        warnings
            .iter()
            .map(|w| w.code.as_str())
            .collect::<BTreeSet<_>>(),
        [
            NORMALIZATION_ASSUMPTION,
            RECIPIENT_ASSUMPTION,
            TIMING_ASSUMPTION
        ]
        .into()
    );
    assert!(
        warnings
            .iter()
            .all(|w| w.denied_nominal_cad == Currency::from_f64(98.))
    );
    // Multiple distinct assumptions survive the unchanged archive list format;
    // the same assumption twice is still invalid.
    let mut duplicate = serde_json::to_value(p.archive().unwrap()).unwrap();
    let records = duplicate["replacement_journal"]["canadian_finalization"]["assumptions"]
        .as_array_mut()
        .unwrap();
    records.push(records[0].clone());
    let duplicate: crate::portfolio_state::archive::Archive =
        serde_json::from_value(duplicate).unwrap();
    assert!(duplicate.restore(p.original_acquisition_history()).is_err());
    let mut inconsistent = serde_json::to_value(p.archive().unwrap()).unwrap();
    let records = inconsistent["replacement_journal"]["canadian_finalization"]["assumptions"]
        .as_array_mut()
        .unwrap();
    records
        .iter_mut()
        .find(|r| r["transaction"] == source)
        .unwrap()["applied_at"] = serde_json::json!("2027-01-17");
    let inconsistent: crate::portfolio_state::archive::Archive =
        serde_json::from_value(inconsistent).unwrap();
    assert!(
        inconsistent
            .restore(p.original_acquisition_history())
            .is_err()
    );
    assert_eq!(us_lots(&p), us_before);
    assert_eq!(p.usd_cash_book(), cash.as_ref());
    assert_eq!(p.total_balance(), balance);
    let mut restored = p
        .archive()
        .unwrap()
        .restore(p.original_acquisition_history())
        .unwrap();
    assert_eq!(restored, p);
    assert!(
        restored
            .finalize_closed_canadian_losses(at(2027, 1, 18), Some(&authority))
            .unwrap()
            .is_empty()
    );
    assert_eq!(restored, p);
}
