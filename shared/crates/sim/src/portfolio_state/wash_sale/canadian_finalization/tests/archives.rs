//! Restore the complete portfolio during actual native custody execution.
//! The runner event log, policy and sampler are separate; this is not yet
//! a whole-household checkpoint or observed-history admission test.
use super::*;

#[test]
fn restored_pending_sale_still_requires_its_actual_book_receipt_before_closing() {
    let (mut p, account, _, bought) = initial();
    p.begin_canadian_window_finalization().unwrap();
    execute(&mut p, account, bought);
    let mut changed = serde_json::to_value(&p.replacement_journal.canadian_windows).unwrap();
    let price = changed["pending"][0]["source_sale"]["unit_proceeds"]
        .as_f64()
        .unwrap();
    changed["pending"][0]["source_sale"]["unit_proceeds"] = serde_json::json!(price + 1.);
    // Structurally valid bytes are not authenticated accounting evidence.
    p.replacement_journal.canadian_windows = serde_json::from_value(changed).unwrap();
    let before = p.clone();
    assert!(
        p.close_canadian_windows_before_turn(at(2027, 1, 15))
            .is_err()
    );
    assert_eq!(p, before);
    assert_eq!(p.canadian_finalization_status().open_sale_windows, 1);
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 0);
}

fn restore_accounting(p: &mut PortfolioState) {
    let before = p.clone();
    let bytes = serde_json::to_vec(&p.archive().unwrap()).unwrap();
    let saved: crate::portfolio_state::archive::Archive = serde_json::from_slice(&bytes).unwrap();
    *p = saved
        .restore(before.original_acquisition_history())
        .unwrap();
    assert_eq!(*p, before);
}

#[test]
fn portfolio_checkpoint_cannot_forget_pending_or_closed_sales_or_invent_capacity() {
    let (mut p, account, _, bought) = initial();
    p.begin_canadian_window_finalization().unwrap();
    execute(&mut p, account, bought);
    for closed in [false, true] {
        if closed {
            p.close_canadian_windows_before_turn(at(2027, 1, 15))
                .unwrap();
        }
        let value = serde_json::to_value(p.archive().unwrap()).unwrap();
        let queue = if closed {
            "/replacement_journal/canadian_finalization/closed"
        } else {
            "/replacement_journal/canadian_windows/pending"
        };
        for (pointer, replacement) in [
            (queue, serde_json::json!([])),
            (
                "/replacement_journal/next_acquisition_order",
                serde_json::json!(0),
            ),
        ] {
            let mut changed = value.clone();
            *changed.pointer_mut(pointer).unwrap() = replacement;
            let saved: crate::portfolio_state::archive::Archive =
                serde_json::from_value(changed).unwrap();
            assert!(saved.restore(None).is_err(), "accepted {pointer}");
        }
        let mut changed = value.clone();
        let accounts = changed["accounts"].as_array_mut().unwrap();
        let mut extra = accounts[0].clone();
        extra[0] = serde_json::to_value(AccountId::new()).unwrap();
        accounts.push(extra);
        let saved: crate::portfolio_state::archive::Archive =
            serde_json::from_value(changed).unwrap();
        assert!(
            saved.restore(None).is_err(),
            "unbound taxable account was admitted"
        );
    }
}

#[test]
fn restored_book_and_finalizations_preserve_native_income_and_exactly_once_behavior() {
    let (mut uninterrupted, account, _, bought) = initial();
    let identity = "a".repeat(64);
    uninterrupted
        .begin_canadian_finalization_from_opening(Some(&identity), at(2026, 11, 1), &[], &[])
        .unwrap();
    let (id, effective) = execute(&mut uninterrupted, account, bought);
    let mut restored = uninterrupted.clone();
    // Round-trip while the sale window is still open.
    restore_accounting(&mut restored);
    let today = at(2027, 1, 15);
    let policy = BoundaryPolicy {
        identity,
        first: Some(evidence(id)),
        treatment: treatment(account, bought, effective),
    };
    for path in [&mut uninterrupted, &mut restored] {
        path.close_canadian_windows_before_turn(today).unwrap();
    }
    // Also round-trip with a closed, unresolved sale.
    restore_accounting(&mut restored);
    let expected = uninterrupted
        .finalize_closed_canadian_losses(today, Some(&policy))
        .unwrap();
    let actual = restored
        .finalize_closed_canadian_losses(today, Some(&policy))
        .unwrap();
    assert_eq!(actual, expected);
    assert_eq!(actual.len(), 1);
    assert!(
        matches!(&actual[0].event, CashflowEvent::IncomeObserved { amount, at: date, .. }
        if amount.amount() == Decimal::from(25) && *date == at(2026, 12, 15))
    );
    assert_eq!(restored, uninterrupted);
    let audit =
        serde_json::to_value(restored.canadian_finalization_records().collect::<Vec<_>>()).unwrap();
    // Completed archives retain basis and cannot re-emit the tax observation.
    restore_accounting(&mut restored);
    assert_eq!(
        serde_json::to_value(restored.canadian_finalization_records().collect::<Vec<_>>()).unwrap(),
        audit
    );
    assert!(
        restored
            .finalize_closed_canadian_losses(today, Some(&policy))
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        restored
            .finalize_canadian_loss(evidence(id), |_| Ok(policy.treatment.clone()))
            .unwrap(),
        Outcome::AlreadyFinalized
    );
    assert_eq!(restored, uninterrupted);
    for path in [&mut uninterrupted, &mut restored] {
        path.close_canadian_windows_before_turn(at(2027, 2, 1))
            .unwrap();
        assert!(
            path.finalize_closed_canadian_losses(at(2027, 2, 1), Some(&policy))
                .unwrap()
                .is_empty()
        );
    }
    assert_eq!(restored, uninterrupted);
}
