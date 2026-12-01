use super::*;
use crate::{
    portfolio_state::purchases::{Instrument, PurchasePolicy},
    realization::pooled::{Purchase, Withdrawal},
    withdrawal_sourcing::SleevePriority,
};
use cashflow::{CashflowEvent, TaxFacet};
use domain::{
    asset_class::AssetClass,
    currency::{Currency, ExchangeRate},
    id::{AccountId, LotId},
    quantity::Quantity,
    symbol::Symbol,
    time::{Date, Timestamp},
};
use rust_decimal::Decimal;
use tax::ca::{
    acb_book::{PropertyBinding, audit::Point},
    superficial_loss::{ClosingOwnership, Purchases, finalize::Destination},
};

mod archives;
mod scoped_policy;

fn at(y: i32, m: u32, d: u32) -> Date {
    Date::from_ymd(y, m, d).unwrap()
}

fn initial() -> (PortfolioState, AccountId, MemberId, LotId) {
    initial_with_owners(false)
}

fn initial_with_owners(separate_owners: bool) -> (PortfolioState, AccountId, MemberId, LotId) {
    let (mut p, book, account, owner, _) =
        super::super::tests::pooled_replacement_book_with_owners(separate_owners);
    p.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::ONE,
        Timestamp::from_date(at(2026, 11, 1)),
    )));
    p.install_pooled_book(book).unwrap();
    p.accounts.get_mut(&account).unwrap().equity.set_value(490.);
    p.recompute_aggregate_cache();
    p.install_purchase_policies(
        &[(
            account,
            PurchasePolicy {
                equity: [(
                    Symbol::new("A"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 49.,
                    },
                )]
                .into(),
                bond: [(
                    Symbol::new("BND"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 100.,
                    },
                )]
                .into(),
            },
        )]
        .into(),
    )
    .unwrap();
    (p, account, owner, LotId::new())
}

// Real native sale and purchase, shared by the legacy-control and new mode.
// Two old shares lose C$50; one later secondary purchase replaces one share.
fn execute(p: &mut PortfolioState, account: AccountId, bought: LotId) -> (u64, Point) {
    p.close_canadian_windows_before_turn(at(2026, 11, 1))
        .unwrap();
    p.close_canadian_windows_before_turn(at(2026, 12, 15))
        .unwrap();
    let valuation = p.accounting_valuation();
    let receipt = p
        .with_pooled_book(|p, book| {
            p.withdraw_pooled_for_consumption(
                account,
                Withdrawal {
                    amount: 98.,
                    priority: SleevePriority::ProRata,
                    at: at(2026, 12, 15),
                    valuation,
                    charitable_inkind: 0.,
                },
                book,
            )
        })
        .unwrap();
    let source = &receipt.equity.sells[0];
    assert_eq!(source.tax.ca_gain, -50.);
    assert_eq!(source.tax.us_gain, -98.);
    let id = source.acb_transaction.unwrap();
    p.close_canadian_windows_before_turn(at(2026, 12, 16))
        .unwrap();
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
    (id, p.pooled_book().unwrap().accounting_point().unwrap())
}

fn evidence(id: u64) -> Evidence {
    let (from, through) = tax::replacement_window::Window::STATUTORY
        .bounds(NaiveDate::from_ymd_opt(2026, 12, 15).unwrap())
        .unwrap();
    Evidence {
        transaction: id,
        observed_through: through,
        // Independently admitted complete synthetic household: no other
        // purchases, rights, affiliated holdings or statutory exceptions.
        purchases: Some(Purchases {
            from,
            through,
            units: Quantity::new(Decimal::ONE).into(),
        }),
        closing_ownership: Some(ClosingOwnership {
            at: through,
            units: Quantity::new(Decimal::from(19)).into(),
        }),
    }
}

fn treatment(account: AccountId, lot: LotId, effective: Point) -> BasisTreatment {
    BasisTreatment {
        destinations: vec![Destination {
            account,
            lot,
            effective,
            amount: Currency::from_f64(25.),
        }],
        ..BasisTreatment::none()
    }
}

// Explicit synthetic admission. Deliberately fail on the second sale to prove
// that a whole boundary, including the first sale's basis replay, rolls back.
struct BoundaryPolicy {
    identity: String,
    first: Option<Evidence>,
    treatment: BasisTreatment,
}
impl CanadianLossPolicy for BoundaryPolicy {
    fn identity(&self) -> &str {
        &self.identity
    }
    fn resolve(
        &self,
        book: &tax::ca::acb_book::Book,
        observation: &CanadianWindowObservation,
        _today: Date,
    ) -> Result<CanadianLossResolution, &'static str> {
        let Some(first) = &self.first else {
            return Ok(CanadianLossResolution::Unresolved(
                "synthetic_missing_evidence",
            ));
        };
        if observation.source_sale.acb_transaction != Some(first.transaction) {
            return Err("synthetic second-sale failure");
        }
        let assessment = tax::ca::superficial_loss::finalize::assess_evidence(book, first)?;
        assert!(
            matches!(assessment, Some(tax::ca::superficial_loss::Outcome::Assessed(ref a))
            if a.denied_nominal_cad.amount() == Decimal::from(25))
        );
        Ok(CanadianLossResolution::Ready(
            first.clone(),
            self.treatment.clone(),
            [
                "synthetic_timing_assumption",
                "synthetic_recipient_assumption",
            ]
            .into(),
        ))
    }
}

// Test instrumentation only: the result remains a deterministic read of the
// same book. Counts verify that one decision is consumed once by accounting.
struct CountingPolicy<P> {
    inner: P,
    calls: std::cell::Cell<usize>,
}
impl<P: CanadianLossPolicy> CanadianLossPolicy for CountingPolicy<P> {
    fn identity(&self) -> &str {
        self.inner.identity()
    }
    fn resolve(
        &self,
        book: &tax::ca::acb_book::Book,
        observation: &CanadianWindowObservation,
        today: Date,
    ) -> Result<CanadianLossResolution, &'static str> {
        self.calls.set(self.calls.get() + 1);
        self.inner.resolve(book, observation, today)
    }
}

#[test]
fn dated_acquisitions_feed_the_existing_finalizer_only_after_window_close() {
    use crate::opening_sales::history::{
        AcquisitionHistory,
        canadian_evidence::{DeclaredScope, WindowEvidence},
    };
    let (mut p, account, owner, bought) = initial();
    p.begin_canadian_window_finalization().unwrap();
    let (id, effective) = execute(&mut p, account, bought);
    let history = AcquisitionHistory::default();
    // Explicit complete synthetic scope, not inferred from the account list.
    let scope = DeclaredScope {
        source_member: owner,
        property: "A-property".into(),
        accounts: p
            .pooled_book()
            .unwrap()
            .tax_accounts()
            .map(|(id, _)| id)
            .collect(),
        from: at(2026, 11, 15),
        through: at(2027, 1, 14),
        source_sha256: "a".repeat(64),
    };
    for today in [at(2026, 12, 16), at(2027, 1, 14)] {
        p.close_canadian_windows_before_turn(today).unwrap();
        let before = p.pooled_book().unwrap().clone();
        assert!(matches!(
            history.canadian_window_evidence(&before, id, Some(&scope), today),
            Ok(WindowEvidence::Pending { closes_at }) if closes_at == at(2027, 1, 14)
        ));
        assert_eq!(p.pooled_book().unwrap(), &before);
    }
    p.close_canadian_windows_before_turn(at(2027, 1, 15))
        .unwrap();
    let WindowEvidence::Ready {
        evidence: derived, ..
    } = history
        .canadian_window_evidence(p.pooled_book().unwrap(), id, Some(&scope), at(2027, 1, 15))
        .unwrap()
    else {
        panic!("complete in-model history should be ready")
    };
    // Golden result was specified independently: one replacement share, 19
    // closing shares. No broker prefix is needed after the dated checkpoint.
    assert_eq!(derived, evidence(id));
    let outcome = p
        .finalize_canadian_loss(derived, |_| Ok(treatment(account, bought, effective)))
        .unwrap();
    let Outcome::Finalized {
        assessment: Some(assessment),
        ..
    } = outcome
    else {
        panic!("expected finalization")
    };
    assert_eq!(assessment.denied_nominal_cad, Currency::from_f64(25.));
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 0);
}

#[test]
fn automatic_finalization_requires_the_bound_policy_even_at_an_idle_boundary() {
    let (mut p, _, _, _) = initial();
    let today = at(2026, 11, 1);
    let mut policy = BoundaryPolicy {
        identity: "a".repeat(64),
        first: None,
        treatment: BasisTreatment::none(),
    };
    let unchanged = p.clone();
    assert_eq!(
        p.canadian_finalization_status().mode,
        CanadianFinalizationMode::LegacyMatcher
    );
    assert_eq!(
        p.finalize_closed_canadian_losses(today, Some(&policy)),
        Err("Canadian finalizer cannot run with the legacy matcher")
    );
    assert!(
        p.begin_canadian_finalization_from_opening(Some("not-a-digest"), today, &[], &[])
            .is_err()
    );
    assert_eq!(p, unchanged);
    p.begin_canadian_finalization_from_opening(Some(policy.identity()), today, &[], &[])
        .unwrap();
    let status = p.canadian_finalization_status();
    assert_eq!(status.mode, CanadianFinalizationMode::BoundWindowPolicy);
    assert_eq!(status.policy_sha256.as_deref(), Some(policy.identity()));
    let unchanged = p.clone();
    assert_eq!(
        p.finalize_closed_canadian_losses(today, None),
        Err("the bound Canadian finalization policy is missing")
    );
    policy.identity = "b".repeat(64);
    assert_eq!(
        p.finalize_closed_canadian_losses(today, Some(&policy)),
        Err("Canadian finalization policy differs from the admitted opening")
    );
    assert_eq!(p, unchanged);
    policy.identity = "a".repeat(64);
    assert!(
        p.finalize_closed_canadian_losses(today, Some(&policy))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p, unchanged);
}

#[test]
fn status_distinguishes_open_unresolved_and_finalized_sales_without_mutation() {
    let (mut p, account, _, bought) = initial();
    p.begin_canadian_window_finalization().unwrap();
    assert_eq!(
        p.canadian_finalization_status().mode,
        CanadianFinalizationMode::WindowEvidenceOnly
    );
    let (id, effective) = execute(&mut p, account, bought);
    let before = p.clone();
    let open = p.canadian_finalization_status();
    assert_eq!(open.open_sale_windows, 1);
    assert_eq!(open.closed_unresolved_sales, 0);
    assert_eq!(open.policy_sha256, None);
    assert_eq!(p.canadian_finalization_records().count(), 0);
    assert_eq!(p, before);
    p.close_canadian_windows_before_turn(at(2027, 1, 15))
        .unwrap();
    let closed = p.canadian_finalization_status();
    assert_eq!(closed.open_sale_windows, 0);
    assert_eq!(closed.closed_unresolved_sales, 1);
    assert_eq!(closed.unbound_opening_sales, 0);
    assert_eq!(p.canadian_finalization_records().count(), 0);
    let unresolved = p.clone();
    let queue = |state: &PortfolioState| {
        state
            .replacement_journal
            .canadian_finalization
            .as_ref()
            .unwrap()
            .closed
            .clone()
    };
    let original_queue = queue(&unresolved);
    assert!(Arc::ptr_eq(&queue(&p), &original_queue));
    // Retaining an already known observation need not even detach the queue.
    let observation = original_queue.get(&id).unwrap();
    p.replacement_journal
        .canadian_finalization
        .as_mut()
        .unwrap()
        .retain_closed(std::slice::from_ref(observation.as_ref()));
    assert!(Arc::ptr_eq(&queue(&p), &original_queue));
    p.finalize_canadian_loss(evidence(id), |_| Ok(treatment(account, bought, effective)))
        .unwrap();
    assert_eq!(p.canadian_finalization_status().closed_unresolved_sales, 0);
    // Successful accounting changes only this branch. The earlier snapshot's
    // evidence, pending status and tax book remain available for replay.
    assert!(!Arc::ptr_eq(&queue(&p), &original_queue));
    assert_eq!(
        unresolved
            .canadian_finalization_status()
            .closed_unresolved_sales,
        1
    );
    assert_eq!(unresolved.canadian_finalization_records().count(), 0);
    assert!(Arc::ptr_eq(
        queue(&unresolved).get(&id).unwrap(),
        observation
    ));
    let before = p.clone();
    let records = p.canadian_finalization_records().collect::<Vec<_>>();
    assert_eq!(records.len(), 1);
    assert_eq!(records[0].source.transaction, id);
    assert_eq!(records[0].source.at, at(2026, 12, 15));
    assert_eq!(records[0].source.gain, Currency::from_f64(-50.));
    assert_eq!(
        records[0].assessment.unwrap().denied_nominal_cad,
        Currency::from_f64(25.)
    );
    assert_eq!(
        records[0].treatment.destinations[0].amount,
        Currency::from_f64(25.)
    );
    assert!(serde_json::to_value(&records).unwrap().is_array());
    assert_eq!(p, before);
    assert!(
        serde_json::to_value(p.canadian_finalization_status())
            .unwrap()
            .get("tax_eligibility")
            .is_none()
    );
}

#[test]
fn automatic_boundary_rolls_back_all_sales_on_failure_and_stops_at_unknown_evidence() {
    let (mut p, account, _, bought) = initial();
    p.begin_canadian_finalization_from_opening(Some(&"a".repeat(64)), at(2026, 11, 1), &[], &[])
        .unwrap();
    let (id, effective) = execute(&mut p, account, bought);
    p.close_canadian_windows_before_turn(at(2026, 12, 17))
        .unwrap();
    let valuation = p.accounting_valuation();
    p.with_pooled_book(|p, book| {
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: 49.,
                priority: SleevePriority::ProRata,
                at: at(2026, 12, 17),
                valuation,
                charitable_inkind: 0.,
            },
            book,
        )
    })
    .unwrap();
    let today = at(2027, 1, 31);
    p.close_canadian_windows_before_turn(today).unwrap();
    assert!(p.pending_canadian_finalizations().count() >= 2);
    let unchanged = p.clone();
    let mut policy = BoundaryPolicy {
        identity: "a".repeat(64),
        first: Some(evidence(id)),
        treatment: treatment(account, bought, effective),
    };
    assert_eq!(
        p.finalize_closed_canadian_losses(today, Some(&policy)),
        Err("synthetic second-sale failure")
    );
    assert_eq!(p, unchanged);
    policy.first = None;
    assert!(
        p.finalize_closed_canadian_losses(today, Some(&policy))
            .unwrap()
            .is_empty()
    );
    assert_eq!(p, unchanged);
}

#[test]
fn native_finalization_replaces_legacy_ca_matching_and_preserves_us_cash_and_custody() {
    let (mut native, account, owner, bought) = initial();
    let mut legacy = native.clone();
    native.begin_canadian_window_finalization().unwrap();
    let (id, effective) = execute(&mut native, account, bought);
    execute(&mut legacy, account, bought);
    let native_reversals = native.take_acquisition_reversals();
    let legacy_reversals = legacy.take_acquisition_reversals();
    assert_eq!(
        native_reversals
            .iter()
            .map(|r| (r.facet, r.amount))
            .collect::<Vec<_>>(),
        vec![(TaxFacet::RealizedSTCGUS, 49.)]
    );
    assert!(
        legacy_reversals
            .iter()
            .any(|r| r.facet == TaxFacet::RealizedGainCA && r.amount == 25.)
    );
    assert_eq!(native.total_balance(), legacy.total_balance());
    assert_ne!(
        native
            .pooled_book()
            .unwrap()
            .basis_for_lot(account, bought)
            .unwrap(),
        legacy
            .pooled_book()
            .unwrap()
            .basis_for_lot(account, bought)
            .unwrap()
    );
    assert!(native.replacement_journal.has_owner_loss_window(owner));

    native
        .close_canadian_windows_before_turn(at(2027, 1, 15))
        .unwrap();
    assert_eq!(native.pending_canadian_finalizations().count(), 1);
    let accounts_before = native.accounts.clone();
    let value_before = native.total_balance();
    let resolve = |assessment: Option<&Assessment>| {
        assert_eq!(
            assessment.unwrap().denied_nominal_cad.amount(),
            Decimal::from(25)
        );
        Ok(treatment(account, bought, effective.clone()))
    };
    let Outcome::Finalized {
        assessment,
        raw_gain_corrections,
        income,
    } = native
        .finalize_canadian_loss(evidence(id), resolve)
        .unwrap()
    else {
        panic!("not finalized")
    };
    assert_eq!(
        assessment.unwrap().remaining_loss_nominal_cad.amount(),
        Decimal::from(25)
    );
    assert!(raw_gain_corrections.is_empty());
    assert_eq!(income.len(), 1);
    assert_eq!(income[0].transaction, id);
    let CashflowEvent::IncomeObserved {
        member,
        amount,
        at: date,
        facets,
        ..
    } = &income[0].event
    else {
        panic!("not tax evidence")
    };
    assert_eq!(
        (*member, amount.amount(), *date),
        (owner, Decimal::from(25), at(2026, 12, 15))
    );
    assert_eq!(facets.category, cashflow::CategoryFacet::TaxObservation);
    assert_eq!(
        facets.path_dependence,
        cashflow::PathDependenceFacet::Nominal
    );
    assert_eq!(facets.currency, cashflow::CurrencyFacet::Cad);
    assert_eq!(native.total_balance(), value_before);
    assert_eq!(native.accounts, accounts_before); // authoritative pooled cost changes, no cash/US mutation
    assert_eq!(
        native
            .pooled_book()
            .unwrap()
            .basis_for_lot(account, bought)
            .unwrap(),
        legacy
            .pooled_book()
            .unwrap()
            .basis_for_lot(account, bought)
            .unwrap()
    );
    assert_eq!(native.pending_canadian_finalizations().count(), 0);
    let done = native.clone();
    assert_eq!(
        native
            .finalize_canadian_loss(evidence(id), resolve)
            .unwrap(),
        Outcome::AlreadyFinalized
    );
    assert_eq!(native, done);
    // Existing US capacity can still hold the owner window until its normal
    // pruning; the Canadian completed record does not keep it open forever.
    native.replacement_journal.prune(at(2027, 1, 15));
    assert!(!native.replacement_journal.has_owner_loss_window(owner));
}

#[test]
fn automatic_corrections_keep_each_original_valuation_including_still_open_later_sales() {
    let (mut p, account, _, bought) = initial();
    p.begin_canadian_finalization_from_opening(Some(&"a".repeat(64)), at(2026, 11, 1), &[], &[])
        .unwrap();
    let (id, effective) = execute(&mut p, account, bought);
    let first_price = p.accounting_valuation();
    p.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(8, 1),
        Timestamp::from_date(at(2026, 12, 17)),
    )));
    p.close_canadian_windows_before_turn(at(2026, 12, 17))
        .unwrap();
    let later_price = p.accounting_valuation();
    p.with_pooled_book(|p, book| {
        p.withdraw_pooled_for_consumption(
            account,
            Withdrawal {
                amount: 49.,
                priority: SleevePriority::ProRata,
                at: at(2026, 12, 17),
                valuation: later_price,
                charitable_inkind: 0.,
            },
            book,
        )
    })
    .unwrap();
    let today = at(2027, 1, 15);
    p.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(6, 1),
        Timestamp::from_date(today),
    )));
    p.close_canadian_windows_before_turn(today).unwrap();
    assert_eq!(p.pending_canadian_finalizations().count(), 1); // Later window is still open.
    let policy = BoundaryPolicy {
        identity: "a".repeat(64),
        first: Some(evidence(id)),
        treatment: treatment(account, bought, effective),
    };
    let policy = CountingPolicy {
        inner: policy,
        calls: std::cell::Cell::new(0),
    };
    // Bad proposed cost still fails at the canonical accounting boundary and
    // leaves the entire native state untouched; a ready decision is no bypass.
    let mut bad = BoundaryPolicy {
        identity: policy.identity().to_owned(),
        first: policy.inner.first.clone(),
        treatment: policy.inner.treatment.clone(),
    };
    bad.treatment.destinations[0].amount = Currency::from_f64(24.);
    let before = p.clone();
    assert!(
        p.finalize_closed_canadian_losses(today, Some(&bad))
            .is_err()
    );
    assert_eq!(p, before);
    let corrections = p
        .finalize_closed_canadian_losses(today, Some(&policy))
        .unwrap();
    assert_eq!(policy.calls.get(), 1);
    assert!(corrections.len() >= 2); // Denial plus the later sale's revised raw gain.
    let mut seen = std::collections::BTreeSet::new();
    for correction in corrections {
        let CashflowEvent::IncomeObserved { at: date, .. } = correction.event else {
            panic!("tax correction")
        };
        let expected = if date == at(2026, 12, 15) {
            first_price
        } else {
            assert_eq!(date, at(2026, 12, 17));
            later_price
        };
        assert_eq!(correction.valuation, expected);
        assert_ne!(correction.valuation, p.accounting_valuation());
        seen.insert(date);
    }
    assert_eq!(seen.len(), 2);
    assert!(
        p.finalize_closed_canadian_losses(today, Some(&policy))
            .unwrap()
            .is_empty()
    );
    assert_eq!(policy.calls.get(), 1);
}

#[test]
fn native_adapter_rejects_late_mode_switch_future_facts_and_bad_treatment_atomically() {
    let (initial, account, owner, bought) = initial();
    let mut legacy = initial.clone();
    execute(&mut legacy, account, bought);
    let old = legacy.clone();
    assert!(legacy.begin_canadian_window_finalization().is_err());
    assert_eq!(legacy, old);

    let mut p = initial;
    p.begin_canadian_window_finalization().unwrap();
    let (id, effective) = execute(&mut p, account, bought);
    let before = p.clone();
    assert!(
        p.finalize_canadian_loss(evidence(id), |_| panic!("window still open"))
            .is_err()
    );
    assert_eq!(p, before);
    p.close_canadian_windows_before_turn(at(2027, 1, 15))
        .unwrap();
    let before = p.clone();
    let mut future = evidence(id);
    future.observed_through = NaiveDate::from_ymd_opt(2027, 1, 15).unwrap();
    assert!(
        p.finalize_canadian_loss(future, |_| panic!("future facts"))
            .is_err()
    );
    let mut unknown = evidence(id);
    unknown.transaction += 100;
    assert!(
        p.finalize_canadian_loss(unknown, |_| panic!("unbound sale"))
            .is_err()
    );
    assert!(
        p.finalize_canadian_loss(evidence(id), |_| {
            let mut bad = treatment(account, bought, effective.clone());
            bad.destinations[0].amount = Currency::from_f64(24.);
            Ok(bad)
        })
        .is_err()
    );
    assert_eq!(p, before);
    assert!(p.replacement_journal.has_owner_loss_window(owner));
    let mut missing = evidence(id);
    missing.purchases = None;
    assert!(matches!(
        p.finalize_canadian_loss(missing, |_| panic!("missing facts"))
            .unwrap(),
        Outcome::Unresolved(_)
    ));
    assert_eq!(p, before);
}

#[test]
fn opening_loss_cannot_be_silently_skipped_by_finalizing_later_native_sales() {
    let (mut p, account, owner, bought) = initial();
    p.begin_canadian_window_finalization().unwrap();
    let valuation = p.accounting_valuation();
    // An actual funded sale before the runner's audit checkpoint has no
    // operation ID. Retain its unresolved status rather than inventing one.
    let opening = p
        .with_pooled_book(|p, book| {
            p.withdraw_pooled_for_consumption(
                account,
                Withdrawal {
                    amount: 49.,
                    priority: SleevePriority::ProRata,
                    at: at(2026, 10, 31),
                    valuation,
                    charitable_inkind: 0.,
                },
                book,
            )
        })
        .unwrap();
    assert!(opening.equity.sells[0].acb_transaction.is_none());
    let (id, _) = execute(&mut p, account, bought);
    p.close_canadian_windows_before_turn(at(2027, 1, 15))
        .unwrap();
    assert_eq!(p.pending_canadian_finalizations().count(), 2);
    let status = p.canadian_finalization_status();
    assert_eq!(status.closed_unresolved_sales, 1);
    assert_eq!(status.unbound_opening_sales, 1);
    let before = p.clone();
    assert_eq!(
        p.finalize_canadian_loss(evidence(id), |_| panic!("unbound prior loss")),
        Err("an opening loss has no bound accounting history")
    );
    assert_eq!(p, before);
    p.replacement_journal.prune(at(2027, 1, 15));
    assert!(p.replacement_journal.has_owner_loss_window(owner));
}
