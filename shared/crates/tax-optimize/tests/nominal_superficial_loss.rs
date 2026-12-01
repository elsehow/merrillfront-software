//! Window-close corrections enter the existing annual assembler; no new tax
//! computation, household inputs or simulation futures are used here.
use cashflow::{CashflowEvent, accounting::AccountingValuation};
use chrono::NaiveDate;
use domain::{
    currency::Currency,
    id::{EventId, MemberId},
    quantity::Quantity,
    time::{Date, Timestamp},
};
use events::{Actor, EventLog, SystemActor};
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::superficial_loss::{ClosingOwnership, Outcome, Purchases, Request, assess};
use tax_optimize::nominal_cache::NominalSettlementCache;

fn restored_cache(cache: &NominalSettlementCache, log: &EventLog) -> NominalSettlementCache {
    let bytes = serde_json::to_vec(&cache.archive().unwrap()).unwrap();
    let archive: tax_optimize::nominal_cache::archive::Archive =
        serde_json::from_slice(&bytes).unwrap();
    let result = archive.restore(log).unwrap();
    assert_eq!(
        serde_json::to_vec(&result.archive().unwrap()).unwrap(),
        bytes
    );
    result
}

fn assessment() -> tax::ca::superficial_loss::Assessment {
    let date = NaiveDate::from_ymd_opt(2026, 12, 15).unwrap();
    let (from, through) = tax::replacement_window::Window::STATUTORY
        .bounds(date)
        .unwrap();
    let Outcome::Assessed(a) = assess(Request {
        disposed_at: date,
        disposed_units: Quantity::new(Decimal::from(50)),
        loss_nominal_cad: Currency::new(Decimal::from(1_000)),
        observed_through: through,
        purchases: Some(Purchases {
            from,
            through,
            units: Quantity::new(Decimal::from(20)).into(),
        }),
        closing_ownership: Some(ClosingOwnership {
            at: through,
            units: Quantity::new(Decimal::from(20)).into(),
        }),
    })
    .unwrap() else {
        panic!("expected a completed assessment")
    };
    a
}

fn append(log: &mut EventLog, event: &CashflowEvent, recorded: Date) {
    // The source transaction uses a non-unit price level. Corrections are
    // nominal and must not be multiplied by this index or by January prices.
    let valuation = AccountingValuation::new(Decimal::new(24, 1), Decimal::new(7, 1)).unwrap();
    let stamp = Timestamp::from_date(recorded);
    log.append(cashflow::codec::encode_accounted(
        event,
        valuation,
        EventId::new(),
        stamp,
        stamp,
        Actor::System(SystemActor::InitialPlanIngest),
    ))
    .unwrap();
}

#[test]
fn january_window_close_changes_the_original_year_only_without_creating_us_income() {
    let owner = MemberId::new();
    let other = MemberId::new();
    let adjustment = assessment().income_adjustment(owner).unwrap();
    let mut sale = adjustment.clone();
    if let CashflowEvent::IncomeObserved { id, amount, .. } = &mut sale {
        *id = "original_loss".into();
        *amount = Currency::new(Decimal::from(-1_000));
    }
    let mut log = EventLog::in_memory();
    append(&mut log, &sale, Date::from_ymd(2026, 12, 15).unwrap());
    let members = BTreeSet::from([owner, other]);
    let mut cache = NominalSettlementCache::new_recording(members.clone());
    cache.advance(&log, &BTreeMap::new()).unwrap();
    cache = restored_cache(&cache, &log);
    let gains = |cache: &NominalSettlementCache, year| {
        cache.recorded_year(year).1[&owner]
            .as_nominal()
            .line(tax::lines::CA_T1_LINE_12700)
            .amount()
    };
    assert_eq!(gains(&cache, 2026), Decimal::from(-1_000));
    append(&mut log, &adjustment, Date::from_ymd(2027, 1, 15).unwrap());
    cache.advance(&log, &BTreeMap::new()).unwrap();
    cache = restored_cache(&cache, &log);
    cache.advance(&log, &BTreeMap::new()).unwrap();
    cache = restored_cache(&cache, &log);
    assert_eq!(gains(&cache, 2026), Decimal::from(-600));
    assert_eq!(gains(&cache, 2027), Decimal::ZERO);
    assert_eq!(
        cache.recorded_year(2026).1[&other]
            .as_nominal()
            .line(tax::lines::CA_T1_LINE_12700)
            .amount(),
        Decimal::ZERO
    );
    assert!(
        cache
            .recorded_year(2026)
            .0
            .as_nominal()
            .line_items
            .values()
            .all(|v| v.amount() == Decimal::ZERO)
    );

    let cutoff = Date::from_ymd(2027, 1, 15).unwrap();
    let actual = cache
        .settle_year(&log, 2026, cutoff, &BTreeMap::new())
        .unwrap();
    let mut replay = NominalSettlementCache::new(members.clone());
    let replayed = replay
        .settle_year(&log, 2026, cutoff, &BTreeMap::new())
        .unwrap();
    // Compare with a source loss already stated net of the denied portion.
    let mut control = EventLog::in_memory();
    if let CashflowEvent::IncomeObserved { amount, .. } = &mut sale {
        *amount = Currency::new(Decimal::from(-600));
    }
    append(&mut control, &sale, Date::from_ymd(2026, 12, 15).unwrap());
    let mut direct = NominalSettlementCache::new(members);
    let expected = direct
        .settle_year(&control, 2026, cutoff, &BTreeMap::new())
        .unwrap();
    for candidate in [&actual, &replayed, &expected] {
        assert_eq!(
            actual.0.as_nominal().line_items,
            candidate.0.as_nominal().line_items
        );
        for member in [owner, other] {
            assert_eq!(
                actual.1[&member].as_nominal().line_items,
                candidate.1[&member].as_nominal().line_items
            );
        }
        let mut ledger = tax_optimize::threader::NominalYearThreader::new(
            BTreeMap::new(),
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
        );
        ledger
            .settle(
                &candidate.0,
                &candidate.1,
                &BTreeSet::new(),
                tax::us::federal::FilingStatus::MarriedJoint,
                tax::fx::pinned_cad_usd(),
                tax::numeraire::PriceLevel::BASE,
            )
            .unwrap();
        let (banks, us_carry) = ledger.loss_state();
        // The remaining $600 capital loss yields a $300 allowable-loss bank;
        // the original $1,000 and the later $400 correction are not separate
        // years' carryforwards. Other household members receive no loss bank.
        assert_eq!(banks[&owner].balance().amount(), Decimal::from(300));
        assert_eq!(
            banks
                .get(&other)
                .map_or(Decimal::ZERO, |b| b.balance().amount()),
            Decimal::ZERO
        );
        assert_eq!(
            us_carry,
            tax::us::loss_carryover::UsCapitalLossCarryover::zero()
        );
    }
}

#[test]
fn actual_finalization_corrects_intervening_sale_and_the_existing_original_year_assembler() {
    use domain::{
        AccountType,
        currency::CurrencyFacet,
        id::{AccountId, LotId},
        symbol::Symbol,
        tax_attribution::TaxAttribution,
    };
    use portfolio::{Account, AccountHoldings, Holdings, Lot, LotBasis};
    use tax::ca::{
        acb_book::{Book, PropertyBinding, audit::Point},
        superficial_loss::finalize::{
            BasisTreatment, Destination, Evidence, Ledger, Outcome as Finalized,
        },
    };
    let owner = MemberId::new();
    let account = AccountId::new();
    let original = LotId::new();
    let fresh = LotId::new();
    let date = |y, m, d| Date::from_ymd(y, m, d).unwrap();
    let opened = date(2026, 1, 1);
    let accounts = BTreeMap::from([(
        account,
        Account {
            id: account,
            legal_owners: [owner].into(),
            tax_attribution: TaxAttribution::SoleOwner(owner),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: opened,
            closed_at: None,
            currency: CurrencyFacet::Cad,
        },
    )]);
    let holdings = Holdings {
        per_account: BTreeMap::from([(
            account,
            AccountHoldings {
                balance: Currency::from_f64(500.),
                lots: vec![Lot {
                    id: original,
                    symbol: Symbol::new("A"),
                    quantity: Quantity::new(Decimal::from(50)),
                    basis: LotBasis {
                        us_per_unit: Currency::from_f64(10.),
                        ca_per_unit: Currency::from_f64(10.),
                    },
                    market_unit_price: Currency::from_f64(10.),
                    acquired_at: opened,
                    purchased_at: Some(opened),
                }],
            },
        )]),
    };
    let binding = PropertyBinding {
        account,
        lot: original,
        property: "declared-A".into(),
        shares_per_native_unit: Decimal::ONE,
    };
    let mut book =
        Book::from_holdings(&accounts, &holdings, std::slice::from_ref(&binding)).unwrap();
    book.begin_accounting_date(date(2026, 12, 10)).unwrap();
    book.acquire(
        PropertyBinding {
            lot: fresh,
            ..binding
        },
        Symbol::new("A"),
        Decimal::from(50),
        Currency::from_f64(500.),
    )
    .unwrap();
    let mut log = EventLog::in_memory();
    let mut source_ids = vec![];
    for (day, lot, quantity, proceeds) in [(15, original, 20, 160.), (20, fresh, 10, 100.)] {
        let at = date(2026, 12, day);
        book.begin_accounting_date(at).unwrap();
        let sale = book
            .dispose(
                account,
                lot,
                Decimal::from(quantity),
                Currency::from_f64(proceeds),
            )
            .unwrap();
        let Point::After(id) = book.accounting_point().unwrap() else {
            panic!("sale")
        };
        source_ids.push(id);
        let mut original_income = assessment().income_adjustment(owner).unwrap();
        let CashflowEvent::IncomeObserved {
            id,
            amount,
            at: source_date,
            ..
        } = &mut original_income
        else {
            unreachable!()
        };
        *id = format!("original-{day}").into();
        *amount = Currency::new(sale.gain.amount());
        *source_date = at;
        append(&mut log, &original_income, at);
    }
    let members = BTreeSet::from([owner]);
    let mut cache = NominalSettlementCache::new_recording(members.clone());
    let before = cache
        .settle_year(&log, 2026, date(2027, 1, 1), &BTreeMap::new())
        .unwrap();
    assert_eq!(
        before.1[&owner]
            .as_nominal()
            .line(tax::lines::CA_T1_LINE_12700)
            .amount(),
        Decimal::from(-40)
    );
    let mut ledger = Ledger::default();
    book.begin_accounting_date(date(2027, 1, 20)).unwrap();
    let mut corrections = 0;
    for (index, transaction) in source_ids.into_iter().enumerate() {
        let source = book.recorded_sale(transaction).unwrap();
        let disposed =
            NaiveDate::from_ymd_opt(source.at.year(), source.at.month(), source.at.day()).unwrap();
        let (from, through) = tax::replacement_window::Window::STATUTORY
            .bounds(disposed)
            .unwrap();
        let evidence = Evidence {
            transaction,
            observed_through: NaiveDate::from_ymd_opt(2027, 1, 20).unwrap(),
            purchases: Some(Purchases {
                from,
                through,
                units: Quantity::new(Decimal::from(50)).into(),
            }),
            closing_ownership: Some(ClosingOwnership {
                at: through,
                units: Quantity::new(Decimal::from(70)).into(),
            }),
        };
        let amount = if index == 0 { 40. } else { 5. };
        let treatment = BasisTreatment {
            destinations: vec![Destination {
                account,
                lot: fresh,
                effective: Point::After(transaction),
                amount: Currency::from_f64(amount),
            }],
            ..BasisTreatment::none()
        };
        let outcome = ledger
            .finalize(&mut book, evidence.clone(), |a| {
                assert_eq!(a.unwrap().denied_nominal_cad, Currency::from_f64(amount));
                Ok(treatment.clone())
            })
            .unwrap();
        let Finalized::Finalized { income, .. } = outcome else {
            panic!("closed")
        };
        for event in income {
            let source = book.recorded_sale(event.transaction).unwrap();
            assert!(
                matches!(&event.event, CashflowEvent::IncomeObserved { at, member, .. }
                if *at == source.at && *member == source.member)
            );
            append(&mut log, &event.event, date(2027, 1, 20));
            corrections += 1;
        }
        assert_eq!(
            ledger
                .finalize(&mut book, evidence, |_| Ok(treatment))
                .unwrap(),
            Finalized::AlreadyFinalized
        );
    }
    assert_eq!(corrections, 3); // +40 denial, -5 revised raw gain, +5 later denial.
    cache.advance(&log, &BTreeMap::new()).unwrap();
    cache = restored_cache(&cache, &log);
    let final_year = cache
        .settle_year(&log, 2026, date(2027, 1, 20), &BTreeMap::new())
        .unwrap();
    let mut replay = NominalSettlementCache::new(members);
    let replayed = replay
        .settle_year(&log, 2026, date(2027, 1, 20), &BTreeMap::new())
        .unwrap();
    for candidate in [&final_year, &replayed] {
        assert_eq!(
            candidate.1[&owner]
                .as_nominal()
                .line(tax::lines::CA_T1_LINE_12700)
                .amount(),
            Decimal::ZERO
        );
        assert!(
            candidate
                .0
                .as_nominal()
                .line_items
                .values()
                .all(|v| v.amount().is_zero())
        );
        let mut threader = tax_optimize::threader::NominalYearThreader::new(
            BTreeMap::new(),
            tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
        );
        threader
            .settle(
                &candidate.0,
                &candidate.1,
                &BTreeSet::new(),
                tax::us::federal::FilingStatus::MarriedJoint,
                tax::fx::pinned_cad_usd(),
                tax::numeraire::PriceLevel::BASE,
            )
            .unwrap();
        assert!(
            threader
                .loss_state()
                .0
                .values()
                .all(|bank| bank.balance().amount().is_zero())
        );
    }
    assert_eq!(
        cache.recorded_year(2027).1[&owner]
            .as_nominal()
            .line(tax::lines::CA_T1_LINE_12700)
            .amount(),
        Decimal::ZERO
    );
}
