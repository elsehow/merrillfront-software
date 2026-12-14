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
        // One purchase of 20 shares, all held at the close.
        acquisitions: Some(vec![tax::ca::superficial_loss::Acquired {
            acquisition: tax::ca::superficial_loss::AcquisitionId::Transaction { id: 1 },
            at: from,
            units: Quantity::new(Decimal::from(20)),
            held: Quantity::new(Decimal::from(20)),
        }]),
        used: Default::default(),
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
        )
        .with_household(tax::engine::Household::born_on(
            &[owner, other],
            Date::from_ymd(1966, 1, 1).unwrap(),
        ));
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
