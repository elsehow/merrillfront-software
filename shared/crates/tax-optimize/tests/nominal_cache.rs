//! Synthetic annual-assembly cases; no household or reserved futures.
use cashflow::{
    CurrencyFacet, SocialInsuranceFacet, YearMonth,
    accounting::AccountingValuation,
    event::CashflowEvent,
    facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet},
};
use domain::{
    currency::{Currency, USD},
    id::{EventId, MemberId, RecurringId},
    time::{Date, Timestamp},
};
use events::{Actor, EventLog, SystemActor};
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::{
    lines,
    numeraire::PriceLevel,
    us::{federal::FilingStatus, loss_carryover::UsCapitalLossCarryover},
};
use tax_optimize::{
    nominal_cache::{IncomeValuations, NominalCacheError, NominalSettlementCache},
    threader::NominalYearThreader,
};

#[path = "nominal_cache/archive.rs"]
mod archive;

fn date(month: u32) -> Date {
    Date::from_ymd(2027, month, 1).unwrap()
}
fn end() -> Date {
    Date::from_ymd(2027, 12, 31).unwrap()
}
fn member() -> MemberId {
    MemberId::from_path_local(0, 0)
}
fn value(price: i64, fx: i64) -> AccountingValuation {
    AccountingValuation::new(Decimal::from(price), Decimal::new(fx, 1)).unwrap()
}
fn facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::EmploymentSalary,
        social_insurance: SocialInsuranceFacet::None,
        currency: CurrencyFacet::Usd,
    }
}
fn income(id: &str, month: u32, planned: bool) -> CashflowEvent {
    if planned {
        CashflowEvent::IncomePlanned {
            id: id.into(),
            category: "income".into(),
            member: member(),
            amount: Currency::<USD>::new(Decimal::from(100)),
            planned_for: date(month),
            facets: facets(),
        }
    } else {
        CashflowEvent::IncomeObserved {
            id: id.into(),
            category: "income".into(),
            member: member(),
            amount: Currency::<USD>::new(Decimal::from(100)),
            at: date(month),
            facets: facets(),
        }
    }
}
/// The member, 60 at the end of 2027.
fn household() -> tax::engine::Household {
    tax::engine::Household::born_on(&[member()], Date::from_ymd(1967, 1, 1).unwrap())
}
fn append(log: &mut EventLog, event: &CashflowEvent, valuation: Option<AccountingValuation>) {
    let at = Timestamp::from_date(date(1));
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let env = match valuation {
        Some(v) => cashflow::codec::encode_accounted(event, v, EventId::new(), at, at, actor),
        None => cashflow::codec::encode(event, EventId::new(), at, at, actor),
    };
    log.append(env).unwrap();
}
fn prices(entries: &[(u32, i64, i64)]) -> IncomeValuations {
    entries
        .iter()
        .map(|(m, p, f)| {
            (
                YearMonth::from_date(date(*m)),
                cashflow::accounting::CashflowValuation::common_usd(value(*p, *f)),
            )
        })
        .collect()
}
fn totals(cache: &NominalSettlementCache) -> (Decimal, Decimal) {
    let (us, ca) = cache.recorded_year(2027);
    (
        us.as_nominal()
            .line_items
            .get(lines::US_1040_LINE_1A)
            .map_or(Decimal::ZERO, |x| x.amount()),
        ca.get(&member())
            .and_then(|r| r.as_nominal().line_items.get(lines::CA_T1_LINE_10100))
            .map_or(Decimal::ZERO, |x| x.amount()),
    )
}

#[test]
fn source_receipts_keep_entry_prices_and_feed_the_shared_settlement() {
    let mut log = EventLog::in_memory();
    for (id, price, fx) in [("first", 2, 5), ("later", 3, 10)] {
        let mut event = income(id, 1, false);
        if let CashflowEvent::IncomeObserved { facets, .. } = &mut event {
            facets.category = CategoryFacet::TaxObservation;
        }
        append(&mut log, &event, Some(value(price, fx)));
    }
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    let (us, ca) = cache
        .settle_year(&log, 2027, end(), &BTreeMap::new())
        .unwrap();
    assert_eq!(totals(&cache), (Decimal::from(500), Decimal::from(700)));
    let mut threader = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
        .with_household(household());
    let result = threader
        .settle(
            &us,
            &ca,
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::pinned_cad_usd(),
            PriceLevel::BASE,
        )
        .unwrap();
    let ca_plain = ca
        .into_iter()
        .map(|(m, r)| (m, r.as_nominal().clone()))
        .collect();
    let reference = tax_optimize::settle_year(
        &household(),
        us.as_nominal(),
        &ca_plain,
        BTreeMap::new(),
        UsCapitalLossCarryover::zero(),
    )
    .unwrap();
    assert_eq!(result.as_nominal(), &reference.settlement);
}

#[test]
fn missing_recorded_price_retries_without_posting_a_prefix() {
    let mut log = EventLog::in_memory();
    append(&mut log, &income("jan", 1, false), None);
    append(&mut log, &income("feb", 2, false), None);
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    assert!(matches!(
        cache.advance(&log, &prices(&[(1, 2, 5)])),
        Err(NominalCacheError::MissingIncomeValuation(_))
    ));
    assert_eq!(totals(&cache), (Decimal::ZERO, Decimal::ZERO));
    let p = prices(&[(1, 2, 5), (2, 3, 10)]);
    cache.advance(&log, &p).unwrap();
    cache.advance(&log, &p).unwrap();
    assert_eq!(totals(&cache), (Decimal::from(500), Decimal::from(700)));
}

#[test]
fn rejected_batch_cannot_change_recurring_income_or_death_state() {
    let mut prefix = EventLog::in_memory();
    let stream = RecurringId::new();
    append(
        &mut prefix,
        &CashflowEvent::RecurringIncomeStarted {
            id: stream,
            category: "salary".into(),
            member: member(),
            amount_per_period: Currency::new(Decimal::from(100)),
            period: cashflow::Period::Monthly,
            start: date(1),
            end: None,
            facets: facets(),
        },
        None,
    );
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    cache.advance(&prefix, &BTreeMap::new()).unwrap();
    let mut changed = EventLog::in_memory();
    for event in prefix.iter() {
        changed.append(event.clone()).unwrap();
    }
    append(
        &mut changed,
        &CashflowEvent::RecurringIncomeModified {
            id: stream,
            change: cashflow::event::RecurringChange::AmountSet(Currency::new(Decimal::from(200))),
            at: date(2),
        },
        None,
    );
    let at = Timestamp::from_date(date(3));
    changed
        .append(plan::codec::household::encode(
            &plan::HouseholdEvent::MemberDeceased {
                household: domain::id::HouseholdId::new(),
                member: member(),
                wealth_at_death: Currency::zero(),
            },
            EventId::new(),
            at,
            at,
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
    append(&mut changed, &income("unpriced", 4, false), None);
    assert!(matches!(
        cache.advance(&changed, &BTreeMap::new()),
        Err(NominalCacheError::MissingIncomeValuation(_))
    ));
    let valuation = prices(&(1..=12).map(|m| (m, 1, 10)).collect::<Vec<_>>());
    let mut retained = cache.clone();
    retained
        .settle_year(&prefix, 2027, end(), &valuation)
        .unwrap();
    assert_eq!(
        totals(&retained),
        (Decimal::from(1200), Decimal::from(1200))
    );

    cache.advance(&changed, &valuation).unwrap();
    cache.advance(&changed, &valuation).unwrap();
    cache
        .settle_year(&changed, 2027, end(), &valuation)
        .unwrap();
    let mut control = NominalSettlementCache::new(BTreeSet::new());
    control
        .settle_year(&changed, 2027, end(), &valuation)
        .unwrap();
    assert_eq!(totals(&cache), totals(&control));
    assert!(totals(&cache).0 < Decimal::from(1200));
}

#[test]
fn unpriced_accounting_fact_cannot_borrow_a_monthly_price() {
    let mut log = EventLog::in_memory();
    let mut event = income("sale", 1, false);
    if let CashflowEvent::IncomeObserved { facets, .. } = &mut event {
        facets.category = CategoryFacet::TaxObservation;
    }
    append(&mut log, &event, None);
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    assert!(matches!(
        cache.advance(&log, &prices(&[(1, 2, 5)])),
        Err(NominalCacheError::MissingSourceValuation(_))
    ));
}

#[test]
fn scheduled_real_and_nominal_income_wait_for_occurrence_and_retry_once() {
    let mut log = EventLog::in_memory();
    append(&mut log, &income("bonus", 2, true), None);
    append(
        &mut log,
        &CashflowEvent::RecurringIncomeStarted {
            id: RecurringId::new(),
            category: "income".into(),
            member: member(),
            amount_per_period: Currency::new(Decimal::from(100)),
            period: cashflow::Period::Monthly,
            start: date(1),
            end: Some(date(2)),
            facets: FacetBag {
                path_dependence: PathDependenceFacet::Nominal,
                ..facets()
            },
        },
        None,
    );
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    cache.advance(&log, &BTreeMap::new()).unwrap();
    assert_eq!(totals(&cache), (Decimal::ZERO, Decimal::ZERO));
    assert!(
        cache
            .settle_year(&log, 2027, end(), &prices(&[(1, 2, 5)]))
            .is_err()
    );
    assert_eq!(totals(&cache), (Decimal::ZERO, Decimal::ZERO));
    let p = prices(&[(1, 2, 5), (2, 3, 10)]);
    cache.settle_year(&log, 2027, end(), &p).unwrap();
    let once = totals(&cache);
    assert_eq!(once, (Decimal::from(500), Decimal::from(600)));
    cache.settle_year(&log, 2027, end(), &p).unwrap();
    assert_eq!(totals(&cache), once);
}

#[test]
fn forecast_replacement_preserves_actuals_and_does_not_mutate_live_cache() {
    let mut log = EventLog::in_memory();
    append(&mut log, &income("actual", 1, false), None);
    append(&mut log, &income("old future", 6, true), None);
    let mut live = NominalSettlementCache::new(BTreeSet::new());
    live.advance(&log, &prices(&[(1, 2, 5)])).unwrap();
    let mut forecast = live.clone();
    let mut replacement = EventLog::in_memory();
    append(&mut replacement, &income("new future", 7, true), None);
    for _ in 0..2 {
        forecast
            .replace_forecast_streams(&log, &replacement, date(3))
            .unwrap();
    }
    forecast
        .settle_year(&log, 2027, end(), &prices(&[(7, 3, 10)]))
        .unwrap();
    assert_eq!(totals(&forecast), (Decimal::from(500), Decimal::from(700)));
    assert_eq!(totals(&live), (Decimal::from(200), Decimal::from(400)));
    live.settle_year(&log, 2027, end(), &prices(&[(6, 4, 10)]))
        .unwrap();
    assert_eq!(totals(&live), (Decimal::from(600), Decimal::from(800)));
    assert!(matches!(
        forecast.replace_forecast_streams(&log, &replacement, date(3)),
        Err(NominalCacheError::AssembledForecast)
    ));
}

#[test]
fn changing_an_assembled_cutoff_or_going_backwards_fails() {
    let log = EventLog::in_memory();
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    cache
        .settle_year(&log, 2027, date(6), &BTreeMap::new())
        .unwrap();
    for (year, cutoff) in [(2027, end()), (2026, date(6))] {
        assert!(matches!(
            cache.settle_year(&log, year, cutoff, &BTreeMap::new()),
            Err(NominalCacheError::InvalidAssemblyOrder)
        ));
    }
}

#[test]
fn nominal_opening_records_are_not_reinflated_and_payment_only_members_remain() {
    let bank = MemberId::from_path_local(0, 1);
    let paid = MemberId::from_path_local(0, 2);
    let mut log = EventLog::in_memory();
    append(
        &mut log,
        &CashflowEvent::TaxYearOpening {
            as_of: date(1),
            income: vec![cashflow::event::OpeningTaxIncome {
                member: member(),
                usd: Currency::new(Decimal::from(100)),
                cad: Currency::new(Decimal::from(150)),
                facets: facets(),
            }],
            provenance: "synthetic".into(),
            tax_paid_usd: Currency::new(Decimal::from(10)),
            tax_paid_cad: BTreeMap::from([(paid, Currency::new(Decimal::from(20)))]),
        },
        None,
    );
    let mut cache = NominalSettlementCache::new(BTreeSet::from([bank]));
    let (us, ca) = cache
        .settle_year(&log, 2027, end(), &prices(&[(1, 4, 5)]))
        .unwrap();
    assert_eq!(totals(&cache), (Decimal::from(100), Decimal::from(150)));
    assert_eq!(us.as_nominal().opening_tax_paid.amount(), Decimal::from(10));
    assert_eq!(
        ca[&paid].as_nominal().opening_tax_paid.amount(),
        Decimal::from(20)
    );
    assert!(ca[&bank].as_nominal().line_items.is_empty());
}

#[test]
fn bounded_recurring_stream_does_not_escape_a_terminal_cutoff() {
    let mut log = EventLog::in_memory();
    append(
        &mut log,
        &CashflowEvent::RecurringIncomeStarted {
            id: RecurringId::new(),
            category: "income".into(),
            member: member(),
            amount_per_period: Currency::new(Decimal::from(100)),
            period: cashflow::Period::Monthly,
            start: date(1),
            end: Some(date(12)),
            facets: facets(),
        },
        None,
    );
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    cache
        .settle_year(&log, 2027, date(2), &prices(&[(1, 2, 5), (2, 3, 10)]))
        .unwrap();
    assert_eq!(totals(&cache), (Decimal::from(500), Decimal::from(700)));
}

#[test]
fn malformed_forecast_is_rejected_before_replacing_streams() {
    let mut log = EventLog::in_memory();
    append(&mut log, &income("keep", 6, true), None);
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    cache.advance(&log, &BTreeMap::new()).unwrap();
    let at = Timestamp::from_date(date(1));
    let mut env = cashflow::codec::encode(
        &income("broken", 7, true),
        EventId::new(),
        at,
        at,
        Actor::System(SystemActor::InitialPlanIngest),
    );
    env.schema_version = 999;
    let mut bad = EventLog::in_memory();
    bad.append(env).unwrap();
    assert!(matches!(
        cache.replace_forecast_streams(&log, &bad, date(3)),
        Err(NominalCacheError::InvalidObservation(_))
    ));
    cache
        .settle_year(&log, 2027, end(), &prices(&[(6, 2, 5)]))
        .unwrap();
    assert_eq!(totals(&cache), (Decimal::from(200), Decimal::from(400)));
    let mut fresh = NominalSettlementCache::new(BTreeSet::new());
    assert!(matches!(
        fresh.advance(&bad, &BTreeMap::new()),
        Err(NominalCacheError::InvalidObservation(_))
    ));
}

#[test]
fn failed_scheduled_assembly_retains_actuals_once_and_can_retry() {
    let mut log = EventLog::in_memory();
    append(&mut log, &income("actual", 1, false), None);
    append(&mut log, &income("planned", 2, true), None);
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    assert!(
        cache
            .settle_year(&log, 2027, end(), &prices(&[(1, 2, 5)]))
            .is_err()
    );
    assert_eq!(totals(&cache), (Decimal::from(200), Decimal::from(400)));
    cache
        .settle_year(&log, 2027, end(), &prices(&[(2, 3, 10)]))
        .unwrap();
    assert_eq!(totals(&cache), (Decimal::from(500), Decimal::from(700)));
}

#[test]
fn late_schedule_change_cannot_silently_leave_an_assembled_year_incomplete() {
    let mut log = EventLog::in_memory();
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    cache
        .settle_year(&log, 2027, end(), &BTreeMap::new())
        .unwrap();
    append(&mut log, &income("late plan", 6, true), None);
    assert!(matches!(
        cache.settle_year(&log, 2027, end(), &prices(&[(6, 2, 5)])),
        Err(NominalCacheError::HistoricalScheduleChanged)
    ));
    assert_eq!(totals(&cache), (Decimal::ZERO, Decimal::ZERO));
}

#[test]
fn cad_nominal_contract_and_real_salary_use_occurrence_fx_once() {
    let mut log = EventLog::in_memory();
    for (id, dependence) in [
        ("real CAD salary", PathDependenceFacet::Independent),
        ("nominal CAD contract", PathDependenceFacet::Nominal),
    ] {
        let mut event = income(id, 1, true);
        if let CashflowEvent::IncomePlanned { facets, .. } = &mut event {
            facets.currency = CurrencyFacet::Cad;
            facets.path_dependence = dependence;
        }
        append(&mut log, &event, None);
    }
    let mut cache = NominalSettlementCache::new(BTreeSet::new());
    cache
        .settle_year(&log, 2027, end(), &prices(&[(1, 2, 5)]))
        .unwrap();
    assert_eq!(totals(&cache), (Decimal::from(150), Decimal::from(300)));
}

#[test]
fn local_cad_cash_and_annual_tax_inputs_share_occurrence_prices() {
    use cashflow::{CashflowState, CashflowView, MfnWindow, accounting::CashflowValuation};
    use std::borrow::Cow;
    let mut log = EventLog::in_memory();
    for (name, currency, nominal) in [
        ("cad_budget", CurrencyFacet::Cad, false),
        ("cad_contract", CurrencyFacet::Cad, true),
        ("usd_budget", CurrencyFacet::Usd, false),
        ("usd_contract", CurrencyFacet::Usd, true),
    ] {
        let mut event = income(name, 1, true);
        if let CashflowEvent::IncomePlanned { facets, .. } = &mut event {
            facets.currency = currency;
            facets.path_dependence = if nominal {
                PathDependenceFacet::Nominal
            } else {
                PathDependenceFacet::Independent
            };
        }
        append(&mut log, &event, None);
    }
    let p = BTreeMap::from([(
        YearMonth::from_date(date(1)),
        CashflowValuation::local_cad(value(2, 5), Decimal::from(3)).unwrap(),
    )]);
    let state = CashflowState::from_log(&log);
    let window = MfnWindow::from_origin(YearMonth::from_date(date(1)), 1);
    let view = CashflowView::new(&state).with_valuations(Cow::Borrowed(&p));
    // Native CAD amounts: 100*CA-P3 + 100 fixed =400; USD:100*US-P2+100=300.
    // Convert at FX.5 and deflate US-P2: (400*.5 +300)/2 =250 today'sUSD.
    assert_eq!(
        view.sum_by_mfn(window, |f| f.is_income_not_savings()),
        vec![250.]
    );
    let (mut incomes, mut essentials, mut flex) = ([0.], [0.], [0.]);
    view.income_essential_flex_by_mfn(window, &mut incomes, &mut essentials, &mut flex);
    assert_eq!(incomes, [250.]);
    assert_eq!(essentials, [0.]);
    assert_eq!(flex, [0.]);
    let mut cache = NominalSettlementCache::new(BTreeSet::from([member()]));
    cache.settle_year(&log, 2027, end(), &p).unwrap();
    assert_eq!(totals(&cache), (Decimal::from(500), Decimal::from(1000)));

    // A recorded tax-only fact has its OWN transaction price/FX. Even its CAD
    // currency must not make the assembler replace source US-P4 with local CA-P3.
    let mut recorded = income("recorded", 1, false);
    if let CashflowEvent::IncomeObserved { facets, .. } = &mut recorded {
        facets.currency = CurrencyFacet::Cad;
        facets.category = CategoryFacet::TaxObservation;
    }
    append(
        &mut log,
        &recorded,
        Some(AccountingValuation::new(Decimal::from(4), Decimal::new(75, 2)).unwrap()),
    );
    let mut cache = NominalSettlementCache::new(BTreeSet::from([member()]));
    cache.settle_year(&log, 2027, end(), &p).unwrap();
    assert_eq!(totals(&cache), (Decimal::from(800), Decimal::from(1400)));
    let state = CashflowState::from_log(&log);
    assert_eq!(
        CashflowView::new(&state)
            .with_valuations(Cow::Borrowed(&p))
            .sum_by_mfn(window, |f| f.is_income_not_savings()),
        vec![250.]
    );
}

#[test]
fn currency_allowance_survives_incremental_replay_and_shared_nominal_settlement() {
    let mut log = EventLog::in_memory();
    let mut control = EventLog::in_memory();
    let mut salary = income("salary", 1, false);
    if let CashflowEvent::IncomeObserved { amount, .. } = &mut salary {
        *amount = Currency::new(Decimal::from(100_000));
    }
    append(&mut log, &salary, None);
    append(&mut control, &salary, None);
    let occurrence_prices = prices(&[(1, 1, 5)]);
    let mut cache = NominalSettlementCache::new(BTreeSet::from([member()]));
    for (month, real, price, expected) in [(2, 150, 2, 100), (3, -100, 1, 0), (4, 100, 3, 300)] {
        let mut event = income("currency", month, false);
        if let CashflowEvent::IncomeObserved { amount, facets, .. } = &mut event {
            *amount = Currency::new(Decimal::from(real));
            facets.tax = TaxFacet::CurrencyCapitalGainCA;
            facets.currency = CurrencyFacet::Cad;
            facets.category = CategoryFacet::TaxObservation;
        }
        append(&mut log, &event, Some(value(price, 8)));
        cache.advance(&log, &occurrence_prices).unwrap();
        cache.advance(&log, &occurrence_prices).unwrap();
        assert_eq!(
            cache.recorded_year(2027).1[&member()]
                .as_nominal()
                .line(lines::CA_T1_LINE_12700)
                .amount(),
            Decimal::from(expected)
        );
        let mut rebuilt = NominalSettlementCache::new(BTreeSet::from([member()]));
        rebuilt.advance(&log, &occurrence_prices).unwrap();
        assert_eq!(
            cache.recorded_year(2027).1[&member()].as_nominal(),
            rebuilt.recorded_year(2027).1[&member()].as_nominal()
        );
    }
    let mut already_netted = income("ordinary-capital-gain-control", 4, false);
    if let CashflowEvent::IncomeObserved { amount, facets, .. } = &mut already_netted {
        *amount = Currency::new(Decimal::from(300));
        facets.tax = TaxFacet::RealizedGainCA;
        facets.currency = CurrencyFacet::Cad;
        facets.category = CategoryFacet::TaxObservation;
    }
    append(&mut control, &already_netted, Some(value(1, 5)));
    let actual_returns = cache
        .settle_year(&log, 2027, end(), &occurrence_prices)
        .unwrap();
    let mut control_cache = NominalSettlementCache::new(BTreeSet::from([member()]));
    let control_returns = control_cache
        .settle_year(&control, 2027, end(), &occurrence_prices)
        .unwrap();
    let mut assessed = Vec::new();
    for (us, ca) in [actual_returns, control_returns] {
        let mut threader =
            NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
                .with_household(household());
        let result = threader
            .settle(
                &us,
                &ca,
                &BTreeSet::new(),
                FilingStatus::MarriedJoint,
                tax::fx::pinned_cad_usd(),
                PriceLevel::BASE,
            )
            .unwrap();
        let (banks, us_loss) = threader.loss_state();
        assessed.push((result.as_nominal().clone(), banks.clone(), us_loss));
    }
    assert_eq!(assessed[0], assessed[1]);
}

#[test]
fn actual_cash_dispositions_reach_settlement_without_creating_spendable_income() {
    use domain::{currency::CAD, id::AccountId};
    use tax::ca::currency::usd_cash::{Book, Custody};
    let account = AccountId::new();
    let mut cash = Book::from_opening(
        BTreeMap::from([(
            account,
            Custody {
                owner: member(),
                units: Currency::new(Decimal::from(6000)),
            },
        )]),
        &BTreeMap::from([(member(), Currency::<CAD>::new(Decimal::from(6000)))]),
    )
    .unwrap();
    let reference = cash.clone();
    let mut log = EventLog::in_memory();
    let mut control = EventLog::in_memory();
    let mut salary = income("salary", 1, false);
    if let CashflowEvent::IncomeObserved { amount, .. } = &mut salary {
        *amount = Currency::new(Decimal::from(100_000));
    }
    append(&mut log, &salary, None);
    append(&mut control, &salary, None);
    let occurrence_prices = prices(&[(1, 1, 5)]);
    let mut cache = NominalSettlementCache::new(BTreeSet::from([member()]));
    for (month, proceeds, price, expected) in [(2, 1300, 2, 100), (3, 900, 1, 0), (4, 1300, 3, 300)]
    {
        let receipt = cash
            .dispose(
                account,
                Currency::new(Decimal::from(1000)),
                Currency::new(Decimal::from(proceeds)),
            )
            .unwrap();
        let valuation = AccountingValuation::new(
            Decimal::from(price),
            Decimal::from(1000) / Decimal::from(proceeds),
        )
        .unwrap();
        append(
            &mut log,
            &receipt.tax_observation(format!("cash-{month}").into(), date(month)),
            Some(valuation),
        );
        cache.advance(&log, &occurrence_prices).unwrap();
        cache.advance(&log, &occurrence_prices).unwrap();
        assert_eq!(
            cache.recorded_year(2027).1[&member()]
                .as_nominal()
                .line(lines::CA_T1_LINE_12700)
                .amount(),
            Decimal::from(expected)
        );
    }
    assert_eq!(
        cash.custody(account).unwrap().units.amount(),
        Decimal::from(3000)
    );
    assert_eq!(
        cash.owner_cost(member()).unwrap().amount(),
        Decimal::from(3000)
    );
    assert_eq!(
        reference.custody(account).unwrap().units.amount(),
        Decimal::from(6000)
    );
    let state = cashflow::CashflowState::from_log(&log);
    let view = cashflow::CashflowView::new(&state);
    let window = cashflow::view::MfnWindow::from_origin(YearMonth::new(2027, 1).unwrap(), 4);
    let (mut incomes, mut essentials, mut flex) = ([0.; 4], [0.; 4], [0.; 4]);
    view.income_essential_flex_by_mfn(window, &mut incomes, &mut essentials, &mut flex);
    assert_eq!(incomes, [100_000., 0., 0., 0.]);

    // Independent already-netted capital observation gives the same annual
    // household settlement; cash FX is not a US capital gain on USD holdings.
    let mut net = income("control-net-gain", 4, false);
    if let CashflowEvent::IncomeObserved { amount, facets, .. } = &mut net {
        *amount = Currency::new(Decimal::from(300));
        facets.tax = TaxFacet::RealizedGainCA;
        facets.currency = CurrencyFacet::Cad;
        facets.category = CategoryFacet::TaxObservation;
    }
    append(&mut control, &net, Some(value(1, 5)));
    let mut results = Vec::new();
    for source in [&log, &control] {
        let mut fresh = NominalSettlementCache::new(BTreeSet::from([member()]));
        let (us, ca) = fresh
            .settle_year(source, 2027, end(), &occurrence_prices)
            .unwrap();
        let mut threader =
            NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
                .with_household(household());
        let result = threader
            .settle(
                &us,
                &ca,
                &BTreeSet::new(),
                FilingStatus::MarriedJoint,
                tax::fx::pinned_cad_usd(),
                PriceLevel::BASE,
            )
            .unwrap();
        let (banks, us_loss) = threader.loss_state();
        results.push((result.as_nominal().clone(), banks.clone(), us_loss));
    }
    assert_eq!(results[0], results[1]);
}
