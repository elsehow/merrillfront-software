use super::*;
use serde_json::json;
use tax_optimize::nominal_cache::archive::Archive;

fn accounted_income(id: &str, month: u32) -> CashflowEvent {
    let mut event = income(id, month, false);
    if let CashflowEvent::IncomeObserved { facets, .. } = &mut event {
        facets.category = CategoryFacet::TaxObservation;
    }
    event
}

fn restored(cache: &NominalSettlementCache, log: &EventLog) -> NominalSettlementCache {
    let bytes = serde_json::to_vec(&cache.archive().unwrap()).unwrap();
    let archive: Archive = serde_json::from_slice(&bytes).unwrap();
    let copy = archive.restore(log).unwrap();
    assert_eq!(serde_json::to_vec(&copy.archive().unwrap()).unwrap(), bytes);
    assert_eq!(totals(&copy), totals(cache));
    copy
}

#[test]
fn archived_cache_replays_only_consumed_facts_and_preserves_subsequent_annual_assembly() {
    let mut log = EventLog::in_memory();
    let mut cache = NominalSettlementCache::new_recording(BTreeSet::from([member()]));
    restored(&cache, &log);
    append(
        &mut log,
        &accounted_income("observed", 1),
        Some(value(2, 5)),
    );
    cache.advance(&log, &BTreeMap::new()).unwrap();
    let prefix = cache.archive().unwrap();
    append(&mut log, &income("scheduled", 2, true), None);
    let mut resumed = prefix.restore(&log).unwrap();
    assert_eq!(totals(&resumed), (Decimal::from(200), Decimal::from(400)));
    let mut prices = prices(&[(2, 3, 10)]);
    for price in prices.values_mut() {
        *price = cashflow::accounting::CashflowValuation::local_cad(
            price.accounting(),
            Decimal::from(4),
        )
        .unwrap();
    }
    for current in [&mut cache, &mut resumed] {
        current.advance(&log, &prices).unwrap();
        current.settle_year(&log, 2027, end(), &prices).unwrap();
    }
    assert_eq!(totals(&resumed), (Decimal::from(500), Decimal::from(700)));
    resumed = restored(&resumed, &log);
    let mut correction = accounted_income("late correction", 1);
    if let CashflowEvent::IncomeObserved { amount, .. } = &mut correction {
        *amount = Currency::from_f64(-5.);
    }
    append(&mut log, &correction, Some(value(2, 5)));
    for current in [&mut cache, &mut resumed] {
        current.advance(&log, &prices).unwrap();
    }
    assert_eq!(totals(&resumed), (Decimal::from(490), Decimal::from(680)));
    restored(&resumed, &log);
    let next_year = Date::from_ymd(2028, 12, 31).unwrap();
    let expected = cache.settle_year(&log, 2028, next_year, &prices).unwrap();
    let actual = resumed.settle_year(&log, 2028, next_year, &prices).unwrap();
    assert_eq!(actual.0.as_nominal(), expected.0.as_nominal());
    assert_eq!(
        actual.1[&member()].as_nominal(),
        expected.1[&member()].as_nominal()
    );
    restored(&resumed, &log);
}

#[test]
fn cache_archive_rejects_changed_source_prices_and_invalid_operation_order() {
    let mut log = EventLog::in_memory();
    append(&mut log, &accounted_income("first", 1), Some(value(2, 5)));
    let mut cache = NominalSettlementCache::new_recording(BTreeSet::new());
    let prices = prices(&[(1, 2, 5)]);
    cache.advance(&log, &prices).unwrap();
    cache.settle_year(&log, 2027, end(), &prices).unwrap();
    let saved = cache.archive().unwrap();
    assert!(saved.restore(&EventLog::in_memory()).is_err());
    let mut changed_log = EventLog::in_memory();
    let mut changed = log.iter().next().unwrap().clone();
    changed.recorded_at = Timestamp::from_date(date(2));
    changed_log.append(changed).unwrap();
    assert!(saved.restore(&changed_log).is_err());
    let value = serde_json::to_value(saved).unwrap();
    for (path, replacement) in [
        ("/schema_version", json!(2)),
        ("/source_events", json!(0)),
        ("/operations/0/Advance/cursor", json!(2)),
        ("/operations/1/Assemble/cursor", json!(0)),
        ("/operations/1/Assemble/year", json!(2028)),
        ("/prices/0/1/cad_price_level", json!("0")),
    ] {
        let mut changed = value.clone();
        *changed.pointer_mut(path).unwrap() = replacement;
        let archive = serde_json::from_value::<Archive>(changed);
        assert!(
            archive.is_err() || archive.unwrap().restore(&log).is_err(),
            "{path}"
        );
    }
    let mut changed = value;
    let rows = changed["prices"].as_array_mut().unwrap();
    rows.push(rows[0].clone());
    assert!(
        serde_json::from_value::<Archive>(changed)
            .unwrap()
            .restore(&log)
            .is_err()
    );
    restored(&cache, &log);
}

#[test]
fn unrecorded_forecast_or_failed_assembly_cannot_be_exported_as_actual_history() {
    let mut log = EventLog::in_memory();
    append(&mut log, &income("scheduled", 2, true), None);
    assert!(
        NominalSettlementCache::new(BTreeSet::new())
            .archive()
            .is_err()
    );
    let mut cache = NominalSettlementCache::new_recording(BTreeSet::new());
    cache.advance(&log, &BTreeMap::new()).unwrap();
    let mut failed = cache.clone();
    assert!(
        failed
            .settle_year(&log, 2027, end(), &BTreeMap::new())
            .is_err()
    );
    assert!(failed.archive().is_err());
    let mut forecast = cache.clone();
    forecast
        .replace_forecast_streams(&log, &log, date(1))
        .unwrap();
    assert!(forecast.archive().is_err());
    restored(&cache, &log);
    cache.advance(&log, &prices(&[(1, 2, 5)])).unwrap();
    let mut branch = cache.clone();
    branch.advance(&log, &prices(&[(1, 3, 5)])).unwrap();
    assert!(branch.archive().is_err());
    restored(&cache, &log);
}
