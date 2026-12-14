use super::*;
use cashflow::{CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::{currency::CurrencyFacet, id::EventId};
use events::{Actor, SystemActor};
use tax::numeraire::TableIndices;

fn append(log: &mut EventLog, member: MemberId, amount: i64, year: i32) {
    let at = Date::from_ymd(year, 12, 15).unwrap();
    log.append(cashflow::codec::encode_accounted(
        &CashflowEvent::IncomeObserved {
            id: "archive-fixture-gain".into(),
            category: "gain".into(),
            member,
            amount: Currency::new(Decimal::from(amount)),
            at,
            facets: FacetBag {
                category: CategoryFacet::TaxObservation,
                tax: TaxFacet::RealizedGainCA,
                path_dependence: PathDependenceFacet::Nominal,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: CurrencyFacet::Cad,
            },
        },
        AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
        EventId::new(),
        Timestamp::from_date(at),
        Timestamp::from_date(Date::from_ymd(2028.max(year + 1), 2, 1).unwrap()),
        Actor::System(SystemActor::InitialPlanIngest),
    ))
    .unwrap();
}

/// The owner's date of birth, which the settlement reads from the log: 59
/// to 64 at the end of each year from 2026 to 2031.
fn dated(log: &mut EventLog, owner: MemberId) {
    testkit::append_dated_household(
        log,
        &[(owner, Date::from_ymd(1967, 1, 1).unwrap())],
        Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap()),
    );
}

fn fixture() -> (Ledger, EventLog, MemberId) {
    let owner = MemberId::new();
    let mut ledger = Ledger::recording(
        BTreeMap::from([(owner, CaLossCarryforward::new(Currency::zero()))]),
        Default::default(),
        AnnualOpeningTableIndex {
            bc_indexation: Default::default(),
            opening_year: 2026,
            opening_index: TableIndices::BASE,
        },
    );
    if let Ledger::Nominal { prices, .. } = &mut ledger {
        prices.insert(
            YearMonth::new(2027, 1).unwrap(),
            CashflowValuation::common_usd(
                AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
            ),
        );
    }
    let mut log = EventLog::in_memory();
    dated(&mut log, owner);
    for year in 2026..=2027 {
        append(&mut log, owner, 50000, year);
        ledger
            .assess(
                &log,
                TaxYearContext {
                    year,
                    cutoff: Date::from_ymd(year, 12, 31).unwrap(),
                    terminal_members: BTreeSet::new(),
                    filing: FilingStatus::Single,
                    fx: tax::fx::pinned_cad_usd(),
                    native_evidence: None,
                },
                None,
            )
            .unwrap();
    }
    (ledger, log, owner)
}

fn restored(ledger: &Ledger, log: &EventLog) -> Ledger {
    let bytes = serde_json::to_vec(&ledger.archive().unwrap()).unwrap();
    let saved: Archive = serde_json::from_slice(&bytes).unwrap();
    let result = saved.restore(log, &[]).unwrap();
    assert_eq!(
        serde_json::to_vec(&result.archive().unwrap()).unwrap(),
        bytes
    );
    result
}

#[test]
fn pending_corrections_and_drained_payments_survive_restore_and_later_correction() {
    let (mut ledger, mut log, owner) = fixture();
    let mut copy = restored(&ledger, &log);
    append(&mut log, owner, -100000, 2026);
    for current in [&mut ledger, &mut copy] {
        current
            .advance(&log, tax::fx::pinned_cad_usd(), &BTreeMap::new())
            .unwrap();
        assert!(current.has_revisions());
        // Save while reassessment is pending, before consuming its actions.
        *current = restored(current, &log);
    }
    let revisions = ledger.take_revisions();
    assert_eq!(
        revisions.keys().copied().collect::<Vec<_>>(),
        vec![2026, 2027]
    );
    assert!(
        revisions
            .values()
            .all(|r| r.after.net_due(None) < r.before.net_due(None))
    );
    assert_eq!(
        serde_json::to_vec(&revisions).unwrap(),
        serde_json::to_vec(&copy.take_revisions()).unwrap()
    );
    copy = restored(&copy, &log);
    assert!(!copy.has_revisions());
    // A repeated advance must not pay the same correction twice.
    copy.advance(&log, tax::fx::pinned_cad_usd(), &BTreeMap::new())
        .unwrap();
    assert!(!copy.has_revisions());
    append(&mut log, owner, 30000, 2026);
    for current in [&mut ledger, &mut copy] {
        current
            .advance(&log, tax::fx::pinned_cad_usd(), &BTreeMap::new())
            .unwrap();
        *current = restored(current, &log);
    }
    assert_eq!(
        serde_json::to_vec(&ledger.take_revisions()).unwrap(),
        serde_json::to_vec(&copy.take_revisions()).unwrap()
    );
}

#[test]
fn incoherent_annual_history_prices_and_opening_members_reject() {
    let (ledger, log, _) = fixture();
    let saved = serde_json::to_value(ledger.archive().unwrap()).unwrap();
    for (path, value) in [
        ("/schema_version", serde_json::json!(2)),
        ("/history/years", serde_json::json!([])),
        ("/cache/members", serde_json::json!([])),
        ("/index/opening_year", serde_json::json!(2030)),
        ("/history/years/1/1/indices/us", serde_json::json!("2")),
        ("/prices", serde_json::json!([])),
        (
            "/history/years/0/1/assessment/prepaid",
            serde_json::json!("1234"),
        ),
    ] {
        let mut changed = saved.clone();
        *changed.pointer_mut(path).unwrap() = value;
        let archive = serde_json::from_value::<Archive>(changed).unwrap();
        assert!(archive.restore(&log, &[]).is_err(), "{path}");
    }
    let mut duplicate = ledger.archive().unwrap();
    duplicate.prices.push(duplicate.prices[0]);
    assert!(duplicate.restore(&log, &[]).is_err());
}

#[test]
fn provincial_freeze_archive_replays_and_rejects_changed_or_missing_index_history() {
    let owner = MemberId::new();
    let mut ledger = Ledger::recording(
        BTreeMap::from([(owner, CaLossCarryforward::new(Currency::zero()))]),
        Default::default(),
        AnnualOpeningTableIndex {
            bc_indexation: tax::numeraire::BcTableIndexation::Freeze2027Through2030,
            opening_year: 2026,
            opening_index: TableIndices::BASE,
        },
    );
    let mut log = EventLog::in_memory();
    dated(&mut log, owner);
    for year in 2026..=2031 {
        if let Ledger::Nominal { prices, .. } = &mut ledger {
            prices.insert(
                YearMonth::new(year, 1).unwrap(),
                CashflowValuation::common_usd(
                    AccountingValuation::new(
                        Decimal::new(100 + i64::from(year - 2026) * 10, 2),
                        Decimal::ONE,
                    )
                    .unwrap(),
                ),
            );
        }
        append(&mut log, owner, 200000, year);
        ledger
            .assess(
                &log,
                TaxYearContext {
                    year,
                    cutoff: Date::from_ymd(year, 12, 31).unwrap(),
                    terminal_members: BTreeSet::new(),
                    filing: FilingStatus::Single,
                    fx: tax::fx::pinned_cad_usd(),
                    native_evidence: None,
                },
                None,
            )
            .unwrap();
        ledger = restored(&ledger, &log);
    }
    let saved = serde_json::to_value(ledger.archive().unwrap()).unwrap();
    assert_eq!(saved["history"]["years"][4][1]["indices"]["bc"], "1");
    assert_ne!(saved["history"]["years"][5][1]["indices"]["bc"], "1");
    let mut changed = saved.clone();
    changed["history"]["years"][5][1]["indices"]["bc"] = serde_json::json!("2");
    assert!(
        serde_json::from_value::<Archive>(changed)
            .unwrap()
            .restore(&log, &[])
            .is_err()
    );
    let mut changed = saved;
    changed["index"]["opening_year"] = serde_json::json!(2028);
    assert!(
        serde_json::from_value::<Archive>(changed)
            .unwrap()
            .restore(&log, &[])
            .is_err()
    );
    let mut missing = ledger.archive().unwrap();
    missing
        .prices
        .retain(|(month, _)| *month != YearMonth::new(2030, 1).unwrap());
    assert!(missing.restore(&log, &[]).is_err());
}

#[test]
fn january_us_wash_correction_reassesses_december_and_carryforward_once() {
    let owner = MemberId::new();
    let dec = Date::from_ymd(2026, 12, 15).unwrap();
    let jan = Date::from_ymd(2027, 1, 4).unwrap();
    let context = |year| TaxYearContext {
        year,
        cutoff: Date::from_ymd(year, 12, 31).unwrap(),
        terminal_members: BTreeSet::new(),
        filing: FilingStatus::Single,
        fx: tax::fx::pinned_cad_usd(),
        native_evidence: None,
    };
    let post =
        |log: &mut EventLog, amount: i64, facet, effective: Date, recorded: Date, level: i64| {
            log.append(cashflow::codec::encode_accounted(
                &CashflowEvent::IncomeObserved {
                    id: "us-year-boundary".into(),
                    category: "tax-fact".into(),
                    member: owner,
                    amount: Currency::new(Decimal::from(amount)),
                    at: effective,
                    facets: FacetBag {
                        category: CategoryFacet::TaxObservation,
                        tax: facet,
                        path_dependence: PathDependenceFacet::Independent,
                        social_insurance: cashflow::SocialInsuranceFacet::None,
                        currency: CurrencyFacet::Usd,
                    },
                },
                AccountingValuation::new(Decimal::from(level), Decimal::new(7, 1)).unwrap(),
                EventId::new(),
                Timestamp::from_date(recorded),
                Timestamp::from_date(recorded),
                Actor::System(SystemActor::InitialPlanIngest),
            ))
            .unwrap();
        };
    let mut outcomes = Vec::new();
    // Compare a January partial denial against an original sale already net
    // of that denial. Both must produce the same 2026 carry and 2027 tax.
    for correction in [true, false] {
        let mut ledger = Ledger::recording(
            BTreeMap::from([(owner, CaLossCarryforward::new(Currency::zero()))]),
            Default::default(),
            AnnualOpeningTableIndex {
                bc_indexation: Default::default(),
                opening_year: 2026,
                opening_index: TableIndices::BASE,
            },
        );
        let mut log = EventLog::in_memory();
        dated(&mut log, owner);
        post(&mut log, 50000, TaxFacet::EmploymentSalary, dec, dec, 2);
        post(
            &mut log,
            if correction { -10000 } else { -6000 },
            TaxFacet::RealizedLTCGUS,
            dec,
            dec,
            2,
        );
        ledger.assess(&log, context(2026), None).unwrap();
        ledger = restored(&ledger, &log);
        if correction {
            // $8,000 nominal denial expressed as $2,000 at January P=4;
            // the original sale used P=2. FX is irrelevant to US-only income.
            post(&mut log, 2000, TaxFacet::RealizedLTCGUS, dec, jan, 4);
            ledger
                .advance(&log, tax::fx::pinned_cad_usd(), &BTreeMap::new())
                .unwrap();
            ledger = restored(&ledger, &log);
            let Ledger::Nominal {
                cache, threader, ..
            } = &ledger
            else {
                unreachable!()
            };
            assert_eq!(
                cache
                    .recorded_year(2026)
                    .0
                    .as_nominal()
                    .line(tax::lines::US_1040_SCH_D_LONG_TERM)
                    .amount(),
                Decimal::from(-12000)
            );
            assert_eq!(
                cache
                    .recorded_year(2027)
                    .0
                    .as_nominal()
                    .line(tax::lines::US_1040_SCH_D_LONG_TERM)
                    .amount(),
                Decimal::ZERO
            );
            assert_eq!(
                threader.loss_state().1.long_term().amount(),
                Decimal::from(9000)
            );
            ledger.take_revisions();
            ledger
                .advance(&log, tax::fx::pinned_cad_usd(), &BTreeMap::new())
                .unwrap();
            assert!(!ledger.has_revisions());
        }
        if let Ledger::Nominal { prices, .. } = &mut ledger {
            prices.insert(
                YearMonth::new(2027, 1).unwrap(),
                CashflowValuation::common_usd(
                    AccountingValuation::new(Decimal::from(4), Decimal::new(7, 1)).unwrap(),
                ),
            );
        }
        post(&mut log, 25000, TaxFacet::EmploymentSalary, jan, jan, 4);
        post(&mut log, 5000, TaxFacet::RealizedLTCGUS, jan, jan, 4);
        let result = ledger.assess(&log, context(2027), None).unwrap();
        let due = result.net_due(None);
        ledger = restored(&ledger, &log);
        let Ledger::Nominal { threader, .. } = ledger else {
            unreachable!()
        };
        outcomes.push((due, threader.loss_state().1));
    }
    assert_eq!(outcomes[0], outcomes[1]);
}

#[test]
fn dated_native_assessment_replays_and_a_later_unpriced_revision_keeps_failing() {
    use tax::engine::native::{Rate, TaxDates, TaxEvidence};

    let owner = MemberId::new();
    let mut log = EventLog::in_memory();
    dated(&mut log, owner);
    append(&mut log, owner, 50_000, 2026);
    let mut ledger = Ledger::recording(
        BTreeMap::new(),
        Default::default(),
        AnnualOpeningTableIndex {
            bc_indexation: Default::default(),
            opening_year: 2026,
            opening_index: TableIndices::BASE,
        },
    );
    let Ledger::Nominal { cache, .. } = &mut ledger else {
        unreachable!()
    };
    cache.record_native_observations().unwrap();
    let date = Date::from_ymd(2027, 1, 1).unwrap();
    let fx = ExchangeRate::new(Decimal::new(75, 2), Timestamp::from_date(date));
    let evidence = TaxEvidence {
        dates: BTreeMap::from([(
            owner,
            TaxDates {
                us: date,
                canada: date,
                elects_payment_rate: false,
            },
        )]),
        spot_usd_per_cad: BTreeMap::from([(
            date,
            Rate {
                numerator: 3,
                denominator: 4,
            },
        )]),
        average_usd_per_cad: Some(Rate {
            numerator: 7,
            denominator: 10,
        }),
    };
    let assessment = ledger
        .assess(
            &log,
            TaxYearContext {
                year: 2026,
                cutoff: date,
                terminal_members: BTreeSet::new(),
                filing: FilingStatus::Single,
                fx,
                native_evidence: Some(evidence.clone()),
            },
            None,
        )
        .unwrap();
    assert!(assessment.settlement.ca_paid.amount() > Decimal::ZERO);
    let mut ledger = restored(&ledger, &log);
    assert!(ledger.matches_native_tax_evidence(Some(&BTreeMap::from([(2026, evidence)]))));
    assert!(!ledger.matches_native_tax_evidence(None));

    append(&mut log, owner, 20_000, 2026);
    for _ in 0..2 {
        let error = ledger.advance(&log, fx, &BTreeMap::new()).unwrap_err();
        assert!(error.to_string().contains("additional payment or refund"));
        assert!(!ledger.has_revisions());
    }
}
