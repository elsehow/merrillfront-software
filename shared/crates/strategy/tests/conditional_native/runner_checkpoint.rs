//! Whole-runner persistence with the actual native controller and nominal tax
//! authority. Synthetic inputs/worlds only; no reserved study futures.
use super::*;
use domain::{rate::ReturnRate, symbol::Symbol};
use sim::Strategy;

#[test]
fn checkpoint_resumes_policy_currency_and_cross_year_tax_without_changing_actions() {
    let months = 25;
    let p = prepared(6000., 1000., months);
    let shared = prepared(6000., 1000., months);
    let mut prior = log(6000, 1000, TaxFacet::EmploymentSalary);
    let owner = sim::HouseholdSnapshot::from_log(&prior)
        .unwrap()
        .sorted_alive_member_ids()[0];
    let account = AccountId::new();
    for event in [
        portfolio::AccountEvent::Opened {
            id: account,
            legal_owners: std::collections::BTreeSet::from([owner]),
            tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(owner),
            account_type: AccountType::Cash,
            brokerage: None,
            opened_at: ts(2026, 1).date(),
            currency: CurrencyFacet::Usd,
        },
        portfolio::AccountEvent::Contributed {
            id: account,
            amount: Currency::from_f64(100_000.),
            source: None,
        },
    ] {
        prior
            .append(portfolio::build_account_event(
                &event,
                EventId::new(),
                ts(2026, 1),
                ingest_actor(),
            ))
            .unwrap();
    }
    let make_policy = || {
        NativePolicy::new(
            Schedule::new(
                Actor {
                    policy: &p,
                    housing: None,
                },
                vec![Stretch {
                    until: 12,
                    actor: Actor {
                        policy: &shared,
                        housing: None,
                    },
                    held: Some(0.6),
                }],
            )
            .unwrap(),
            ts(2026, 1),
        )
        .unwrap()
        .with_observed_forecast(true)
        .unwrap()
    };
    let sources = make_policy().forecast_sources();
    let make_sampler = || {
        let columns = [
            ("SYNTH_STOCKS", [0.03, -0.02]),
            ("SYNTH_BONDS", [0.001, 0.002]),
            (sim::inflation::US_CONTRACT, [0.01, -0.005]),
            (sim::inflation::CA_CONTRACT, [0.02, -0.01]),
            ("SYNTH_CADUSD", [1.3, 1.4]),
        ]
        .into_iter()
        .map(|(name, values)| sim::Column::Sampled {
            symbol: Symbol::new(name),
            series: values
                .into_iter()
                .map(|v| ReturnRate::new(rust_decimal::Decimal::try_from(v).unwrap()))
                .collect(),
        })
        .collect();
        let market = sim::BlockBootstrapSampler::from_columns(
            columns,
            1,
            0,
            ts(2026, 1),
            events::SamplerId("checkpoint-currency".into()),
        );
        let table_path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../sim/data/mortality/statcan_life_table_2026.toml");
        let mut chain =
            sim::canonical_chain::canonical_v3_chain(sim::canonical_chain::CanonicalChainConfig {
                market: sim::canonical_chain::MarketSpec::Synthetic {
                    series: testkit::flat_series(0., 0., 0., 0.),
                    block_size: 1,
                },
                mortality: sim::canonical_chain::MortalitySpec::BareTableFile(&table_path),
                anchor: ts(2026, 1),
                id_prefix: "checkpoint-native-joint",
                disability_overrides: vec![],
                unemployment_separation_pin: Some(0.1),
                fx_level_pin: None,
                equity_real_drift_pin: None,
                house_real_drift_pin: None,
                forced_move_annual_prob: 0.,
                block_size_override: None,
            })
            .unwrap();
        chain.market = market;
        // Guarantee two year-end settlements in this test; the separate native
        // joint checkpoint test exercises ordinary mortality/terminal handling.
        chain.mortality = chain.mortality.with_household_select_multiplier(0.);
        chain
    };
    let make_runner = |policy| {
        MCRunner::with_strategy_from_log(
            make_sampler(),
            policy,
            test_support::monthly_turns((2026, 1), months),
            &prior,
        )
        .unwrap()
        .with_currency_policy(sim::currency_accounting::CurrencyPolicy {
            initial_cad_to_usd: 0.75,
            expected_us_inflation_annual: 0.02,
            expected_ca_inflation_annual: 0.025,
        })
    };
    let make_tax = || {
        TaxSettlementRewriter::new_nominal_recording(
            BTreeMap::from([(account, AccountType::Cash)]),
            BTreeMap::new(),
            Default::default(),
            tax_optimize::settlement_rewriter::AnnualOpeningTableIndex {
                bc_indexation: tax::numeraire::BcTableIndexation::Freeze2027Through2030,
                opening_year: 2026,
                opening_index: tax::numeraire::TableIndices::BASE,
            },
        )
        .with_tax_forecast(true)
        .with_forecast_sources(sources.clone())
        .with_consumption_funding(true)
    };
    let binding = "d".repeat(64);
    // Adopt a separately constructed reference, then simulate a different
    // synthetic market path. Checkpointing must not reset its wealth surprise.
    let capture = make_runner(
        make_policy()
            .capture_accounted_reference(binding.clone())
            .unwrap(),
    );
    let (_, reference_state) = capture
        .run_path_with_rewriter_and_state(&prior, 7, &mut make_tax())
        .unwrap();
    let reference = reference_state
        .into_inner()
        .into_accounted_reference()
        .unwrap();
    let runner = make_runner(
        make_policy()
            .with_accounted_reference(&binding, reference.clone())
            .unwrap(),
    );
    let restored_runner = make_runner(
        make_policy()
            .with_accounted_reference(&binding, reference)
            .unwrap(),
    );
    let mut control_tax = make_tax();
    let control = runner
        .run_path_with_rewriter(&prior, 42, &mut control_tax)
        .unwrap();
    let mut tax = make_tax();
    let mut session = runner.begin_path_with_rewriter(&prior, 42, &mut tax);
    // Restore into a fresh tax engine each time, not the already live object.
    loop {
        let saved = session.checkpoint(&binding).unwrap();
        let check_rejection = session.completed_turns() == 13;
        drop(session);
        if check_rejection {
            let mut incompatible = make_tax().with_withholding_rates(BTreeMap::from([(2026, 0.1)]));
            let before = serde_json::to_vec(&incompatible.archive(&binding).unwrap()).unwrap();
            assert!(
                runner
                    .restore_path_with_rewriter(
                        saved.bytes(),
                        saved.sha256(),
                        &binding,
                        &mut incompatible
                    )
                    .is_err()
            );
            assert_eq!(
                before,
                serde_json::to_vec(&incompatible.archive(&binding).unwrap()).unwrap()
            );
        }
        tax = make_tax();
        session = restored_runner
            .restore_path_with_rewriter(saved.bytes(), saved.sha256(), &binding, &mut tax)
            .unwrap();
        assert_eq!(session.checkpoint(&binding).unwrap().bytes(), saved.bytes());
        if session.is_complete() {
            break;
        }
        session.advance(1).unwrap();
    }
    let resumed = session.finish().unwrap().0;
    assert_eq!(
        resumed.log.iter().collect::<Vec<_>>(),
        control.log.iter().collect::<Vec<_>>()
    );
    assert_eq!(resumed.portfolio_state, control.portfolio_state);
    assert_eq!(resumed.currency, control.currency);
    assert_eq!(
        resumed.realized_price_level_by_month,
        control.realized_price_level_by_month
    );
    assert_eq!(
        serde_json::to_value(tax.archive(&binding).unwrap()).unwrap(),
        serde_json::to_value(control_tax.archive(&binding).unwrap()).unwrap()
    );
    assert!(
        resumed
            .log
            .iter()
            .any(|e| e.variant == "CashflowEvent::TaxPaid")
    );
}
