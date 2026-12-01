use super::super::{SequencerKind, TaxRewriterPolicy, tax_rewriter_factory};
use super::*;
use crate::opening_trades::{
    batch::PreparedBatch, canadian_boundary_tests::FixturePolicy, tests::with_native_source_fixture,
};
use clap::Parser;
use domain::time::{Date, Timestamp};
use sim::opening_sales::{OpeningPurchase, PairedOpening};
use std::collections::BTreeMap;

#[derive(Parser)]
struct Args {
    #[command(flatten)]
    score: ScoreArgs,
}

#[test]
fn authority_must_match_openings_and_survives_reference_selection() {
    with_native_source_fixture(|loaded, req, mut source, path| {
        let mut args = Args::parse_from([
            "test",
            "--plan",
            path.to_str().unwrap(),
            "--trial",
            "unused.json",
        ])
        .score;
        validate(&args).unwrap();
        let account = req.validate(&loaded).unwrap();
        let holdings =
            events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None).unwrap();
        let lot = holdings.per_account[&account].lots[0].id;
        let authority: Shared = Arc::new(FixturePolicy::new(
            account,
            lot,
            tax::ca::acb_book::audit::Point::Opening,
            false,
        ));
        {
            use sim::runner::checkpoint::{CheckpointRewriter, Context};
            let context = Context {
                binding: &"a".repeat(64),
                seed: 71,
                last_turn: None,
                previous_turn: None,
                terminated: false,
            };
            let original = Rewriter::new(sim::IdentityRewriter, authority.clone());
            let saved = original.capture(&context).unwrap();
            let mut changed = Rewriter::new(
                sim::IdentityRewriter,
                Arc::new(FixturePolicy::new(
                    account,
                    lot,
                    tax::ca::acb_book::audit::Point::Opening,
                    true,
                )),
            );
            let before = changed.capture(&context).unwrap();
            assert!(
                changed
                    .restore(&saved, &loaded.compiled.log, &context)
                    .is_err()
            );
            assert_eq!(before, changed.capture(&context).unwrap());
        }
        args.canadian_loss_policy = Some(authority.clone());
        assert!(validate(&args).is_err());
        source.canadian_loss_policy = Some(authority.clone());
        assert!(PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).is_err());
        source.opening.canadian_loss_policy = Some(authority.identity().into());
        let prepared =
            PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
        for name in ["hold", req.candidates[0].id.as_str()] {
            let arm = prepared.arm(name).unwrap().custody.as_ref().unwrap();
            assert_eq!(
                arm.adopted().canadian_loss_policy.as_deref(),
                Some(authority.identity())
            );
            assert_eq!(
                arm.executed().canadian_loss_policy.as_deref(),
                Some(authority.identity())
            );
        }
        source.canadian_loss_policy = None;
        assert!(PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).is_err());
        let mut bound = source.opening.clone();
        bound.canadian_loss_policy = Some(authority.identity().into());
        args.pooled_openings = Some(PairedOpening::new(bound.clone(), bound).unwrap());
        validate(&args).unwrap();
        let mut reference = args.clone();
        reference.pooled_openings = args
            .pooled_openings
            .as_ref()
            .map(PairedOpening::for_reference);
        validate(&reference).unwrap();
        assert!(Arc::ptr_eq(
            reference.canadian_loss_policy.as_ref().unwrap(),
            &authority
        ));
        args.canadian_loss_policy = None;
        assert!(validate(&args).is_err());
        args.canadian_loss_policy = Some(Arc::new(FixturePolicy::new(
            account,
            lot,
            tax::ca::acb_book::audit::Point::Opening,
            true,
        )));
        assert!(validate(&args).is_err());
    });
}

#[test]
fn ordinary_tax_factory_runs_bound_finalization_and_preserves_unknown_evidence() {
    with_native_source_fixture(|loaded, req, source, _| {
        let account = req.validate(&loaded).unwrap();
        let prepared =
            PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
        let arm = prepared.arm(&req.candidates[0].id).unwrap();
        let opening = arm.custody.as_ref().unwrap().executed();
        let buy = arm
            .log
            .iter()
            .find_map(|e| OpeningPurchase::decode(e).ok())
            .unwrap();
        let (_, types) = super::super::project_account_types(&arm.log).unwrap();
        for available in [false, true] {
            let authority: Shared = Arc::new(FixturePolicy::new(
                buy.account,
                buy.lot_id,
                opening.book.accounting_point().unwrap(),
                available,
            ));
            let mut input = opening.clone();
            input.canadian_loss_policy = Some(authority.identity().into());
            // Stop before annual settlement to isolate the finalizer/factory
            // connection. Settlement behavior has its own real-runner tests.
            let turns = vec![
                Timestamp::from_date(crate::opening_trades::date(req.as_of)),
                Timestamp::from_date(Date::from_ymd(2026, 11, 5).unwrap()),
            ];
            for kind in [SequencerKind::Proportional, SequencerKind::TaxAware] {
                let policy = TaxRewriterPolicy {
                    nominal_tables: Some(tax::numeraire::AnnualOpeningTableIndex {
                        bc_indexation: Default::default(),
                        opening_year: 2026,
                        opening_index: tax::numeraire::TableIndices::BASE,
                    }),
                    canadian_loss_policy: Some(authority.clone()),
                    ..Default::default()
                };
                let make = tax_rewriter_factory(
                    kind,
                    types.clone(),
                    BTreeMap::new(),
                    Default::default(),
                    false,
                    BTreeMap::new(),
                    policy.clone(),
                );
                let runner = sim::MCRunner::with_strategy_from_pooled_log(
                    sim::BlockBootstrapSampler::from_columns(
                        vec![sim::Column::Sampled {
                            symbol: domain::symbol::Symbol::new("SYNTH_STOCKS"),
                            series: vec![domain::rate::ReturnRate::zero(); 2],
                        }],
                        1,
                        0,
                        turns[0],
                        events::SamplerId("checkpoint-closing-window".into()),
                    ),
                    sim::NoStrategy,
                    turns.clone(),
                    &arm.log,
                    input.clone(),
                )
                .unwrap();
                let recording = super::super::checkpoint_tax_rewriter_factory(
                    kind,
                    types.clone(),
                    BTreeMap::new(),
                    Default::default(),
                    false,
                    BTreeMap::new(),
                    TaxRewriterPolicy {
                        recording: true,
                        ..policy
                    },
                );
                // A fresh factory product for each path; the read-only policy
                // is shared, but completion/settlement state must not leak.
                for _ in 0..2 {
                    let mut rewriter = make();
                    assert!(rewriter.needs_cashflow_prices());
                    assert_eq!(
                        rewriter.canadian_loss_policy().unwrap().identity(),
                        authority.identity()
                    );
                    let full = runner.run_path_with_rewriter(&arm.log, 71, &mut rewriter);
                    let mut restored_tax = recording();
                    let mut session =
                        runner.begin_path_with_rewriter(&arm.log, 71, &mut restored_tax);
                    let binding = "a".repeat(64);
                    loop {
                        let saved = session.checkpoint(&binding).unwrap();
                        drop(session);
                        restored_tax = recording();
                        session = runner
                            .restore_path_with_rewriter(
                                saved.bytes(),
                                saved.sha256(),
                                &binding,
                                &mut restored_tax,
                            )
                            .unwrap();
                        if session.is_complete() {
                            break;
                        }
                        session.advance(1);
                    }
                    let resumed = session.finish().0;
                    assert_eq!(
                        resumed.log.iter().collect::<Vec<_>>(),
                        full.log.iter().collect::<Vec<_>>()
                    );
                    assert_eq!(resumed.portfolio_state, full.portfolio_state);
                    let corrections: Vec<_> = full.log.iter().filter_map(|e| cashflow::codec::decode(e).ok()).filter(|e|
                        matches!(e, cashflow::CashflowEvent::IncomeObserved {id,..} if id.to_string()=="ca_superficial_loss_adjustment")
                    ).collect();
                    assert_eq!(corrections.len(), usize::from(available));
                    let status = full.portfolio_state.canadian_finalization_status();
                    assert_eq!(
                        status.mode,
                        sim::portfolio_state::CanadianFinalizationMode::BoundWindowPolicy
                    );
                    assert_eq!(status.closed_unresolved_sales, usize::from(!available));
                    assert_eq!(
                        full.portfolio_state.usd_cash_book(),
                        opening.usd_cash.as_ref()
                    );
                }
            }
        }
    });
}
