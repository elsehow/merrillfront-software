//! Golden-file tests: frozen MCRunner outputs for each parameter-variant
//! sweep. Asserts no internal drift independent of upstream byte-identity.
//!
//! Different failure mode than the upstream cross-check:
//! - Upstream byte-identity catches "our output differs from upstream's"
//! - Golden file catches "our output differs from our previous output"
//!
//! Both checks are needed. After Phase 2's end-of-phase oracle deletion,
//! goldens become the primary regression guard.
//!
//! ## Regenerating goldens (when an intended change is made)
//!
//! When an intentional code change shifts MCRunner output, the goldens
//! become stale. To re-bless all goldens in one shot:
//!
//!   UPDATE_GOLDENS=1 cargo test -p strategy --test golden
//!
//! This writes each fixture JSON from the current code's output and returns
//! without asserting. Review `git diff` carefully before committing — a stale
//! golden is supposed to fail; a re-blessed golden encodes the new behavior as
//! "correct." Stage + commit the new goldens with the code change.
//!
//! Alternatively, use the per-suite `regenerate_all_goldens` helpers (require
//! `--ignored`):
//!
//!   cargo test --package strategy --test golden \
//!     <mod>::regenerate_all_goldens -- --ignored --nocapture
//!
//! where `<mod>` is `tpaw` or `spaw`.
//!
//! ## File layout
//!
//! - `crates/strategy/tests/golden.rs` — the harness (this file)
//! - `crates/strategy/tests/golden_fixtures/<variant>.json` — TPAW goldens
//!   (one per `FixtureVariant.name`)
//! - `crates/strategy/tests/golden_fixtures/spaw_<variant>.json` — SPAW
//!   goldens
//!
//! Each golden captures:
//! - `fixture_name`, `seed`, `horizon` — replay parameters
//! - `actions` — every action emitted, in turn order, with f64 values
//!   serialized as their bit-equal u64 representation (so JSON
//!   precision isn't a factor)
//! - `final_balance_bits`, `final_stock_fraction_bits` — final state
//!   bit-equal serialization

use market::{MarketObservation, V7_OBSERVATIONS};
use serde::{Deserialize, Serialize};

use test_support::monthly_turns;
fn series() -> Vec<MarketObservation> {
    V7_OBSERVATIONS.clone()
}

fn profile_golden_path(name: &str) -> std::path::PathBuf {
    if market::SYNTHETIC_DATA {
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/golden_fixtures/invented")
            .join(name)
    } else {
        std::path::PathBuf::from(
            std::env::var_os("MERRILLFRONT_MARKET_DATA_DIR")
                .expect("Historical golden validation requires explicit private market inputs"),
        )
        .join("crates/strategy/tests/golden_fixtures")
        .join(name)
    }
}

/// A prior log whose per-month net income reproduces the fixtures' frozen
/// `income_by_mfn` ramp `(m as f64) * 100.0` EXACTLY.
///
/// v3.0.0 cashflow→score seam: TPAW/SPAW now read income LIVE via
/// `CashflowView::net_income_at_mfn` instead of the construction-time frozen
/// array. The goldens stay byte-identical only if the live read reproduces the
/// frozen array — which requires the income to actually be in the cashflow log
/// (Pass-1 parity is `live == frozen` *when income flows through the log*). The
/// pre-seam fixtures injected the ramp directly into the strategy with an EMPTY
/// log, so the live read would (correctly) return 0 and the goldens would move.
/// Seeding the log with one whole-dollar `IncomeObserved` per month at amount
/// `m*100` closes that gap losslessly (whole-dollar amounts round-trip exactly),
/// so the byte-identical goldens hold AND the fixtures now exercise the real
/// log→view→strategy income path. m=0 contributes 0, so it is skipped.
fn ramp_income_prior_log(horizon: usize) -> events::EventLog {
    use cashflow::{CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId};
    use events::{Actor, EventLog, SamplerId, SystemActor};
    use rust_decimal::Decimal;

    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    let actor = Actor::System(SystemActor::Sampler(SamplerId("golden-income".into())));
    let facets = FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::EmploymentSalary,
        social_insurance: cashflow::SocialInsuranceFacet::None,
        currency: cashflow::CurrencyFacet::Usd,
    };
    let turns = monthly_turns((2026, 1), horizon);
    for (m, &t) in turns.iter().enumerate().skip(1) {
        let amount = Currency::<USD>::new(Decimal::new((m as i64) * 100, 0));
        let ev = CashflowEvent::IncomeObserved {
            id: format!("ramp-{m}").into(),
            category: "salary".into(),
            member,
            amount,
            at: t.date(),
            facets: facets.clone(),
        };
        log.append(cashflow::codec::encode(
            &ev,
            EventId::new(),
            t,
            t,
            actor.clone(),
        ))
        .unwrap();
    }
    // v3.0.0 expenses-live (ADR 0063): the fixtures' frozen essential (1500/mo)
    // and flexible (500/mo) arrays must ALSO flow through the cashflow log so the
    // live `essential_per_month` / `flex_per_month` reads reproduce them — the
    // exact analog of the income seeding above. Without this the live expense read
    // returns 0 on the empty log and the byte-identical goldens move. Whole-dollar
    // amounts round-trip losslessly. Essential = `Essential` facet, flexible =
    // `Discretionary` facet (the strategy-layer "flexible" vocabulary).
    let essential_facets = FacetBag {
        category: CategoryFacet::Essential,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: cashflow::SocialInsuranceFacet::None,
        currency: cashflow::CurrencyFacet::Usd,
    };
    let flexible_facets = FacetBag {
        category: CategoryFacet::Discretionary,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: cashflow::SocialInsuranceFacet::None,
        currency: cashflow::CurrencyFacet::Usd,
    };
    for (amount_dollars, facets) in [(1500_i64, &essential_facets), (500_i64, &flexible_facets)] {
        for (m, &t) in turns.iter().enumerate() {
            let ev = CashflowEvent::ExpenseObserved {
                id: format!("exp-{amount_dollars}-{m}").into(),
                category: "fixture-expense".into(),
                payer: member,
                amount: Currency::<USD>::new(Decimal::new(amount_dollars, 0)),
                at: t.date(),
                facets: facets.clone(),
            };
            log.append(cashflow::codec::encode(
                &ev,
                EventId::new(),
                t,
                t,
                actor.clone(),
            ))
            .unwrap();
        }
    }
    log
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
struct GoldenAction {
    kind: String,
    /// Numerical fields stored as u64 bits of the underlying f64 (for
    /// withdrawals via Decimal::to_f64) or f32 (for allocation
    /// stock_fraction). Reading + writing as bits dodges JSON-precision
    /// drift entirely.
    fields: Vec<(String, u64)>,
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
struct Golden {
    fixture_name: String,
    seed: u64,
    horizon: usize,
    actions: Vec<GoldenAction>,
    final_balance_bits: u64,
    final_stock_fraction_bits: u32,
}

// ----------------------------------------------------------------------------
// Tolerant golden comparison.
//
// Goldens capture bit-exact f64/f32 (via `to_bits`), but a bit-exact compare is
// platform-brittle: x86_64 CI and aarch64 dev diverge in the last ULPs through
// transcendental ops (CRRA `powf`/`exp`, Merton fractions) compounded over the
// horizon, so darwin-generated fixtures fail on the CI runner. Compare DECODED
// values within a relative+absolute tolerance instead, so the goldens still
// guard strategy *behavior* (a real regression moves values by >> 1 ppm) without
// being sensitive to cross-platform float codegen. Structure (action count,
// kinds, field names/order) is still compared exactly.
const GOLDEN_REL_TOL: f64 = 1e-6;
const GOLDEN_ABS_TOL: f64 = 1e-6;

fn golden_close(a: f64, b: f64) -> bool {
    let diff = (a - b).abs();
    diff <= GOLDEN_ABS_TOL || diff <= GOLDEN_REL_TOL * a.abs().max(b.abs())
}

/// Decode a stored field-bit value to f64. `stock_fraction` is captured as f32
/// bits widened to u64 (see `capture`); every other field (withdrawal amounts,
/// trade quantity) is f64 bits.
fn decode_field(name: &str, bits: u64) -> f64 {
    if name == "stock_fraction" {
        f32::from_bits(bits as u32) as f64
    } else {
        f64::from_bits(bits)
    }
}

/// Assert `actual` matches `stored` within tolerance. Exact on structure
/// (counts, kinds, names); tolerant on decoded float values.
fn assert_golden_close(actual: &Golden, stored: &Golden, label: &str) {
    let regen = "If this change was intended, regenerate with: cargo test \
                 --package strategy --test golden <mod>::regenerate_all_goldens \
                 -- --ignored --nocapture, then carefully review the diff.";
    assert_eq!(
        actual.fixture_name, stored.fixture_name,
        "fixture_name mismatch for {label}"
    );
    assert_eq!(actual.seed, stored.seed, "seed mismatch for {label}");
    assert_eq!(
        actual.horizon, stored.horizon,
        "horizon mismatch for {label}"
    );
    assert_eq!(
        actual.actions.len(),
        stored.actions.len(),
        "action count mismatch for {label}. {regen}"
    );
    for (i, (a, s)) in actual.actions.iter().zip(&stored.actions).enumerate() {
        assert_eq!(
            a.kind, s.kind,
            "action[{i}].kind mismatch for {label}. {regen}"
        );
        assert_eq!(
            a.fields.len(),
            s.fields.len(),
            "action[{i}] field count mismatch for {label}. {regen}"
        );
        for ((an, ab), (sn, sb)) in a.fields.iter().zip(&s.fields) {
            assert_eq!(
                an, sn,
                "action[{i}] field name mismatch for {label}. {regen}"
            );
            let (av, sv) = (decode_field(an, *ab), decode_field(sn, *sb));
            assert!(
                golden_close(av, sv),
                "action[{i}].{an} mismatch for {label}: actual {av} vs golden {sv} \
                 (rel {GOLDEN_REL_TOL} / abs {GOLDEN_ABS_TOL}). {regen}"
            );
        }
    }
    let afb = f64::from_bits(actual.final_balance_bits);
    let sfb = f64::from_bits(stored.final_balance_bits);
    assert!(
        golden_close(afb, sfb),
        "final_balance mismatch for {label}: actual {afb} vs golden {sfb}. {regen}"
    );
    let asf = f32::from_bits(actual.final_stock_fraction_bits) as f64;
    let ssf = f32::from_bits(stored.final_stock_fraction_bits) as f64;
    assert!(
        golden_close(asf, ssf),
        "final_stock_fraction mismatch for {label}: actual {asf} vs golden {ssf}. {regen}"
    );
}

mod tpaw {
    use super::{Golden, GoldenAction, monthly_turns, ramp_income_prior_log, series};
    use domain::symbol::Symbol;
    use domain::time::{Date, Timestamp};
    use events::{SamplerId, StrategyId};
    use rust_decimal::prelude::ToPrimitive;
    use sim::action::{Action, codec as action_codec};
    use sim::portfolio_state::PortfolioState;
    use sim::{BlockBootstrapSampler, MCRunner};
    use std::path::PathBuf;
    use strategy::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
    use strategy::tpaw::single_month::TpawRunParams;
    use strategy::tpaw::strategy::TpawStrategy;

    #[derive(Clone, Copy)]
    struct FixtureVariant {
        name: &'static str,
        discretionary_spending_ceiling: Option<f64>,
        discretionary_spending_floor: Option<f64>,
        legacy_target: f64,
        rra: f32,
        withdrawal_start_month: usize,
    }

    impl FixtureVariant {
        const fn baseline() -> Self {
            Self {
                name: "baseline",
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                legacy_target: 50_000.0,
                rra: 3.0,
                withdrawal_start_month: 3,
            }
        }
    }

    fn variants() -> Vec<FixtureVariant> {
        vec![
            FixtureVariant::baseline(),
            FixtureVariant {
                name: "ceiling_binds",
                // Tight enough to actually clamp the ~$2k monthly realized
                // discretionary (the prior $20k ceiling was a no-op on these
                // fixtures). This freezes the ceiling-clamp direction —
                // prescribed_discretionary > realized (uvzl.11) — in the
                // *_ceiling_binds goldens, the twin of *_floor_binds'
                // prescribed < realized.
                discretionary_spending_ceiling: Some(1_000.0),
                ..FixtureVariant::baseline()
            },
            FixtureVariant {
                name: "floor_binds",
                discretionary_spending_floor: Some(15_000.0),
                ..FixtureVariant::baseline()
            },
            FixtureVariant {
                name: "legacy_zero",
                legacy_target: 0.0,
                ..FixtureVariant::baseline()
            },
            FixtureVariant {
                name: "high_rra",
                rra: 10.0,
                ..FixtureVariant::baseline()
            },
            FixtureVariant {
                name: "low_rra",
                rra: 1.0,
                ..FixtureVariant::baseline()
            },
            FixtureVariant {
                name: "immediate_retirement",
                withdrawal_start_month: 0,
                ..FixtureVariant::baseline()
            },
            FixtureVariant {
                name: "late_retirement",
                withdrawal_start_month: 48,
                ..FixtureVariant::baseline()
            },
        ]
    }

    fn build_strategy(variant: &FixtureVariant, horizon: usize) -> TpawStrategy {
        TpawStrategy::new(
            StrategyId(format!("golden-{}", variant.name).into()),
            horizon,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            TpawRunParams {
                withdrawal_start_month: variant.withdrawal_start_month,
                discretionary_spending_ceiling: variant.discretionary_spending_ceiling,
                discretionary_spending_floor: variant.discretionary_spending_floor,
                funding_rule: Default::default(),
            },
            TpawPrecomputeShared {
                annual_empirical_log_variance_stocks: 0.04,
                time_preference: 0.005,
                annual_additional_spending_tilt: 0.002,
                bequest_gamma: 4.0,
                legacy_target: variant.legacy_target,
            },
            TpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
                expected_annual_stocks: 0.05,
                expected_annual_bonds: 0.02,
            },
            (0..horizon).map(|m| (m as f64) * 100.0).collect(),
            vec![1500.0; horizon],
            vec![500.0; horizon],
            vec![variant.rra; horizon],
        )
    }

    fn capture(variant: &FixtureVariant, seed: u64, horizon: usize) -> Golden {
        let strategy = build_strategy(variant, horizon);
        let anchor = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let turns = monthly_turns((2026, 1), horizon);
        let sampler = BlockBootstrapSampler::new(
            series(),
            12,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("REAL_RATE"),
            Symbol::new("INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            anchor,
            SamplerId("golden-tpaw".into()),
        );
        let runner = MCRunner::with_strategy_and_portfolio(
            sampler,
            strategy,
            turns,
            PortfolioState::new(100_000.0, 0.0),
        );
        // v3.0.0: drive the fixtures' income through the cashflow LOG (not the
        // injected frozen array) so the live `net_income_at_mfn` read reproduces
        // it — keeps the goldens byte-identical under the cashflow→score seam.
        let result = runner.run_path(&ramp_income_prior_log(horizon), seed);

        let actions: Vec<GoldenAction> = result
            .log
            .iter()
            .filter_map(|e| {
                if e.variant.starts_with("Action::") {
                    Some(action_codec::decode(e).expect("decode"))
                } else {
                    None
                }
            })
            .map(|a| match a {
                Action::Withdrawal(w) => GoldenAction {
                    kind: "Withdrawal".to_string(),
                    fields: vec![
                        (
                            "essential".to_string(),
                            w.essential.amount().to_f64().unwrap().to_bits(),
                        ),
                        (
                            "flexible".to_string(),
                            w.flexible.amount().to_f64().unwrap().to_bits(),
                        ),
                        (
                            "discretionary".to_string(),
                            w.discretionary.amount().to_f64().unwrap().to_bits(),
                        ),
                        // Pre-clamp prescribed discretionary (uvzl.11). Both
                        // clamp directions are frozen: the *_ceiling_binds goldens
                        // capture prescribed > realized (the ceiling caps realized
                        // below the NPV-sustainable target — the surplus the cap
                        // hides), and the *_floor_binds goldens capture prescribed
                        // < realized (the floor raises realized above it). Freezing
                        // both guards the surplus-capacity axis against drift.
                        (
                            "prescribed_discretionary".to_string(),
                            w.prescribed_discretionary
                                .amount()
                                .to_f64()
                                .unwrap()
                                .to_bits(),
                        ),
                    ],
                },
                Action::Allocation(a) => GoldenAction {
                    kind: "Allocation".to_string(),
                    fields: vec![(
                        "stock_fraction".to_string(),
                        a.stock_fraction.to_bits() as u64,
                    )],
                },
                // Goldens cover TPAW/SPAW, which emit AllocationDecision,
                // not AllocationByWeights or Trade. Arms present for
                // exhaustiveness; not expected to fire on any current golden
                // fixture.
                Action::AllocationByWeights(w) => GoldenAction {
                    kind: "AllocationByWeights".to_string(),
                    fields: w
                        .iter()
                        .map(|(s, frac)| (s.as_str().to_string(), frac.to_bits() as u64))
                        .collect(),
                },
                Action::Trade(t) => GoldenAction {
                    kind: "Trade".to_string(),
                    fields: vec![("quantity".to_string(), t.quantity.to_bits())],
                },
                // Injected by the tax-settlement rewriter / runner, never
                // emitted by a strategy — unreachable in these test paths.
                Action::ExogenousDebit { .. } => {
                    unreachable!("strategies never emit ExogenousDebit")
                }
                // Emitted only by the life component (zrxu); the bare
                // strategies golden'd here never emit it.
                Action::ExogenousCredit { .. } => {
                    unreachable!("bare strategies never emit ExogenousCredit")
                }
                // Emitted only by the annuity component (n7b); the bare
                // strategies golden'd here never emit it.
                Action::RegisterCashflowStream(_) => {
                    unreachable!("bare strategies never emit RegisterCashflowStream")
                }
                // Emitted only by the DI component's recovery stop (mlmh / ADR
                // 0095); the bare strategies golden'd here never emit it.
                Action::StopCashflowStream(_) => {
                    unreachable!("bare strategies never emit StopCashflowStream")
                }
                Action::SetHousingPosition { .. } => {
                    unreachable!("bare strategies never emit SetHousingPosition")
                }
                Action::RealizeHomeSaleGain { .. } => {
                    unreachable!("bare strategies never emit RealizeHomeSaleGain")
                }
                Action::ModifyCashflowStream { .. } => {
                    unreachable!("bare strategies never emit ModifyCashflowStream")
                }
            })
            .collect();

        Golden {
            fixture_name: variant.name.to_string(),
            seed,
            horizon,
            actions,
            final_balance_bits: result.portfolio_state.balance.to_bits(),
            final_stock_fraction_bits: result.portfolio_state.stock_fraction.to_bits(),
        }
    }

    fn golden_path(variant_name: &str) -> PathBuf {
        super::profile_golden_path(&format!("{variant_name}.json"))
    }

    fn assert_matches_golden(variant: &FixtureVariant) {
        let seed: u64 = 42;
        let horizon: usize = 60;
        let actual = capture(variant, seed, horizon);
        let path = golden_path(variant.name);
        if std::env::var_os("UPDATE_GOLDENS").is_some() {
            let json = serde_json::to_string_pretty(&actual).expect("serialize golden");
            std::fs::create_dir_all(path.parent().unwrap()).expect("mkdir golden_fixtures");
            std::fs::write(&path, json).expect("write golden");
            eprintln!("Blessed {}", path.display());
            return;
        }
        let stored: Golden =
            serde_json::from_str(&std::fs::read_to_string(&path).unwrap_or_else(|e| {
                panic!(
                    "Failed to read golden at {}: {e}. \
                     Re-bless with: UPDATE_GOLDENS=1 cargo test -p strategy --test golden",
                    path.display()
                )
            }))
            .expect("golden JSON deserializes");
        super::assert_golden_close(&actual, &stored, variant.name);
    }

    #[test]
    fn baseline_matches_golden() {
        assert_matches_golden(&FixtureVariant::baseline());
    }
    #[test]
    fn ceiling_binds_matches_golden() {
        assert_matches_golden(&variants()[1]);
    }
    #[test]
    fn floor_binds_matches_golden() {
        assert_matches_golden(&variants()[2]);
    }
    #[test]
    fn legacy_zero_matches_golden() {
        assert_matches_golden(&variants()[3]);
    }
    #[test]
    fn high_rra_matches_golden() {
        assert_matches_golden(&variants()[4]);
    }
    #[test]
    fn low_rra_matches_golden() {
        assert_matches_golden(&variants()[5]);
    }
    #[test]
    fn immediate_retirement_matches_golden() {
        assert_matches_golden(&variants()[6]);
    }
    #[test]
    fn late_retirement_matches_golden() {
        assert_matches_golden(&variants()[7]);
    }

    /// Regenerate all golden fixtures from the current code's output.
    ///
    /// Use when an intentional code change shifts MCRunner output. Review
    /// the resulting diffs *carefully* before committing — stale goldens
    /// are supposed to fail; regenerated goldens encode the new behavior
    /// as "correct."
    #[test]
    #[ignore = "regeneration utility; run explicitly with --ignored"]
    fn regenerate_all_goldens() {
        let seed: u64 = 42;
        let horizon: usize = 60;
        for variant in variants() {
            let golden = capture(&variant, seed, horizon);
            let json = serde_json::to_string_pretty(&golden).expect("serialize");
            let path = golden_path(variant.name);
            std::fs::create_dir_all(path.parent().unwrap()).expect("mkdir golden_fixtures");
            std::fs::write(&path, json).expect("write golden");
            eprintln!("Wrote {}", path.display());
        }
        eprintln!(
            "All TPAW goldens regenerated. Review diffs with `git diff crates/strategy/tests/golden_fixtures/` \
             before committing."
        );
    }
}

mod spaw {
    use super::{Golden, GoldenAction, monthly_turns, ramp_income_prior_log, series};
    use domain::symbol::Symbol;
    use domain::time::{Date, Timestamp};
    use events::{SamplerId, StrategyId};
    use rust_decimal::prelude::ToPrimitive;
    use sim::action::{Action, codec as action_codec};
    use sim::portfolio_state::PortfolioState;
    use sim::{BlockBootstrapSampler, MCRunner};
    use std::path::PathBuf;
    use strategy::spaw::SpawStrategy;
    use strategy::spaw::precompute::{SpawPrecomputeRunInputs, SpawPrecomputeShared};
    use strategy::spaw::single_month::SpawRunParams;

    #[derive(Clone, Copy)]
    struct SpawFixtureVariant {
        name: &'static str,
        discretionary_spending_ceiling: Option<f64>,
        discretionary_spending_floor: Option<f64>,
        legacy_target: f64,
        stock_allocation: f32,
        annual_spending_tilt: f32,
        withdrawal_start_month: usize,
    }

    impl SpawFixtureVariant {
        const fn baseline() -> Self {
            Self {
                name: "baseline",
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                legacy_target: 50_000.0,
                stock_allocation: 0.6,
                annual_spending_tilt: 0.0,
                withdrawal_start_month: 3,
            }
        }
    }

    fn variants() -> Vec<SpawFixtureVariant> {
        vec![
            SpawFixtureVariant::baseline(),
            SpawFixtureVariant {
                name: "ceiling_binds",
                // Tight enough to actually clamp the ~$2k monthly realized
                // discretionary (the prior $20k ceiling was a no-op on these
                // fixtures). This freezes the ceiling-clamp direction —
                // prescribed_discretionary > realized (uvzl.11) — in the
                // *_ceiling_binds goldens, the twin of *_floor_binds'
                // prescribed < realized.
                discretionary_spending_ceiling: Some(1_000.0),
                ..SpawFixtureVariant::baseline()
            },
            SpawFixtureVariant {
                name: "floor_binds",
                discretionary_spending_floor: Some(15_000.0),
                ..SpawFixtureVariant::baseline()
            },
            SpawFixtureVariant {
                name: "legacy_zero",
                legacy_target: 0.0,
                ..SpawFixtureVariant::baseline()
            },
            SpawFixtureVariant {
                name: "high_allocation",
                stock_allocation: 0.9,
                ..SpawFixtureVariant::baseline()
            },
            SpawFixtureVariant {
                name: "low_allocation",
                stock_allocation: 0.1,
                ..SpawFixtureVariant::baseline()
            },
            SpawFixtureVariant {
                name: "immediate_retirement",
                withdrawal_start_month: 0,
                ..SpawFixtureVariant::baseline()
            },
            SpawFixtureVariant {
                name: "late_retirement",
                withdrawal_start_month: 48,
                ..SpawFixtureVariant::baseline()
            },
        ]
    }

    fn build_strategy(variant: &SpawFixtureVariant, horizon: usize) -> SpawStrategy {
        let monthly_tilt = (1.0_f32 + variant.annual_spending_tilt).powf(1.0 / 12.0) - 1.0;
        SpawStrategy::new(
            StrategyId(format!("golden-spaw-{}", variant.name).into()),
            horizon,
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
            SpawRunParams {
                withdrawal_start_month: variant.withdrawal_start_month,
                discretionary_spending_ceiling: variant.discretionary_spending_ceiling,
                discretionary_spending_floor: variant.discretionary_spending_floor,
                stock_allocation_by_mfn: vec![variant.stock_allocation; horizon],
            },
            SpawPrecomputeShared {
                legacy_target: variant.legacy_target,
            },
            SpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            },
            (0..horizon).map(|m| (m as f64) * 100.0).collect(),
            vec![1500.0; horizon],
            vec![500.0; horizon],
            vec![monthly_tilt; horizon],
        )
    }

    fn capture(variant: &SpawFixtureVariant, seed: u64, horizon: usize) -> Golden {
        let strategy = build_strategy(variant, horizon);
        let anchor = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let turns = monthly_turns((2026, 1), horizon);
        let sampler = BlockBootstrapSampler::new(
            series(),
            12,
            0,
            Symbol::new("SYNTH_STOCKS"),
            Symbol::new("SYNTH_BONDS"),
            Symbol::new("REAL_RATE"),
            Symbol::new("INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            anchor,
            SamplerId("golden-spaw".into()),
        );
        let runner = MCRunner::with_strategy_and_portfolio(
            sampler,
            strategy,
            turns,
            PortfolioState::new(100_000.0, 0.0),
        );
        // v3.0.0: drive the fixtures' income through the cashflow LOG (not the
        // injected frozen array) so the live `net_income_at_mfn` read reproduces
        // it — keeps the goldens byte-identical under the cashflow→score seam.
        let result = runner.run_path(&ramp_income_prior_log(horizon), seed);

        let actions: Vec<GoldenAction> = result
            .log
            .iter()
            .filter_map(|e| {
                if e.variant.starts_with("Action::") {
                    Some(action_codec::decode(e).expect("decode"))
                } else {
                    None
                }
            })
            .map(|a| match a {
                Action::Withdrawal(w) => GoldenAction {
                    kind: "Withdrawal".to_string(),
                    fields: vec![
                        (
                            "essential".to_string(),
                            w.essential.amount().to_f64().unwrap().to_bits(),
                        ),
                        (
                            "flexible".to_string(),
                            w.flexible.amount().to_f64().unwrap().to_bits(),
                        ),
                        (
                            "discretionary".to_string(),
                            w.discretionary.amount().to_f64().unwrap().to_bits(),
                        ),
                        // Pre-clamp prescribed discretionary (uvzl.11). Both
                        // clamp directions are frozen: the *_ceiling_binds goldens
                        // capture prescribed > realized (the ceiling caps realized
                        // below the NPV-sustainable target — the surplus the cap
                        // hides), and the *_floor_binds goldens capture prescribed
                        // < realized (the floor raises realized above it). Freezing
                        // both guards the surplus-capacity axis against drift.
                        (
                            "prescribed_discretionary".to_string(),
                            w.prescribed_discretionary
                                .amount()
                                .to_f64()
                                .unwrap()
                                .to_bits(),
                        ),
                    ],
                },
                Action::Allocation(a) => GoldenAction {
                    kind: "Allocation".to_string(),
                    fields: vec![(
                        "stock_fraction".to_string(),
                        a.stock_fraction.to_bits() as u64,
                    )],
                },
                // Goldens cover TPAW/SPAW, which emit AllocationDecision,
                // not AllocationByWeights or Trade. Arms present for
                // exhaustiveness; not expected to fire on any current golden
                // fixture.
                Action::AllocationByWeights(w) => GoldenAction {
                    kind: "AllocationByWeights".to_string(),
                    fields: w
                        .iter()
                        .map(|(s, frac)| (s.as_str().to_string(), frac.to_bits() as u64))
                        .collect(),
                },
                Action::Trade(t) => GoldenAction {
                    kind: "Trade".to_string(),
                    fields: vec![("quantity".to_string(), t.quantity.to_bits())],
                },
                // Injected by the tax-settlement rewriter / runner, never
                // emitted by a strategy — unreachable in these test paths.
                Action::ExogenousDebit { .. } => {
                    unreachable!("strategies never emit ExogenousDebit")
                }
                // Emitted only by the life component (zrxu); the bare
                // strategies golden'd here never emit it.
                Action::ExogenousCredit { .. } => {
                    unreachable!("bare strategies never emit ExogenousCredit")
                }
                // Emitted only by the annuity component (n7b); the bare
                // strategies golden'd here never emit it.
                Action::RegisterCashflowStream(_) => {
                    unreachable!("bare strategies never emit RegisterCashflowStream")
                }
                // Emitted only by the DI component's recovery stop (mlmh / ADR
                // 0095); the bare strategies golden'd here never emit it.
                Action::StopCashflowStream(_) => {
                    unreachable!("bare strategies never emit StopCashflowStream")
                }
                Action::SetHousingPosition { .. } => {
                    unreachable!("bare strategies never emit SetHousingPosition")
                }
                Action::RealizeHomeSaleGain { .. } => {
                    unreachable!("bare strategies never emit RealizeHomeSaleGain")
                }
                Action::ModifyCashflowStream { .. } => {
                    unreachable!("bare strategies never emit ModifyCashflowStream")
                }
            })
            .collect();

        Golden {
            fixture_name: variant.name.to_string(),
            seed,
            horizon,
            actions,
            final_balance_bits: result.portfolio_state.balance.to_bits(),
            final_stock_fraction_bits: result.portfolio_state.stock_fraction.to_bits(),
        }
    }

    fn golden_path(variant_name: &str) -> PathBuf {
        super::profile_golden_path(&format!("spaw_{variant_name}.json"))
    }

    fn assert_matches_golden(variant: &SpawFixtureVariant) {
        let seed: u64 = 42;
        let horizon: usize = 60;
        let actual = capture(variant, seed, horizon);
        let path = golden_path(variant.name);
        if std::env::var_os("UPDATE_GOLDENS").is_some() {
            let json = serde_json::to_string_pretty(&actual).expect("serialize golden");
            std::fs::create_dir_all(path.parent().unwrap()).expect("mkdir golden_fixtures");
            std::fs::write(&path, json).expect("write golden");
            eprintln!("Blessed {}", path.display());
            return;
        }
        let stored: Golden =
            serde_json::from_str(&std::fs::read_to_string(&path).unwrap_or_else(|e| {
                panic!(
                    "Failed to read golden at {}: {e}. \
                     Re-bless with: UPDATE_GOLDENS=1 cargo test -p strategy --test golden",
                    path.display()
                )
            }))
            .expect("golden JSON deserializes");
        super::assert_golden_close(&actual, &stored, variant.name);
    }

    #[test]
    fn baseline_matches_golden() {
        assert_matches_golden(&SpawFixtureVariant::baseline());
    }
    #[test]
    fn ceiling_binds_matches_golden() {
        assert_matches_golden(&variants()[1]);
    }
    #[test]
    fn floor_binds_matches_golden() {
        assert_matches_golden(&variants()[2]);
    }
    #[test]
    fn legacy_zero_matches_golden() {
        assert_matches_golden(&variants()[3]);
    }
    #[test]
    fn high_allocation_matches_golden() {
        assert_matches_golden(&variants()[4]);
    }
    #[test]
    fn low_allocation_matches_golden() {
        assert_matches_golden(&variants()[5]);
    }
    #[test]
    fn immediate_retirement_matches_golden() {
        assert_matches_golden(&variants()[6]);
    }
    #[test]
    fn late_retirement_matches_golden() {
        assert_matches_golden(&variants()[7]);
    }

    #[test]
    #[ignore = "regeneration utility; run explicitly with --ignored"]
    fn regenerate_all_goldens() {
        let seed: u64 = 42;
        let horizon: usize = 60;
        for variant in variants() {
            let golden = capture(&variant, seed, horizon);
            let json = serde_json::to_string_pretty(&golden).expect("serialize");
            let path = golden_path(variant.name);
            std::fs::create_dir_all(path.parent().unwrap()).expect("mkdir golden_fixtures");
            std::fs::write(&path, json).expect("write golden");
            eprintln!("Wrote {}", path.display());
        }
        eprintln!(
            "All SPAW goldens regenerated. Review diffs with `git diff crates/strategy/tests/golden_fixtures/` \
             before committing."
        );
    }
}
