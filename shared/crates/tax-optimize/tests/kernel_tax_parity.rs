//! Compare live sampling with replay on the same monthly runner.
//! Require identical event envelopes (including generated IDs), terminal
//! accounts with all lots, and scores. Compact logs omit sale envelopes.
//!
//! Fixtures: the two-member kernel-parity household augmented with a REAL
//! account structure (taxable with a zero-basis lot → every realization
//! carries gain; an RRSP → ordinary-income distributions; cash). The
//! overlay arms use the `_overlay` sibling fixture, which adds a configured
//! DI product (alice) and a CAD-denominated essential (the FX-hedge bucket
//! sizes off native-CAD essentials).
//!
//! Arms:
//! - `IdentityRewriter` — isolates lot / realization /
//!   rollover / deemed-disposition fidelity (v2a);
//! - `ChainedRewriter(SequencerRewriter(TaxAware), TaxSettlementRewriter)`
//!   — the production tax-aware config end-to-end (v2b);
//! - one arm per overlay family (v2d): annuity (pre-fold funding Trade +
//!   eager segment laydown + π̄ tail + J&S survivor re-registration), life
//!   (premium debit + death-benefit credit), DI (premium debit +
//!   benefit/waiver stream registration + the `live_salary` view reads) and
//!   the stacked DI+CAD-hedge campaign composition (bucket trades + the
//!   `with_portfolio` shadow masking) — all through the SAME tax-settlement
//!   chain the canonical campaigns run.
//!

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Instant;

use cashflow::event::CashflowEvent;
use domain::account_type::AccountType;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Timestamp;
use events::{Actor, EventLog, SystemActor};
use plan_loader::load_plan;
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;
use scoring::score_path;
use sim::joint_mc::JointMCSamplerChain;
use sim::optimizable::OptimizableStrategy;
use sim::runner::{CompletedPathScratch, MCRunner};
use sim::strategy::Strategy;
use sim::{
    ActionRewriter, CanonicalChainConfig, IdentityRewriter, ReplayChain, canonical_v3_chain,
};
use strategy::annuity::WithAnnuity;
use strategy::annuity::build::{AnnuityParams, annuity_from_params};
use strategy::annuity::product::SpiaProduct;
use strategy::kaplan::{KaplanBudgetT55, KaplanParams};
use strategy::life::WithLifeInsurance;
use strategy::life::build::{InsureWhom, LifeParams, life_from_params};
use strategy::life::product::LifeProduct;
use strategy::tpaw::{TpawParams, TpawStrategy};
use strategy::tpaw_allocation_with_plan_schedule::TpawAllocationWithPlanSchedule;
use strategy::tpaw_with_di::TpawWithDisabilityInsurance;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::sequencing::TaxAwareSequencer;
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

use test_support::monthly_turns;
const TRIAL_JSON: &str = include_str!("../../cli/tests/score_goldens/tpaw_minimal.trial.json");
const SEEDS: [u64; 5] = [7, 19, 23, 41, 57];
// The default gate exercises the same event/payload assertions over two years
// with high mortality, so death/rollover/terminal settlement do not require
// simulating decades. The original full-lifetime experiment remains explicit.
fn long_parity() -> bool {
    std::env::var("MERRILLFRONT_LONG_PARITY").as_deref() == Ok("1")
}

fn snapshot_month() -> u32 {
    if long_parity() { 173 } else { 17 }
}

const FIXTURE_BASE: &str = "crates/plan-loader/tests/fixtures/kernel_two_member.yaml";
const FIXTURE_OVERLAY: &str = "crates/plan-loader/tests/fixtures/kernel_two_member_overlay.yaml";

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn tpaw_params() -> TpawParams {
    let trial: testkit::TrialJson = serde_json::from_str(TRIAL_JSON).expect("parse trial");
    serde_json::from_value(trial.params).expect("parse TpawParams")
}

fn tpaw(plan_log: &EventLog) -> TpawStrategy {
    TpawStrategy::from_params(tpaw_params(), plan_log, &PreferenceSnapshot::default())
        .expect("from_params")
}

fn kaplan_t55(plan_log: &EventLog) -> KaplanBudgetT55 {
    KaplanBudgetT55::from_params(
        KaplanParams::default(),
        plan_log,
        &PreferenceSnapshot::default(),
    )
    .expect("from_params")
}

fn live_chain(anchor: Timestamp) -> JointMCSamplerChain {
    let mut config = CanonicalChainConfig::production(anchor, None);
    if !long_parity() {
        config.mortality =
            sim::canonical_chain::MortalitySpec::InMemory(Box::new(testkit::high_hazard_table()));
    }
    canonical_v3_chain(config).expect("build chain")
}

/// Load `fixture` and append a real account structure at the plan anchor:
/// taxable $1M with one zero-basis lot (alice — every sale is pure gain),
/// RRSP $400k (bob — ordinary-income distributions), cash $100k (alice).
/// Returns (augmented log, account-type map, turns).
fn augmented_fixture(
    fixture: &str,
) -> (EventLog, BTreeMap<AccountId, AccountType>, Vec<Timestamp>) {
    let compiled = load_plan(workspace_root().join(fixture)).expect("load_plan");
    let mut log = compiled.log;
    let alice = *compiled.members.get("alice").expect("alice id");
    let bob = *compiled.members.get("bob").expect("bob id");
    let anchor = log
        .iter()
        .next()
        .map(|env| env.occurred_at)
        .expect("plan log not empty");

    let ingest = Actor::System(SystemActor::InitialPlanIngest);
    let open = |log: &mut EventLog, owner: MemberId, ty: AccountType, amount: i64| -> AccountId {
        let id = AccountId::new();
        log.append(build_account_event(
            &AccountEvent::Opened {
                id,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: ty,
                brokerage: None,
                opened_at: anchor.date(),
                currency: cashflow::CurrencyFacet::Usd,
            },
            EventId::new(),
            anchor,
            ingest.clone(),
        ))
        .unwrap();
        // What the account holds at the opening, not a contribution, so the
        // opening lot's cost can still be restated below.
        log.append(build_account_event(
            &AccountEvent::OpeningCash {
                id,
                amount: Currency::<USD>::new(Decimal::from(amount)),
            },
            EventId::new(),
            anchor,
            ingest.clone(),
        ))
        .unwrap();
        id
    };

    let native_opening = fixture.ends_with("kernel_two_member_opening.yaml");
    let taxable_owner = if native_opening { bob } else { alice };
    let taxable = open(&mut log, taxable_owner, AccountType::Taxable, 1_000_000);
    let rrsp = open(&mut log, bob, AccountType::Rrsp, 400_000);
    let cash = open(&mut log, alice, AccountType::Cash, 100_000);

    let opening_lot = LotId::new();
    // Zero-basis lot in the taxable account: every realized dollar of it is
    // capital gain, so lot fidelity is observable in every Sell/IncomeObserved.
    log.append(build_trade_event(
        &TradeEvent::OpeningLot {
            account: taxable,
            symbol: Symbol::new("STOCKS"),
            lot_id: opening_lot,
            quantity: Quantity::new(Decimal::from(10_000)),
            us_basis: Currency::zero(),
            ca_cost: Currency::zero(),
            market_unit_price: Currency::zero(),
        },
        EventId::new(),
        anchor,
        ingest.clone(),
    ))
    .unwrap();
    if native_opening {
        log.append(build_trade_event(
            &TradeEvent::OpeningLotBasis {
                account: taxable,
                lot_id: opening_lot,
                us_basis: Currency::new(Decimal::ZERO),
                // C$60 a share on 10,000 shares.
                ca_cost: Currency::new(Decimal::from(600_000)),
                market_unit_price: Currency::new(Decimal::from(100)),
                provenance: portfolio::events::OpeningBasisProvenance(
                    "Synthetic CAD basis independent of US; older owner exercises rollover".into(),
                ),
            },
            EventId::new(),
            anchor,
            ingest,
        ))
        .unwrap();
    }

    let account_types = BTreeMap::from([
        (taxable, AccountType::Taxable),
        (rrsp, AccountType::Rrsp),
        (cash, AccountType::Cash),
    ]);

    let horizon_months = if long_parity() {
        tpaw(&log).horizon_months as u32
    } else {
        24
    };
    let turns = monthly_turns(
        (anchor.date().year(), anchor.date().month()),
        horizon_months as usize,
    );
    (log, account_types, turns)
}

/// Payload digest of the read-bearing event families, in log order.
/// Activity markers for the fixtures. Full envelopes are checked separately.
fn tax_event_digest(log: &EventLog) -> Vec<String> {
    log.iter()
        .filter_map(|env| match env.variant.as_str() {
            "CashflowEvent::IncomeObserved" | "CashflowEvent::TaxPaid" => {
                let ev =
                    cashflow::codec::decode_with_valuation(env).expect("decode cashflow event");
                Some(format!("{ev:?}"))
            }
            "TradeEvent::Sell" => {
                match portfolio::codec::trade::decode(env).expect("decode trade event") {
                    TradeEvent::Sell {
                        account,
                        quantity,
                        unit_proceeds,
                        lot_id: _,
                    } => Some(format!("Sell {account:?} {quantity:?} {unit_proceeds:?}")),
                    other => panic!("Sell variant decoded to {other:?}"),
                }
            }
            "AccountEvent::Retitled" => {
                let ev = portfolio::codec::account::decode(env).expect("decode account event");
                Some(format!("{ev:?}"))
            }
            // Recurring-stream family: the overlay-registered
            // DI/annuity streams + sampler streams, ids stripped.
            "CashflowEvent::RecurringIncomeStarted" => {
                match cashflow::codec::decode(env).expect("decode cashflow event") {
                    CashflowEvent::RecurringIncomeStarted {
                        id: _,
                        category,
                        member,
                        amount_per_period,
                        period,
                        start,
                        end,
                        facets,
                    } => Some(format!(
                        "RecIn {category} {member:?} {amount_per_period:?} {period:?} \
                         {start:?} {end:?} {facets:?}"
                    )),
                    other => panic!("RecurringIncomeStarted decoded to {other:?}"),
                }
            }
            "CashflowEvent::RecurringExpenseStarted" => {
                match cashflow::codec::decode(env).expect("decode cashflow event") {
                    CashflowEvent::RecurringExpenseStarted {
                        id: _,
                        category,
                        payer,
                        amount_per_period,
                        period,
                        start,
                        end,
                        facets,
                        ..
                    } => Some(format!(
                        "RecOut {category} {payer:?} {amount_per_period:?} {period:?} \
                         {start:?} {end:?} {facets:?}"
                    )),
                    other => panic!("RecurringExpenseStarted decoded to {other:?}"),
                }
            }
            "CashflowEvent::RecurringIncomeModified" => {
                match cashflow::codec::decode(env).expect("decode cashflow event") {
                    CashflowEvent::RecurringIncomeModified { id: _, change, at } => {
                        Some(format!("RecMod {change:?} {at:?}"))
                    }
                    other => panic!("RecurringIncomeModified decoded to {other:?}"),
                }
            }
            "CashflowEvent::RecurringIncomeStopped" => {
                match cashflow::codec::decode(env).expect("decode cashflow event") {
                    CashflowEvent::RecurringIncomeStopped { id: _, at, .. } => {
                        Some(format!("RecStop {at:?}"))
                    }
                    other => panic!("RecurringIncomeStopped decoded to {other:?}"),
                }
            }
            // Materialized overlay action envelopes: full
            // decoded payloads — funding trades, premium debits, the
            // death-benefit credit, stream registrations.
            "Action::Trade"
            | "Action::ExogenousDebit"
            | "Action::ExogenousCredit"
            | "Action::RegisterCashflowStream" => {
                let ev = sim::action::codec::decode(env).expect("decode action event");
                Some(format!("{ev:?}"))
            }
            _ => None,
        })
        .collect()
}

fn count_variant(digest: &[String], needle: &str) -> usize {
    digest.iter().filter(|d| d.contains(needle)).count()
}

/// Run both sampling modes over every seed with per-path strategies from
/// `make_strategy` and rewriters from `make_rw` (same config, fresh per
/// path) and assert the full parity contract. Returns the concatenated
/// digests for arm-specific activity assertions.
fn assert_full_fidelity_parity<St, R>(
    label: &str,
    fixture: &str,
    forensic: bool,
    make_strategy: impl Fn(&EventLog) -> St,
    make_rw: impl Fn(&BTreeMap<AccountId, AccountType>) -> R,
) -> Vec<String>
where
    St: Strategy,
    R: ActionRewriter,
{
    parity_on_books(label, Some(true), fixture, forensic, make_strategy, make_rw)
}

/// [`assert_full_fidelity_parity`], each runner keeping its paths' lots on
/// the proved books as `books` asks: `Some(true)`, the default, each sale
/// taxed on the books' gain; `None`, no books.
fn parity_on_books<St, R>(
    label: &str,
    books: Option<bool>,
    fixture: &str,
    forensic: bool,
    // Built once per mode from the fixture's OWN compiled log —
    // `load_plan` mints fresh ids per call, so everything must come from
    // the same compile.
    make_strategy: impl Fn(&EventLog) -> St,
    // Built per path from the fixture's OWN account-type map.
    make_rw: impl Fn(&BTreeMap<AccountId, AccountType>) -> R,
) -> Vec<String>
where
    St: Strategy,
    R: ActionRewriter,
{
    let (plan_log, types, turns) = augmented_fixture(fixture);
    let anchor = turns[0];

    let start = Instant::now();
    let capture = ReplayChain::capture(live_chain(anchor), &plan_log, &turns, &SEEDS);
    let capture_ms = start.elapsed().as_secs_f64() * 1e3 / SEEDS.len() as f64;

    // Construct the opening once. A cash balance with no recorded lots
    // receives a fresh synthetic lot ID when holdings are projected.
    let opening = sim::opening_sales::initial_state(&plan_log, Some(anchor.date()), None).unwrap();
    let live_runner = || {
        let runner = MCRunner::with_strategy_and_portfolio(
            live_chain(anchor),
            make_strategy(&plan_log),
            turns.clone(),
            opening.clone(),
        )
        .with_snapshot_months([snapshot_month()]);
        match books {
            Some(realize) => runner.with_proved_books(realize),
            None => runner.without_proved_books(),
        }
    };
    let live = live_runner();
    // Isolate the cost and effects of logging from those of replay.
    let compact = (!forensic).then(|| live_runner().with_compact_trade_log());
    let mut compact_time = 0.0;

    let mut replay =
        MCRunner::with_strategy_and_portfolio(capture, make_strategy(&plan_log), turns, opening)
            .with_snapshot_months([snapshot_month()]);
    if !forensic {
        replay = replay.with_compact_trade_log();
    }
    replay = match books {
        Some(realize) => replay.with_proved_books(realize),
        None => replay.without_proved_books(),
    };

    let (mut live_time, mut replay_time) = (0.0f64, 0.0f64);
    let mut all_digests: Vec<String> = Vec::new();
    let mut deaths_seen = 0usize;

    for seed in SEEDS {
        let mut rw_live = make_rw(&types);
        let t0 = Instant::now();
        let o = live
            .run_path_with_rewriter(&plan_log, seed, &mut rw_live)
            .unwrap();
        live_time += t0.elapsed().as_secs_f64();

        let mut rw_replay = make_rw(&types);
        let t1 = Instant::now();
        let k = replay
            .run_path_with_rewriter(&plan_log, seed, &mut rw_replay)
            .unwrap();
        replay_time += t1.elapsed().as_secs_f64();

        deaths_seen += o
            .log
            .iter()
            .filter(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
            .count();

        let mut replayed = k.log.iter();
        for event in o.log.iter().enumerate().filter_map(|(i, e)| {
            (i < plan_log.len() || forensic || e.variant != "TradeEvent::Sell").then_some(e)
        }) {
            assert_eq!(
                Some(event),
                replayed.next(),
                "[{label}] {} mismatch (seed {seed})",
                event.variant
            );
        }
        assert!(
            replayed.next().is_none(),
            "[{label}] extra replay event (seed {seed})"
        );
        let activity = tax_event_digest(&k.log);

        let mut so = CompletedPathScratch::new();
        let vo = live.view_for_completed_path(&o, &mut so);
        let po = score_path(&vo);
        let mut sk = CompletedPathScratch::new();
        let vk = replay.view_for_completed_path(&k, &mut sk);
        let pk = score_path(&vk);
        if let Some(compact) = &compact {
            let mut rw = make_rw(&types);
            let start = Instant::now();
            let result = compact
                .run_path_with_rewriter(&plan_log, seed, &mut rw)
                .unwrap();
            compact_time += start.elapsed().as_secs_f64();
            assert!(
                result.log.iter().eq(k.log.iter()),
                "[{label}] compact live log differs (seed {seed})"
            );
            assert_eq!(
                result.portfolio_state, k.portfolio_state,
                "[{label}] compact live portfolio differs (seed {seed})"
            );
            let mut scratch = CompletedPathScratch::new();
            assert_eq!(
                score_path(&compact.view_for_completed_path(&result, &mut scratch)),
                pk
            );
        }

        assert_eq!(
            po, pk,
            "[{label}] PathScore mismatch (seed {seed}):\n live: {po:?}\n replay: {pk:?}"
        );
        assert_eq!(
            o.portfolio_state.total_balance().to_bits(),
            k.portfolio_state.total_balance().to_bits(),
            "[{label}] terminal balance differs (seed {seed})"
        );

        assert_eq!(
            o.portfolio_state.accounts().count(),
            k.portfolio_state.accounts().count(),
            "[{label}] terminal account count differs (seed {seed})"
        );
        for (id, expected) in o.portfolio_state.accounts() {
            assert_eq!(
                k.portfolio_state.account(id),
                Some(expected),
                "[{label}] terminal account {id:?} differs (seed {seed})"
            );
        }
        all_digests.extend(activity);
    }

    assert!(
        deaths_seen > 0,
        "[{label}] no in-horizon deaths across {} seeds — death handling untested",
        SEEDS.len()
    );
    eprintln!(
        "[{label}] live {:.3} ms/path | replay {:.3} ms/path | capture {capture_ms:.3} ms/path ({} seeds, {} tax events)",
        live_time * 1e3 / SEEDS.len() as f64,
        replay_time * 1e3 / SEEDS.len() as f64,
        SEEDS.len(),
        all_digests.len()
    );
    if compact.is_some() {
        eprintln!(
            "[{label}] live compact {:.3} ms/path",
            compact_time * 1e3 / SEEDS.len() as f64
        );
    }
    all_digests
}

/// The production tax-aware rewriter chain — the same config the canonical
/// campaigns run (`SequencerKind::TaxAware`).
fn tax_chain(
    types: &BTreeMap<AccountId, AccountType>,
) -> ChainedRewriter<SequencerRewriter<TaxAwareSequencer>, TaxSettlementRewriter> {
    ChainedRewriter::new(
        SequencerRewriter::new(TaxAwareSequencer::new(types.clone()), types.clone()),
        TaxSettlementRewriter::new(
            types.clone(),
            BTreeMap::new(),
            UsCapitalLossCarryover::new(Currency::zero(), Currency::zero()),
        ),
    )
}

/// v2a: lot / realization / rollover / deemed-disposition fidelity, no tax
/// rewriters in the loop.
#[test]
fn kernel_full_fidelity_matches_oracle_identity_rewriter() {
    // Forensic arm: the replayed per-lot Sell trail must equal the live's.
    let digests =
        assert_full_fidelity_parity("identity/forensic", FIXTURE_BASE, true, tpaw, |_| {
            IdentityRewriter
        });

    // The gate must not pass vacuously: realization, gains and rollover all
    // have to fire somewhere across the seed set.
    assert!(count_variant(&digests, "Sell ") > 0, "no Sell realized");
    assert!(
        count_variant(&digests, "realized_gain") > 0,
        "no realized-gain income line"
    );
    assert!(
        count_variant(&digests, "Retitled") > 0,
        "no spousal rollover fired"
    );

    // Default (score-complete) arm: Sells skipped, everything read-bearing
    // still exact.
    assert_full_fidelity_parity("identity/score-complete", FIXTURE_BASE, false, tpaw, |_| {
        IdentityRewriter
    });
}

/// v2b: the production tax-aware rewriter chain end-to-end — sequencing,
/// January + terminal settlements, the ExogenousDebit realization loop.
#[test]
fn kernel_full_fidelity_matches_oracle_tax_settlement() {
    let digests =
        assert_full_fidelity_parity("tax-settlement", FIXTURE_BASE, false, tpaw, tax_chain);

    assert!(
        count_variant(&digests, "TaxPaid") > 0,
        "no settlement debit fired — the tax arm is vacuous"
    );
    assert!(
        count_variant(&digests, "deemed_disposition") > 0,
        "no deemed disposition across the seed set"
    );
}

/// Without the proved books (each sale taxed on the floating-point book's
/// gain, for comparison), every tax event, the score and the terminal
/// balance still match.
#[test]
fn kernel_without_the_proved_books_matches_oracle() {
    let digests = parity_on_books(
        "tax-settlement/no-books",
        None,
        FIXTURE_BASE,
        false,
        tpaw,
        tax_chain,
    );
    assert!(
        count_variant(&digests, "deemed_disposition") > 0,
        "no deemed disposition across the seed set"
    );
}

#[test]
fn kernel_opening_tax_year_and_refund_match_oracle() {
    let digests = assert_full_fidelity_parity(
        "opening-tax-year",
        "crates/plan-loader/tests/fixtures/kernel_two_member_opening.yaml",
        false,
        tpaw,
        tax_chain,
    );
    assert!(
        digests.iter().any(|event| event.contains("TaxRefund")),
        "refund arm must execute"
    );
    for marker in [
        "RealizedGainCA",
        "RealizedLTCGUS",
        "Retitled",
        "deemed_disposition",
    ] {
        assert!(
            digests.iter().any(|event| event.contains(marker)),
            "missing native-basis parity arm: {marker}"
        );
    }
}

/// v2a + v2b for the Kaplan budget arm (ADR 0122, tk 7q3vr8): a base
/// Withdrawal/Allocation emitter like tpaw, so parity runs the same two
/// configs — forensic identity (per-lot trail through the Kaplan fold) and
/// the production tax-settlement chain.
#[test]
fn kernel_base_kaplan_matches_oracle() {
    let digests = assert_full_fidelity_parity(
        "kaplan/identity-forensic",
        FIXTURE_BASE,
        true,
        kaplan_t55,
        |_| IdentityRewriter,
    );
    assert!(count_variant(&digests, "Sell ") > 0, "no Sell realized");

    let digests = assert_full_fidelity_parity(
        "kaplan/tax-settlement",
        FIXTURE_BASE,
        false,
        kaplan_t55,
        tax_chain,
    );
    assert!(
        count_variant(&digests, "TaxPaid") > 0,
        "no settlement debit fired — the Kaplan tax arm is vacuous"
    );
}

/// v2d, annuity family: the pre-fold funding `Trade` (step 3b), the eager
/// full-life nominal segment laydown with the exclusion-ratio split (3d),
/// the π̄ price-level tail + nwn7 mid-turn re-check, and — on first-death
/// paths after purchase — the J&S survivor re-registration. Forensic so the
/// funding sale's per-lot trail is pinned too.
#[test]
fn kernel_overlay_annuity_matches_oracle() {
    let digests = assert_full_fidelity_parity(
        "overlay/annuity",
        FIXTURE_OVERLAY,
        true,
        |log| {
            // Annuity-overlay replay parity via the retained `WithAnnuity` library
            // combinator. Every annuity STRATEGY was retired (the fraction-dial
            // family in c3z8; annuitize-the-floor in tzfe3v as an informative null
            // — ADR 0083 / study 2026-06-17-annuitize-floor-vs-d1), so the overlay
            // is exercised directly: bare TPAW + a graded SPIA that annuitizes the
            // portfolio at the selected purchase month fires the same overlay seams (pre-fold funding
            // Trade, eager payout laydown, J&S re-registration) this test pins.
            let base =
                TpawStrategy::from_params(tpaw_params(), log, &PreferenceSnapshot::default())
                    .expect("tpaw base from_params");
            let annuity = annuity_from_params(
                SpiaProduct::Graded,
                AnnuityParams {
                    purchase_month_offset: if long_parity() { 60.0 } else { 3.0 },
                    annuitization_fraction: 1.0,
                    currency: CurrencyFacet::Usd,
                    floor_responsiveness_k: 0.0,
                },
                log,
            )
            .expect("annuity build");
            WithAnnuity::new(base, annuity)
        },
        tax_chain,
    );

    assert!(
        count_variant(&digests, "Trade(") > 0,
        "no annuity funding trade fired"
    );
    assert!(
        count_variant(&digests, "RegisterCashflowStream") > 0,
        "no annuity registration fired"
    );
    assert!(
        count_variant(&digests, "annuity_payout") > 0,
        "no eager annuity payout segment laid down"
    );
}

/// v2d, life family: the monthly premium `ExogenousDebit` and the
/// death-benefit `ExogenousCredit`. Permanent policy on the PARTNER (bob,
/// the older member) so the proceeds credit fires within the horizon on
/// most paths.
#[test]
fn kernel_overlay_life_matches_oracle() {
    let digests = assert_full_fidelity_parity(
        "overlay/perm-life-partner",
        FIXTURE_OVERLAY,
        false,
        |log| {
            // Repointed off the (deleted) TpawPermLifePartner arm onto the KEPT
            // WithLifeInsurance combinator — the arm was a thin newtype over this
            // exact construction (TpawAllocationWithPlanSchedule base + a Permanent
            // policy on the Partner). Exercises the life premium/proceeds tax legs.
            let base = TpawAllocationWithPlanSchedule::from_params(
                tpaw_params(),
                log,
                &PreferenceSnapshot::default(),
            )
            .expect("tpaw base from_params");
            let life = life_from_params(
                LifeProduct::Permanent { cash_value: false },
                InsureWhom::Partner,
                LifeParams {
                    coverage: 1_000_000.0,
                },
                log,
            )
            .expect("life from_params");
            WithLifeInsurance::new(base, life)
        },
        tax_chain,
    );

    assert!(
        count_variant(&digests, "InsurancePremium") > 0,
        "no life premium debit fired"
    );
    assert!(
        count_variant(&digests, "InsuranceProceeds") > 0,
        "no death-benefit credit fired across the seed set"
    );
}

/// v2d, DI alone (the `tpaw-with-di` campaign entry): isolates the DI
/// overlay — premium debits every in-force turn and, on paths where the
/// disability hazard fires, the benefit/waiver `RegisterCashflowStream`s —
/// without the hedge's portfolio shadowing.
#[test]
fn kernel_overlay_di_matches_oracle() {
    let digests = assert_full_fidelity_parity(
        "overlay/di",
        FIXTURE_OVERLAY,
        false,
        |log| {
            TpawWithDisabilityInsurance::from_params(
                tpaw_params(),
                log,
                &PreferenceSnapshot::default(),
            )
            .expect("di from_params")
        },
        tax_chain,
    );

    assert!(
        count_variant(&digests, "InsurancePremium") > 0,
        "no DI premium debit fired"
    );
}
