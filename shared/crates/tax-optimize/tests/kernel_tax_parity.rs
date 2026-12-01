//! Kernel-v2 full-fidelity parity gate (ADR 0073, beads ntk4 + wjur + b7dq).
//!
//! Contract: `KernelRunner::run_path_with_rewriter` over a captured
//! `FrozenDriver` must produce — against `MCRunner::run_path_with_rewriter`
//! with the live production chain, same strategy, same seed, same rewriter
//! config — equal `PathScore`, bitwise-equal terminal balance, AND
//! payload-equal sequences of every read-bearing event family:
//! `TradeEvent::Sell` (lot math), `CashflowEvent::IncomeObserved`
//! (LTCG/STCG, deferred distributions, deemed disposition),
//! `AccountEvent::Retitled` (spousal rollover), `CashflowEvent::TaxPaid`
//! (settlement debit), the recurring-stream family (the overlay-registered
//! DI/annuity streams + every sampler stream; `RecurringId`s stripped — they
//! are counter-minted and the two backends' counters legitimately tick
//! differently) and the materialized overlay action envelopes
//! (`Action::Trade` / `ExogenousDebit` / `ExogenousCredit` /
//! `RegisterCashflowStream`). `path_tax_totals` is a pure fold of a subset
//! of these families, so payload parity here implies report parity
//! downstream.
//!
//! Fixtures: the two-member kernel-parity household augmented with a REAL
//! account structure (taxable with a zero-basis lot → every realization
//! carries gain; an RRSP → ordinary-income distributions; cash). The
//! overlay arms use the `_overlay` sibling fixture, which adds a configured
//! DI product (alice) and a CAD-denominated essential (the FX-hedge bucket
//! sizes off native-CAD essentials).
//!
//! Arms:
//! - `IdentityRewriter` — isolates the kernel's lot / realization /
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
//! Sell payloads are compared WITHOUT `lot_id`: rebalance-minted lots take
//! their `LotId` from the per-path event-id counter, whose tick sequence
//! legitimately differs between backends (the oracle's counter also ticks
//! for live sampler emissions). Quantities + proceeds pin the math.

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
    ActionRewriter, CanonicalChainConfig, IdentityRewriter, KernelRunner, PortfolioState,
    ReplayChain, canonical_v3_chain,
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
        log.append(build_account_event(
            &AccountEvent::Contributed {
                id,
                amount: Currency::<USD>::new(Decimal::from(amount)),
                source: None,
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
        &TradeEvent::Buy {
            account: taxable,
            symbol: Symbol::new("STOCKS"),
            lot_id: opening_lot,
            quantity: Quantity::new(Decimal::from(10_000)),
            unit_cost: Currency::new(Decimal::ZERO),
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
                us_per_unit: Currency::new(Decimal::ZERO),
                ca_per_unit: Currency::new(Decimal::from(60)),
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
/// `Sell.lot_id` and every `RecurringId` are excluded (counter-minted; the
/// two backends' counters legitimately tick differently — see module docs);
/// everything else is the full decoded payload.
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
            // Recurring-stream family (kernel v2d): the overlay-registered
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
            // Materialized overlay action envelopes (kernel v2d): full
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

/// Run both backends over every seed with per-path strategies from
/// `make_strategy` and rewriters from `make_rw` (same config, fresh per
/// path) and assert the full parity contract. Returns the concatenated
/// digests for arm-specific activity assertions.
fn assert_full_fidelity_parity<St, R>(
    label: &str,
    fixture: &str,
    // `true`: the strategy emits overlay actions — the kernel runs with
    // `with_overlay_seams()` (lots-bearing views + the 3b–3d seams).
    overlay_seams: bool,
    // `true`: kernel emits the forensic per-lot Sell trail and the digests
    // (Sells included) must match the oracle's exactly. `false`: the
    // kernel's default score-complete log — Sells are excluded from BOTH
    // digests before comparison (the kernel legitimately skips them), and
    // everything read-bearing must still match.
    kernel_forensic: bool,
    // Built once per backend from the fixture's OWN compiled log —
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

    let capture = ReplayChain::capture(live_chain(anchor), &plan_log, &turns, &SEEDS);

    let oracle = MCRunner::with_strategy_from_log(
        live_chain(anchor),
        make_strategy(&plan_log),
        turns.clone(),
        &plan_log,
    )
    .expect("oracle from log")
    .with_snapshot_months([snapshot_month()]);

    // Kernel initial portfolio: the SAME projections `with_strategy_from_log`
    // performs.
    let holdings = events::project(&plan_log, &portfolio::HoldingsProjection, None)
        .expect("holdings projection");
    let accounts = events::project(&plan_log, &portfolio::AccountProjection, None)
        .expect("account projection");
    let initial_portfolio = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
    let mut kernel = KernelRunner::new(make_strategy(&plan_log), turns.clone(), initial_portfolio)
        .with_snapshot_months([snapshot_month()]);
    if kernel_forensic {
        kernel = kernel.with_forensic_sells();
    }
    if overlay_seams {
        kernel = kernel.with_overlay_seams();
    }

    let (mut oracle_time, mut kernel_time) = (0.0f64, 0.0f64);
    let mut all_digests: Vec<String> = Vec::new();
    let mut deaths_seen = 0usize;

    for driver in capture.drivers() {
        let seed = driver.seed;

        let mut rw_o = make_rw(&types);
        let t0 = Instant::now();
        let o = oracle.run_path_with_rewriter(&plan_log, seed, &mut rw_o);
        oracle_time += t0.elapsed().as_secs_f64();

        let mut rw_k = make_rw(&types);
        let t1 = Instant::now();
        let k = kernel.run_path_with_rewriter(&plan_log, driver, &mut rw_k);
        kernel_time += t1.elapsed().as_secs_f64();

        deaths_seen += o
            .log
            .iter()
            .filter(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
            .count();

        let strip_sells = |d: Vec<String>| -> Vec<String> {
            if kernel_forensic {
                d
            } else {
                d.into_iter().filter(|x| !x.starts_with("Sell ")).collect()
            }
        };
        let digest_o = strip_sells(tax_event_digest(&o.log));
        let digest_k = strip_sells(tax_event_digest(&k.log));
        assert_eq!(
            digest_o.len(),
            digest_k.len(),
            "[{label}] tax-event count mismatch (seed {seed}): oracle {} vs kernel {}",
            digest_o.len(),
            digest_k.len()
        );
        for (i, (a, b)) in digest_o.iter().zip(digest_k.iter()).enumerate() {
            assert_eq!(
                a, b,
                "[{label}] tax-event payload mismatch (seed {seed}, position {i})"
            );
        }

        let mut so = CompletedPathScratch::new();
        let vo = oracle.view_for_completed_path(&o, &mut so);
        let po = score_path(&vo);
        let mut sk = CompletedPathScratch::new();
        let vk = oracle.view_for_completed_path(&k, &mut sk);
        let pk = score_path(&vk);
        assert_eq!(
            po, pk,
            "[{label}] PathScore mismatch (seed {seed}):\n oracle: {po:?}\n kernel: {pk:?}"
        );
        assert_eq!(
            o.portfolio_state.total_balance().to_bits(),
            k.portfolio_state.total_balance().to_bits(),
            "[{label}] terminal balance differs (seed {seed})"
        );

        all_digests.extend(digest_o);
    }

    assert!(
        deaths_seen > 0,
        "[{label}] no in-horizon deaths across {} seeds — death handling untested",
        SEEDS.len()
    );
    eprintln!(
        "[{label}] oracle {:.1} ms/path | kernel {:.1} ms/path | {:.1}x ({} seeds, {} tax events)",
        oracle_time * 1e3 / SEEDS.len() as f64,
        kernel_time * 1e3 / SEEDS.len() as f64,
        oracle_time / kernel_time,
        SEEDS.len(),
        all_digests.len()
    );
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
    // Forensic arm: the kernel's per-lot Sell trail must equal the oracle's.
    let digests =
        assert_full_fidelity_parity("identity/forensic", FIXTURE_BASE, false, true, tpaw, |_| {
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
    assert_full_fidelity_parity(
        "identity/score-complete",
        FIXTURE_BASE,
        false,
        false,
        tpaw,
        |_| IdentityRewriter,
    );
}

/// v2b: the production tax-aware rewriter chain end-to-end — sequencing,
/// January + terminal settlements, the ExogenousDebit realization loop.
#[test]
fn kernel_full_fidelity_matches_oracle_tax_settlement() {
    let digests = assert_full_fidelity_parity(
        "tax-settlement",
        FIXTURE_BASE,
        false,
        false,
        tpaw,
        tax_chain,
    );

    assert!(
        count_variant(&digests, "TaxPaid") > 0,
        "no settlement debit fired — the tax arm is vacuous"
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
/// the production tax-settlement chain. This is the ADR 0073 gate behind
/// the `kaplan-b-*` registry entries' `KernelEligibility::Base`.
#[test]
fn kernel_base_kaplan_matches_oracle() {
    let digests = assert_full_fidelity_parity(
        "kaplan/identity-forensic",
        FIXTURE_BASE,
        false,
        true,
        kaplan_t55,
        |_| IdentityRewriter,
    );
    assert!(count_variant(&digests, "Sell ") > 0, "no Sell realized");

    let digests = assert_full_fidelity_parity(
        "kaplan/tax-settlement",
        FIXTURE_BASE,
        false,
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
        true,
        |log| {
            // Annuity-overlay kernel parity via the retained `WithAnnuity` library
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
        true,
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
        true,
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
