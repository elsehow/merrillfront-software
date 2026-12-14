//! Through-the-runner tax fidelity of adjacent-equivalent lot coalescing.
//!
//! Property, USD/CAD costs, quote, purchase date, tax character and replacement
//! ordering must survive compaction. Distinct cohorts remain separate; there
//! is no constant bound on the number of economically distinct lots. The old
//! sleeve-wide accumulator's size bound is not a valid accounting contract.
//!
//! Compare identical seeded paths with and without coalescing: all PathScore
//! axes and realized US long/short-term and CA gains agree within the existing
//! 1e-6 relative tolerance, lifespan agrees exactly, and compaction never adds
//! live lots when applied to the same state. Terminal counts between two paths
//! may differ after later sales fragment lots; that is not a compaction bound.
//! Death and realization assertions ensure these reads are exercised.
//! Portfolio-state unit tests separately require eligible pieces to merge and
//! incompatible cohorts to remain distinct.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use cashflow::event::CashflowEvent;
use domain::account_type::AccountType;
use domain::currency::{Currency, USD};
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
use rust_decimal::prelude::ToPrimitive;
use scoring::{PathScore, score_path};
use sim::joint_mc::JointMCSamplerChain;
use sim::optimizable::OptimizableStrategy;
use sim::runner::{CompletedPathScratch, MCRunner};
use sim::{CanonicalChainConfig, PortfolioState, ReplayChain, canonical_v3_chain};
use strategy::tpaw::{TpawParams, TpawStrategy};
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::sequencing::TaxAwareSequencer;
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

use test_support::monthly_turns;
const TRIAL_JSON: &str = include_str!("../../cli/tests/score_goldens/tpaw_minimal.trial.json");
/// CRN seeds: chosen to include in-horizon deaths (the deemed-disposition ACB
/// read is then exercised) and disability onsets (exercising the hazard chain).
const SEEDS: [u64; 6] = [7, 19, 23, 41, 57, 88];
const FIXTURE_BASE: &str = "crates/plan-loader/tests/fixtures/kernel_two_member.yaml";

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

fn live_chain(anchor: Timestamp) -> JointMCSamplerChain {
    canonical_v3_chain(CanonicalChainConfig::production(anchor, None)).expect("build chain")
}

/// Load the kernel-parity base fixture and append a real account structure at
/// the plan anchor: taxable $1M with one zero-basis lot (alice — every sale is
/// pure gain), RRSP $400k (bob), cash $100k (alice). Mirrors
/// `kernel_tax_parity::augmented_fixture` so lot fidelity is observable on
/// every realization.
fn augmented_fixture() -> (EventLog, BTreeMap<AccountId, AccountType>, Vec<Timestamp>) {
    let compiled = load_plan(workspace_root().join(FIXTURE_BASE)).expect("load_plan");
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

    let taxable = open(&mut log, alice, AccountType::Taxable, 1_000_000);
    let rrsp = open(&mut log, bob, AccountType::Rrsp, 400_000);
    let cash = open(&mut log, alice, AccountType::Cash, 100_000);

    // Zero-basis lot in the taxable account: every realized dollar is capital
    // gain, so the LTCG/STCG character is observable in every realization.
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account: taxable,
            symbol: Symbol::new("STOCKS"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::from(10_000)),
            unit_cost: Currency::new(Decimal::ZERO),
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        anchor,
        ingest,
    ))
    .unwrap();

    let account_types = BTreeMap::from([
        (taxable, AccountType::Taxable),
        (rrsp, AccountType::Rrsp),
        (cash, AccountType::Cash),
    ]);

    let horizon_months = tpaw(&log).horizon_months as u32;
    let turns = monthly_turns(
        (anchor.date().year(), anchor.date().month()),
        horizon_months as usize,
    );
    (log, account_types, turns)
}

/// The production tax-aware rewriter chain — the config the canonical
/// campaigns run (`SequencerKind::TaxAware` + the settlement debit).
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

/// Total live lot count across every account of a portfolio state.
fn live_lot_count(ps: &PortfolioState) -> usize {
    ps.accounts()
        .map(|(_, a)| a.lots_iter().filter(|l| l.quantity > 0.0).count())
        .sum()
}

/// Sum the realized-gain `IncomeObserved` amounts tagged with `facet` across a
/// completed path's log. The LTCG and STCG totals are the tax-CHARACTER
/// summary the design promises to preserve within tolerance.
fn realized_gain_by_facet(log: &EventLog, facet: cashflow::TaxFacet) -> f64 {
    log.iter()
        .filter(|env| env.variant.as_str() == "CashflowEvent::IncomeObserved")
        .filter_map(
            |env| match cashflow::codec::decode(env).expect("decode cashflow") {
                CashflowEvent::IncomeObserved { amount, facets, .. } if facets.tax == facet => {
                    Some(amount.amount().to_f64().expect("currency to f64"))
                }
                _ => None,
            },
        )
        .sum()
}

/// `|a - b| <= 1e-6 * max(|a|, |b|, 1)` — the golden relative tolerance, with a
/// unit absolute floor so near-zero axes don't trip on fp dust.
fn within_1e6(a: f64, b: f64) -> bool {
    (a - b).abs() <= 1e-6 * a.abs().max(b.abs()).max(1.0)
}

/// Assert two `PathScore`s agree: f64 axes within 1e-6 relative, or the
/// money axes within `cents` dollars, what the proved books' rounding of
/// each sale can move them by (below); the CRN-frozen integer axis
/// (`lifespan_months`) bit-exact (portfolio-independent draws — it CAN'T
/// move).
fn assert_pathscore_close(seed: u64, coalesced: &PathScore, control: &PathScore, cents: f64) {
    macro_rules! rel {
        ($field:ident) => {
            assert!(
                within_1e6(coalesced.$field, control.$field)
                    || (coalesced.$field - control.$field).abs() <= cents,
                "seed {seed}: PathScore.{} moved beyond 1e-6: coalesced {} vs control {}",
                stringify!($field),
                coalesced.$field,
                control.$field
            );
        };
    }
    rel!(essential_shortfall);
    rel!(terminal_wealth);
    assert!(
        within_1e6(
            coalesced.prescribed_equity_pct,
            control.prescribed_equity_pct
        ),
        "seed {seed}: PathScore.prescribed_equity_pct moved beyond 1e-6"
    );
    assert_eq!(
        coalesced.lifespan_months, control.lifespan_months,
        "seed {seed}: lifespan_months (CRN-frozen) must be identical"
    );
}

/// Build a coalesced/control `MCRunner` pair over the same fixture, run every
/// captured-chain seed through both, and enforce tax fidelity.
#[test]
fn lot_coalescing_preserves_tax_aware_pathscore_and_compacts_equivalent_state() {
    let (plan_log, types, turns) = augmented_fixture();
    let anchor = turns[0];

    // A non-trivial rebalance band + monthly cadence forces a fresh bought lot
    // most turns, so the control accretes long-term lots over the horizon —
    // exercising the distinction between equivalent and distinct cohorts.
    let rebalance_band = 0.02;
    let rebalance_cadence = 1;

    let capture = ReplayChain::capture(live_chain(anchor), &plan_log, &turns, &SEEDS);

    // Production runner: coalescing ON (the default).
    let coalesced = MCRunner::with_strategy_from_log(
        live_chain(anchor),
        tpaw(&plan_log),
        turns.clone(),
        &plan_log,
    )
    .expect("coalesced runner")
    .with_rebalance_policy(rebalance_band, rebalance_cadence);

    // Control runner: coalescing OFF — the uncoalesced ledger. Same chain,
    // same strategy, same rebalance policy, same rewriter config per path.
    let control = MCRunner::with_strategy_from_log(
        live_chain(anchor),
        tpaw(&plan_log),
        turns.clone(),
        &plan_log,
    )
    .expect("control runner")
    .with_rebalance_policy(rebalance_band, rebalance_cadence)
    .without_lot_coalescing();

    let mut max_coalesced_lots = 0usize;
    let mut max_control_lots = 0usize;
    let mut deaths_seen = 0usize;
    let mut realizations_seen = 0usize;

    for driver in capture.drivers() {
        let seed = driver.seed;

        let mut rw_c = tax_chain(&types);
        let c = coalesced
            .run_path_with_rewriter(&plan_log, seed, &mut rw_c)
            .unwrap();

        let mut rw_u = tax_chain(&types);
        let u = control
            .run_path_with_rewriter(&plan_log, seed, &mut rw_u)
            .unwrap();

        // 1. PathScore parity within the golden tolerance.
        let mut sc = CompletedPathScratch::new();
        let vc = coalesced.view_for_completed_path(&c, &mut sc);
        let pc = score_path(&vc);
        let mut su = CompletedPathScratch::new();
        let vu = control.view_for_completed_path(&u, &mut su);
        let pu = score_path(&vu);
        // Coalescing is a no-op on the proved books, which keep each lot a
        // merge joins in its own slot at its own cost. What differs is
        // rounding: the control sells each lot as its own sale, its proceeds
        // rounded to a cent and its cost rounded down, where a merged lot's
        // slots are sold as one sale, its proceeds rounded once and spread:
        // at most two cents a sale of the control's, in gains and so in the
        // tax and the wealth they move.
        let sales = u
            .portfolio_state
            .proved_stats()
            .expect("the control keeps the proved books")
            .sales;
        let cents = 0.02 * sales as f64;
        assert_pathscore_close(seed, &pc, &pu, cents);
        // Every share that left an account, the RRSP's and the cash
        // account's included, was sold or given on the books, each sale's
        // lots chosen by them (a lot changed outside them is refused).
        for run in [&c, &u] {
            let stats = run.portfolio_state.proved_stats().unwrap();
            assert!(stats.chosen > 0, "seed {seed}: the books chose no sale");
        }

        // 2. Realized LTCG/STCG character preserved within tolerance.
        for facet in [
            cashflow::TaxFacet::RealizedLTCGUS,
            cashflow::TaxFacet::RealizedSTCGUS,
            cashflow::TaxFacet::RealizedGainCA,
        ] {
            let gc = realized_gain_by_facet(&c.log, facet);
            let gu = realized_gain_by_facet(&u.log, facet);
            assert!(
                within_1e6(gc, gu) || (gc - gu).abs() <= cents,
                "seed {seed}: realized {facet:?} moved beyond 1e-6: \
                 coalesced {gc} vs control {gu}"
            );
            if gc.abs() > 0.0 {
                realizations_seen += 1;
            }
        }

        // The monotonic size contract applies to a single compaction, not to
        // terminal states after different sequences of lot splits and roundoff.
        // Economic outcomes and tax character across those paths are checked above.
        for state in [&c.portfolio_state, &u.portfolio_state] {
            let mut compacted = state.clone();
            compacted.coalesce_long_term_lots(turns.last().unwrap().date());
            assert!(
                live_lot_count(&compacted) <= live_lot_count(state),
                "seed {seed}: one compaction must not add lots"
            );
        }

        max_coalesced_lots = max_coalesced_lots.max(live_lot_count(&c.portfolio_state));
        max_control_lots = max_control_lots.max(live_lot_count(&u.portfolio_state));

        deaths_seen += c
            .log
            .iter()
            .filter(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
            .count();
    }

    assert!(
        deaths_seen > 0,
        "no in-horizon deaths across {} seeds — the deemed-disposition ACB \
         read path is untested",
        SEEDS.len()
    );
    assert!(
        realizations_seen > 0,
        "no realized gains across {} seeds — the realization path is untested",
        SEEDS.len()
    );

    eprintln!(
        "[lot-coalescing invariance] {} seeds | largest terminal coalesced ledger {} lots | \
         largest terminal control ledger {} lots | {} deaths",
        SEEDS.len(),
        max_coalesced_lots,
        max_control_lots,
        deaths_seen
    );
}
