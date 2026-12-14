//! THROUGH-THE-RUNNER flex-defense-sleeve tests (kptq3a; sa3m discipline —
//! overlay correctness must be proven through the REAL `MCRunner` + REAL
//! `TpawStrategy` base, not only the identity-fold MockStrategy probes in
//! `flex_sleeve_mechanics.rs`).
//!
//! Runner-level seams exercised here:
//!   (a) N=0 byte-identity: the wrapper with no sleeve runs bit-identical to
//!       bare TPAW over a full path (the machinery-matched control bar) —
//!       terminal portfolio equal account-by-account;
//!   (b) the initial fill flows through the pre-fold `Trade` seam: the funding
//!       sale REALIZES the funding account's embedded LTCG through step-4a
//!       (the sleeve arm realizes MORE LTCG than the N=0 baseline);
//!   (c) the sleeve is a FIXED `Cash`+`Usd` bucket through the runner: across
//!       36 turns of rising markets (never in drawdown after the fill) the
//!       bucket sits exactly at target — the rebalancer's free Cash shuffle is
//!       erased by the per-turn detach/reattach, market growth never accrues
//!       to it, and no draw fires;
//!   (d) wealth sanity: the sleeve arm never ends RICHER than the N=0
//!       baseline in an up-only market (the sleeve is a return drag, not a
//!       wealth mint — the conservation bar at runner level).
//!
//! Drawdown-gate dynamics (draw on crash, refill only at a new high) are
//! deterministic-by-construction and covered in `flex_sleeve_mechanics.rs`;
//! the block-bootstrap sampler here cannot position a crash month
//! deterministically, so this file uses constant-return series.

use cashflow::event::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, CurrencyFacet as CfCurrencyFacet, FacetBag, PathDependenceFacet,
    SocialInsuranceFacet, TaxFacet,
};
use domain::account_type::AccountType;
use domain::currency::{Currency, USD};
use domain::id::{AccountId, EventId, HouseholdId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::strategy::Strategy;
use sim::{BlockBootstrapSampler, MCRunner};
use std::collections::BTreeSet;
use strategy::flex_sleeve::WithFlexDefenseSleeve;
use strategy::flex_sleeve::policy::{FlexSleevePolicy, SleeveGate};
use strategy::tpaw::strategy::TpawStrategy;
use testkit::{
    MonthlyExpense, append_birthed, append_founded, append_recurring_expense, block1_sampler,
    flat_series, ingest_actor, sampler_actor, tpaw_with, ts,
};

use test_support::monthly_turns;
const START: (i32, u32) = (2026, 1);
const HORIZON: usize = 36;
const FLEX_MONTHLY: i64 = 2_000; // $2,000/mo flex plan (defended)
const SLEEVE_YEARS: f64 = 1.0; // target = 1y × 12 × $2k = $24k

fn actor() -> Actor {
    sampler_actor("flex-sleeve-runner-probe")
}

/// USD Discretionary-tagged (flex) facets — the plan the sleeve defends.
fn usd_flex_facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Discretionary,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: SocialInsuranceFacet::None,
        currency: CfCurrencyFacet::Usd,
    }
}

/// A single-member household + a USD flex expense stream + a Taxable account
/// (SoleOwner) seeded with a LOW-basis STOCKS lot (long-term, all embedded
/// gain) so funding sales / step-4a draws realize LTCG attributed to the
/// owner, so funding sales realize gains through the runner's tax seam.
fn household_log() -> EventLog {
    let mut log = EventLog::in_memory();
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let at = ts(START.0, START.1);
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());
    let account = AccountId::new();
    let ingest = ingest_actor();

    append_founded(&mut log, hh, member, at, &actor());
    append_birthed(
        &mut log,
        member,
        Date::from_ymd(1961, 1, 1).unwrap(),
        Sex::Male,
        at,
        &actor(),
    );
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: account,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
            currency: CfCurrencyFacet::Usd,
        },
        EventId::new(),
        opened,
        ingest.clone(),
    ))
    .unwrap();
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: account,
            amount: Currency::<USD>::new(Decimal::from(1_000_000)),
            source: None,
        },
        EventId::new(),
        opened,
        ingest.clone(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account,
            symbol: Symbol::new("STOCKS"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::from(1_000_000)),
            unit_cost: Currency::new(Decimal::ZERO), // $0 basis → all LTCG
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        opened,
        ingest,
    ))
    .unwrap();

    append_recurring_expense(
        &mut log,
        MonthlyExpense {
            payer: member,
            amount: FLEX_MONTHLY,
            category: "travel",
            start: Date::from_ymd(START.0, START.1, 1).unwrap(),
            end: None,
            facets: usd_flex_facets(),
        },
        at,
        &actor(),
    );
    log
}

/// Constant rising market (stocks +0.6%/mo): after the turn-0 fill the risk
/// index makes a new high every turn, so the drawdown gate never opens.
fn rising_market() -> BlockBootstrapSampler {
    block1_sampler(
        flat_series(0.006, 0.002, 0.02, 0.0),
        ts(START.0, START.1),
        "flex-sleeve-market",
    )
}

fn tpaw_base(id: &str) -> TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        id,
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: 0,
            // Ceiling 0: spend only the plan (no discretionary spend-down) so
            // the portfolio appreciates and realization comparisons are clean.
            discretionary_spending_ceiling: Some(0.0),
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        vec![0.0; HORIZON],
        vec![0.0; HORIZON],
        vec![FLEX_MONTHLY as f64; HORIZON],
    )
}

struct RunOutcome {
    portfolio: sim::PortfolioState,
    ltcg: f64,
}

fn run<St: Strategy>(strategy: St, prior: &EventLog) -> RunOutcome {
    run_inner(strategy, prior, true)
}

/// Run the uncoalesced CONTROL arm (gnkw2b `without_lot_coalescing`) — the
/// post-3m8gmf-fix engine with every credit-minted lot kept distinct, used to
/// pin that turn-end coalescing is value- and basis-invariant.
fn run_control<St: Strategy>(strategy: St, prior: &EventLog) -> RunOutcome {
    run_inner(strategy, prior, false)
}

fn run_inner<St: Strategy>(strategy: St, prior: &EventLog, coalesce: bool) -> RunOutcome {
    let mut runner = MCRunner::with_strategy_from_log(
        rising_market(),
        strategy,
        monthly_turns(START, HORIZON),
        prior,
    )
    .expect("portfolio projects from the seeded log");
    if !coalesce {
        runner = runner.without_lot_coalescing();
    }
    let result = runner.run_path(prior, 7);
    let ltcg = result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                amount.amount().to_f64()
            }
            _ => None,
        })
        .sum();
    RunOutcome {
        portfolio: result.portfolio_state,
        ltcg,
    }
}

fn sleeve_arm(id: &str, gate: SleeveGate) -> WithFlexDefenseSleeve<TpawStrategy> {
    WithFlexDefenseSleeve::new(
        tpaw_base(id),
        Some(FlexSleevePolicy::new(SLEEVE_YEARS, gate)),
    )
}

// ---- (a) N=0 byte-identity through the runner --------------------------------

#[test]
fn n_zero_wrapper_runs_byte_identical_to_bare_tpaw() {
    let log = household_log();
    let bare = run(tpaw_base("probe-bare"), &log);
    let wrapped = run(
        WithFlexDefenseSleeve::new(tpaw_base("probe-bare"), None),
        &log,
    );

    assert_eq!(
        wrapped.portfolio.account_ids().count(),
        bare.portfolio.account_ids().count(),
        "N=0 creates no bucket account"
    );
    // Bit-for-bit terminal wealth (no tolerance — the byte-identity bar).
    assert_eq!(
        wrapped.portfolio.total_balance(),
        bare.portfolio.total_balance(),
        "N=0 wrapper must be byte-identical to bare TPAW through the runner"
    );
    assert_eq!(
        wrapped.ltcg, bare.ltcg,
        "N=0 wrapper realizes identical LTCG to bare TPAW"
    );
}

// ---- (b)+(c)+(d) fill through the tax seam; fixed sleeve; no wealth mint ------

#[test]
fn sleeve_fills_through_tax_seam_and_stays_fixed_at_target() {
    let log = household_log();
    let baseline = run(
        WithFlexDefenseSleeve::new(tpaw_base("probe-tpaw"), None),
        &log,
    );
    let armed = run(
        sleeve_arm("probe-tpaw", SleeveGate::DrawdownContingent),
        &log,
    );

    // The bucket exists, is Cash+Usd+overlay-managed, and sits EXACTLY at
    // target after 36 turns: never in drawdown (rising market) ⇒ no draw; the
    // flex plan is constant ⇒ no further top-up after the turn-0 fill; the
    // rebalancer/market never move it (detach/reattach fixedness).
    let target = SLEEVE_YEARS * 12.0 * FLEX_MONTHLY as f64;
    let bucket: Vec<_> = armed
        .portfolio
        .accounts()
        .filter(|(_, a)| a.account_type == AccountType::Cash)
        .collect();
    assert_eq!(bucket.len(), 1, "exactly one sleeve bucket account");
    let (_, b) = bucket[0];
    assert_eq!(b.currency, domain::currency::CurrencyFacet::Usd);
    assert!(b.overlay_managed);
    assert!(
        (b.balance() - target).abs() < 1.0,
        "sleeve fixed at target {target} through 36 turns: got {}",
        b.balance()
    );

    // (b) The fill's funding sale realized embedded LTCG through the pre-fold
    // trade seam (step-4a): the armed run realizes MORE LTCG than baseline.
    assert!(
        armed.ltcg > baseline.ltcg + 1.0,
        "the sleeve fill must realize LTCG through the tax seam: \
         armed={:.2} baseline={:.2}",
        armed.ltcg,
        baseline.ltcg
    );

    // (d) No wealth minting at runner level: holding a cash sleeve in a
    // rising market is a return DRAG — the armed arm must not end richer.
    assert!(
        armed.portfolio.total_balance() <= baseline.portfolio.total_balance() + 1e-6,
        "sleeve arm must not out-earn the baseline in an up-only market: \
         armed={:.2} baseline={:.2}",
        armed.portfolio.total_balance(),
        baseline.portfolio.total_balance()
    );
}

// ---- unconditional control through the runner ---------------------------------

#[test]
fn unconditional_control_pays_flex_from_sleeve_every_turn() {
    let log = household_log();
    let armed = run(sleeve_arm("probe-tpaw-u", SleeveGate::Unconditional), &log);

    // The unconditional sleeve draws the flex every turn and refills to
    // target every turn — so it also ends at target, but its refill sales
    // churn the funding account monthly. The bucket must still be fixed at
    // target (draw + refill are value-stationary).
    let target = SLEEVE_YEARS * 12.0 * FLEX_MONTHLY as f64;
    let bucket_balance: f64 = armed
        .portfolio
        .accounts()
        .filter(|(_, a)| a.account_type == AccountType::Cash)
        .map(|(_, a)| a.balance())
        .sum();
    assert!(
        (bucket_balance - target).abs() < 1.0,
        "unconditional sleeve stays at target {target}: got {bucket_balance}"
    );

    // 3m8gmf regression (through the runner): the credit-back fires EVERY
    // turn on this arm, and it must not step up the taxable account's basis —
    // the embedded $0-basis gain survives all 36 covered months. Pre-fix the
    // first covered turn's `reseed_sleeves` erased it.
    //
    // gnkw2b: turn-end long-term lot coalescing merges the original $0-basis
    // lot into a single accumulator once a credit-minted lot ages past the 1y
    // boundary, so a *literal* `basis_per_unit == 0.0` lot no longer persists.
    // The real 3m8gmf invariant — total basis preserved (no step-up) — is
    // pinned by comparing against the uncoalesced control arm: coalescing
    // preserves Σ(qᵢ·bᵢ) and value exactly, and BOTH arms keep a strictly
    // positive embedded gain.
    let funding = |outcome: &RunOutcome| -> (f64, f64) {
        let taxable = outcome
            .portfolio
            .accounts()
            .find(|(_, a)| a.account_type == AccountType::Taxable)
            .map(|(_, a)| a)
            .expect("taxable funding account survives");
        let total_basis: f64 = taxable
            .equity
            .lots
            .iter()
            .chain(taxable.bond.lots.iter())
            .map(|l| l.quantity * l.basis.us_per_unit)
            .sum();
        let total_value = taxable.equity.value() + taxable.bond.value();
        (total_basis, total_value)
    };

    let control = run_control(
        sleeve_arm("probe-tpaw-u-ctrl", SleeveGate::Unconditional),
        &log,
    );
    let (basis_co, value_co) = funding(&armed);
    let (basis_un, value_un) = funding(&control);

    // A reseed step-up would push basis to ≈ value (gain → 0); post-fix a
    // strictly positive embedded gain survives in the uncoalesced control.
    assert!(
        value_un > 0.0 && basis_un < value_un - 1.0,
        "uncoalesced control: a positive embedded gain must survive 36 covered \
         months (no basis step-up): basis {basis_un} vs value {value_un}"
    );
    // Coalescing is value- and basis-invariant.
    let rel = |a: f64, b: f64| (a - b).abs() / a.abs().max(b.abs()).max(1.0);
    assert!(
        rel(value_co, value_un) <= 1e-9,
        "coalescing must not move funding value: {value_co} vs {value_un}"
    );
    assert!(
        rel(basis_co, basis_un) <= 1e-9,
        "coalescing must preserve total basis (embedded gain): \
         {basis_co} vs {basis_un}"
    );
}
