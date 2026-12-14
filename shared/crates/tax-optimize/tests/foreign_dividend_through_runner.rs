//! End-to-end evidence: the tax-aware `GlobalDeveloped` foreign-dividend layer
//! (ADR 0098) wired through the FULL `MCRunner` path (inc5a).
//!
//! Two properties, on SYNTHETIC inputs only (ADR 0078 — no real household
//! config):
//!
//! 1. **Zero-rate wealth conservation through the runner.** With every tax off
//!    (no settlement rewriter) AND zero source withholding, the dividend is pure
//!    reshuffling: GROSS leaves the equity holding, GROSS arrives as cash, total
//!    terminal wealth is byte-for-byte the emission-OFF wealth. This lifts the
//!    portfolio-unit no-double-count invariant up to the whole runner.
//!
//! 2. **Foreign withholding is a CREDITED drag.** Holding the dividend income
//!    constant and turning the source withholding on, total household tax
//!    (domestic settled tax + source withholding) rises — but by LESS than the
//!    gross withholding, because the treaty / §901 / §126 FTC (ADR 0098 inc4)
//!    credits part of it. The residual drag is the uncredited withholding.
//!
//! The deck is a hand-built column set carrying the inc2 `SYNTH_DIV_*` legs the
//! runner's `with_foreign_dividend_emission()` seam reads; only the
//! `SYNTH_DIV_WHT_ORD` (source-withholding) column differs between the credited-
//! drag treatment and its zero-withholding control, so the domestic dividend tax
//! is identical and the comparison isolates the withholding + its FTC.

use std::collections::{BTreeMap, BTreeSet};

use cashflow::CashflowEvent;
use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, USD};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use sim::action::{Action, ActionKind, AllocationDecision};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::Strategy;
use sim::view::SimView;
use sim::{
    ActionRewriter, BlockBootstrapSampler, Column, MCRunner, StrategyView, WithdrawalDecision,
};
use tax::ca::CaLossCarryforward;
use tax_optimize::sequencing::ProportionalSequencer;
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

use test_support::{monthly_turns, ts};
const STOCKS: &str = "SYNTH_STOCKS";
const BONDS: &str = "SYNTH_BONDS";

fn rr(v: f64) -> ReturnRate {
    ReturnRate::new(Decimal::try_from(v).unwrap())
}

/// A flat `Sampled` column: the same value every historical month, so the block
/// bootstrap draws a constant series (the dividend math is then the same every
/// turn, independent of which month is sampled).
fn flat_col(symbol: &str, value: f64, len: usize) -> Column {
    Column::Sampled {
        symbol: Symbol::new(symbol),
        series: vec![rr(value); len],
    }
}

/// A `GlobalDeveloped`-shaped deck carrying exactly the legs this test exercises:
/// zero equity/bond return (isolate the dividend), one FOREIGN-ORDINARY dividend
/// yield leg + its paired source-withholding yield leg, and a parity FX level.
/// The four other `SYNTH_DIV_*` legs are absent ⇒ the emission reads them as 0.
///
/// `div_yield` is the monthly foreign-ordinary dividend yield; `wht_yield` is the
/// paired source-withholding yield (`Σ w·dy·rate`), i.e. `div_yield ·
/// effective_withholding_rate`.
fn deck(div_yield: f64, wht_yield: f64, len: usize) -> Vec<Column> {
    vec![
        flat_col(STOCKS, 0.0, len),
        flat_col(BONDS, 0.0, len),
        flat_col("SYNTH_DIV_FGN_ORD", div_yield, len),
        flat_col("SYNTH_DIV_WHT_ORD", wht_yield, len),
        flat_col("SYNTH_CADUSD", 1.0, len), // parity FX level
    ]
}

fn sampler(div_yield: f64, wht_yield: f64, n: u32) -> BlockBootstrapSampler {
    BlockBootstrapSampler::from_columns(
        deck(div_yield, wht_yield, n as usize + 4),
        1, // block_size 1: each turn an independent draw of the (constant) series
        0,
        ts(2026, 1),
        SamplerId("fgn-div".into()),
    )
}

/// A hold strategy: every turn it allocates the whole portfolio to equity (so
/// the dividend layer always sees a non-zero `dividend_equity_base`) and never
/// withdraws (no lot sales ⇒ the ONLY taxable event is the dividend income).
struct HoldAllEquity {
    id: StrategyId,
    emits: Vec<ActionKind>,
}

impl HoldAllEquity {
    fn new() -> Self {
        Self {
            id: StrategyId("hold-all-equity".into()),
            emits: vec![ActionKind::Withdrawal, ActionKind::Allocation],
        }
    }
}

impl Strategy for HoldAllEquity {
    type PathState = ();

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &(),
        _t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        vec![
            Action::Withdrawal(WithdrawalDecision::new(
                Currency::<USD>::zero(),
                Currency::zero(),
                Currency::zero(),
                BTreeMap::new(),
            )),
            Action::Allocation(AllocationDecision {
                stock_fraction: 1.0,
                per_account: BTreeMap::new(),
            }),
        ]
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &(),
        actions: &[Action],
        view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        let empty_pa = BTreeMap::new();
        let (stock_fraction, per_account_stock_fraction) = actions
            .iter()
            .find_map(|a| match a {
                Action::Allocation(d) => Some((d.stock_fraction, &d.per_account)),
                _ => None,
            })
            .unwrap_or_else(|| (prior.aggregate_stock_fraction(), &empty_pa));
        let market = view.market();
        let returns_a = market
            .latest_return_f64(&Symbol::new(STOCKS))
            .unwrap_or(0.0);
        let returns_b = market.latest_return_f64(&Symbol::new(BONDS)).unwrap_or(0.0);
        let empty = BTreeMap::new();
        let mut next = prior;
        next.fold_accounts(AccountFold {
            at: _t.date(),
            aggregate_ending_balance: next.total_balance(),
            stock_fraction,
            per_account_stock_fraction,
            returns_a,
            returns_b,
            withdrawal_total: 0.0,
            attribution: &empty,
            income: 0.0,
        });
        next
    }
}

/// One taxable account funded with `equity_usd`, held as a single $0-basis lot so
/// the strategy's 100%-equity allocation puts the whole balance in equity (the
/// dividend base). Returns the log + the account-type lookup the rewriters carry.
fn taxable_prior(
    member: MemberId,
    equity_usd: i64,
) -> (EventLog, BTreeMap<AccountId, AccountType>) {
    let taxable = AccountId::new();
    let opened = ts(2020, 1);
    let ingest = Actor::System(SystemActor::InitialPlanIngest);
    let mut log = EventLog::in_memory();
    // 59 to 64 at the end of each year from 2026 to 2031.
    testkit::append_dated_household(
        &mut log,
        &[(member, domain::time::Date::from_ymd(1967, 1, 1).unwrap())],
        opened,
    );

    log.append(build_account_event(
        &AccountEvent::Opened {
            id: taxable,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
            currency: cashflow::CurrencyFacet::Usd,
        },
        EventId::new(),
        opened,
        ingest.clone(),
    ))
    .unwrap();
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: taxable,
            amount: Currency::<USD>::new(Decimal::from(equity_usd)),
            source: None,
        },
        EventId::new(),
        opened,
        ingest.clone(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account: taxable,
            symbol: Symbol::new("STOCKS"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::from(equity_usd)),
            unit_cost: Currency::new(Decimal::ZERO),
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        opened,
        ingest,
    ))
    .unwrap();

    let mut types = BTreeMap::new();
    types.insert(taxable, AccountType::Taxable);
    (log, types)
}

fn append_salary(log: &mut EventLog, at: Timestamp, amount: i64, member: MemberId) {
    let event = CashflowEvent::IncomeObserved {
        id: "salary".into(),
        category: "wages".into(),
        member,
        amount: Currency::<USD>::new(Decimal::from(amount)),
        at: at.date(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    };
    log.append(cashflow::codec::encode(
        &event,
        EventId::new(),
        at,
        at,
        Actor::System(SystemActor::Sampler(SamplerId("salary".into()))),
    ))
    .unwrap();
}

/// Sum the source foreign tax withheld across a completed path: the runner emits
/// one `ForeignWithholdingPaid` carry leg per dividend turn (ADR 0098 inc4). This
/// is the GROSS withholding paid at source — the amount the FTC credits against.
fn source_withholding_total(log: &EventLog) -> f64 {
    log.iter()
        .filter(|env| env.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if facets.tax == TaxFacet::ForeignWithholdingPaid =>
            {
                Some(amount.to_f64_lossy())
            }
            _ => None,
        })
        .sum()
}

/// Sum the GROSS foreign-ordinary dividend income across a completed path — the
/// taxable income the four-leg emission appends (ADR 0098 inc3). Non-zero ⇒ the
/// dividend layer actually fired through the runner.
fn gross_foreign_dividend_total(log: &EventLog) -> f64 {
    log.iter()
        .filter(|env| env.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if facets.tax == TaxFacet::ForeignDividendWithheld =>
            {
                Some(amount.to_f64_lossy())
            }
            _ => None,
        })
        .sum()
}

/// Captures the total domestic tax debited (the `Action::ExogenousDebit` the
/// `TaxSettlementRewriter` injects), forwarding actions unchanged. Sits LAST in
/// the chain so it observes every injected debit.
struct CapturingRewriter {
    domestic_tax: f64,
}
impl CapturingRewriter {
    fn new() -> Self {
        Self { domestic_tax: 0.0 }
    }
}
impl ActionRewriter for CapturingRewriter {
    fn rewrite(
        &mut self,
        actions: Vec<Action>,
        _view: &SimView<'_>,
        _now: Timestamp,
    ) -> Vec<Action> {
        actions
    }
    /// The settlement's debits arrive after the month's draws.
    fn settle(
        &mut self,
        actions: Vec<Action>,
        _view: &SimView<'_>,
        _now: Timestamp,
    ) -> Result<Vec<Action>, sim::Refused> {
        for action in &actions {
            if let Action::ExogenousDebit {
                per_account_attribution,
                ..
            } = action
            {
                for amt in per_account_attribution.values() {
                    self.domestic_tax += amt.to_f64_lossy();
                }
            }
        }
        Ok(actions)
    }
}

/// Run one tax-aware path with the given source-withholding yield, returning
/// `(domestic_tax_settled, source_withholding_paid, gross_foreign_dividend)`.
fn run_tax_aware(div_yield: f64, wht_yield: f64) -> (f64, f64, f64) {
    let member = MemberId::new();
    let (mut prior, types) = taxable_prior(member, 1_000_000);
    let turns = monthly_turns((2026, 1), 13); // 2026 (12mo) + Jan-2027 settlement
    append_salary(&mut prior, ts(2026, 3), 200_000, member);

    let runner = MCRunner::with_strategy_from_log(
        sampler(div_yield, wht_yield, turns.len() as u32),
        HoldAllEquity::new(),
        turns.clone(),
        &prior,
    )
    .expect("runner")
    .with_foreign_dividend_emission();

    // sequencer → settlement → capturing (capturing LAST, observes every debit).
    let mut banks = BTreeMap::new();
    banks.insert(
        member,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let mut chain = ChainedRewriter::new(
        ChainedRewriter::new(
            SequencerRewriter::new(ProportionalSequencer, types.clone()),
            TaxSettlementRewriter::new(
                types.clone(),
                banks,
                tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
            ),
        ),
        CapturingRewriter::new(),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut chain)
        .unwrap();

    let domestic = chain.second().domestic_tax;
    let withholding = source_withholding_total(&result.log);
    let gross_div = gross_foreign_dividend_total(&result.log);
    (domestic, withholding, gross_div)
}

/// Property 2: the source withholding is a CREDITED drag. Treatment (withholding
/// on) vs control (same dividend, withholding off): total household tax rises,
/// but by LESS than the gross withholding, because the FTC credits part of it.
#[test]
fn foreign_withholding_is_a_credited_drag_through_runner() {
    let div_yield = 0.01;
    // A deliberately HIGH 90% effective source rate (synthetic — ADR 0078) so the
    // §904/§126 FTC limitation BINDS, leaving a strictly positive residual drag
    // even against the household's high combined US+CA marginal rate. The
    // realistic 15% panel rate is fully creditable here (a wash); the mechanism
    // under test is the credit, which a binding case exhibits unambiguously.
    let wht_yield = div_yield * 0.90;

    let (domestic_ctrl, wht_ctrl, gross_ctrl) = run_tax_aware(div_yield, 0.0);
    let (domestic_trt, wht_trt, gross_trt) = run_tax_aware(div_yield, wht_yield);

    // (a) The dividend layer fired: positive gross foreign dividend in both runs.
    //     The two gross dividends are CLOSE but not identical — the source
    //     withholding leaks wealth in the treatment, shrinking its compounding
    //     dividend base over the 13 months (itself evidence the withholding is a
    //     real drag). The divergence is second-order vs the withholding signal,
    //     so the drag bounds below hold robustly (see the algebra in the doc).
    assert!(
        gross_trt > 0.0,
        "foreign dividend must be emitted; got {gross_trt}"
    );
    assert!(
        gross_ctrl > 0.0,
        "control dividend must be emitted; got {gross_ctrl}"
    );
    assert!(
        (gross_trt - gross_ctrl).abs() < 0.2 * gross_ctrl,
        "the treatment/control dividends should differ only modestly (the \
         withholding wealth-leak): {gross_trt} vs {gross_ctrl}"
    );
    assert!(
        wht_ctrl == 0.0,
        "control has zero source withholding; got {wht_ctrl}"
    );
    assert!(
        wht_trt > 0.0,
        "treatment must withhold at source; got {wht_trt}"
    );

    // Total household tax = domestic settled tax + source withholding paid.
    let total_ctrl = domestic_ctrl + wht_ctrl;
    let total_trt = domestic_trt + wht_trt;
    let drag = total_trt - total_ctrl;
    let ftc_credited = wht_trt - drag; // gross withholding − uncredited residual

    eprintln!(
        "domestic_ctrl={domestic_ctrl:.2} domestic_trt={domestic_trt:.2} \
         gross_wht={wht_trt:.2} gross_div={gross_trt:.2} \
         total_ctrl={total_ctrl:.2} total_trt={total_trt:.2} \
         drag={drag:.2} ftc_credited={ftc_credited:.2}"
    );

    // (b) DRAG: total household tax is HIGHER with foreign withholding.
    assert!(
        drag > 0.0,
        "total household tax must rise with source withholding (drag>0); \
         drag={drag:.2}"
    );
    // (b) CREDITED: the rise is LESS than the gross withholding — the FTC
    //     credited the difference (so the FTC machinery is live).
    assert!(
        drag < wht_trt,
        "the drag must be LESS than the gross withholding (FTC credits part): \
         drag={drag:.2}, gross_wht={wht_trt:.2}"
    );
    assert!(
        ftc_credited > 0.0,
        "FTC must credit a positive amount of the source withholding; \
         credited={ftc_credited:.2}"
    );
    // The credit lowered domestic tax (the §901/§126 reduction is what makes the
    // drag sub-gross): treatment's domestic tax is below the control's.
    assert!(
        domestic_trt < domestic_ctrl + 1.0,
        "FTC must not INCREASE domestic tax: domestic_trt={domestic_trt:.2}, \
         domestic_ctrl={domestic_ctrl:.2}"
    );
}

/// Property 1: zero-rate wealth conservation THROUGH the runner. No settlement
/// rewriter (all domestic tax off) and zero source withholding ⇒ the dividend is
/// pure reshuffling, so emission-ON terminal wealth equals emission-OFF.
#[test]
fn zero_rate_foreign_dividend_conserves_wealth_through_runner() {
    let member = MemberId::new();
    let (prior, _types) = taxable_prior(member, 1_000_000);
    let turns = monthly_turns((2026, 1), 13);
    let div_yield = 0.01;

    // OFF: no dividend emission.
    let runner_off = MCRunner::with_strategy_from_log(
        sampler(div_yield, 0.0, turns.len() as u32),
        HoldAllEquity::new(),
        turns.clone(),
        &prior,
    )
    .expect("runner off");
    let wealth_off = runner_off
        .run_path(&prior, 7)
        .portfolio_state
        .total_balance();

    // ON: dividend emission, ZERO withholding, NO tax settlement (run_path).
    let runner_on = MCRunner::with_strategy_from_log(
        sampler(div_yield, 0.0, turns.len() as u32),
        HoldAllEquity::new(),
        turns.clone(),
        &prior,
    )
    .expect("runner on")
    .with_foreign_dividend_emission();
    let result_on = runner_on.run_path(&prior, 7);
    let wealth_on = result_on.portfolio_state.total_balance();

    // Precondition: the dividend layer actually fired (legs in the log).
    let gross_div = gross_foreign_dividend_total(&result_on.log);
    assert!(
        gross_div > 0.0,
        "dividend layer must emit when on; gross={gross_div}"
    );
    assert!(
        source_withholding_total(&result_on.log) == 0.0,
        "zero-withholding deck must withhold nothing"
    );

    // CONSERVATION: emission moved equity → cash with no leakage, so terminal
    // wealth is unchanged from the emission-OFF run.
    assert!(
        (wealth_on - wealth_off).abs() < 1.0,
        "zero-rate dividend must conserve total wealth through the runner: \
         on={wealth_on:.2} vs off={wealth_off:.2} (Δ={:.4})",
        wealth_on - wealth_off
    );
}

/// Property 1b (regression for the inc5b 80%-bequest-drag review): zero-rate
/// wealth conservation must hold over a LONG horizon at NON-ZERO return AND with a
/// cash buffer installed — the two conditions the original 13-month / zero-return
/// Property-1 test could not exercise. If the emission's holding-reduction +
/// net-cash routing leaked even a per-turn sliver (cash credited to a bucket the
/// wealth aggregate misses, or not reinvested), 240 months of compounding would
/// surface it as ON ≠ OFF. Conservation here is the evidence that the inc5b drag
/// is the TAX mechanism, NOT a structural leak.
///
/// The control is `r_bond == r_equity`: the emission routes the net dividend to
/// the buffer (a bond-sleeve `Cash` account) up to its target and reinvests the
/// remainder into the taxable sleeves. With equal sleeve returns, wealth that the
/// emission moves equity→buffer grows at the SAME rate either way, so a faithful
/// (leak-free) mechanism conserves to f64 ULP. (With `r_bond < r_equity` the
/// buffer holds `target` cash at the lower bond rate — a real but COMMON-MODE
/// effect in production, where salary fills the buffer to the same target on both
/// the ON and OFF sides; it is not the dividend mechanism and is excluded here.)
#[test]
fn zero_rate_conserves_over_long_horizon_with_buffer() {
    let member = MemberId::new();
    let (prior, _types) = taxable_prior(member, 1_000_000);
    let turns = monthly_turns((2026, 1), 240);
    let div_yield = 0.0025; // ~3%/yr, the measured cap-weight basket yield
    let r = 0.005; // ~6%/yr; equal equity/bond return neutralizes buffer parking
    let buffer_target = 60_000.0; // ~12mo essentials, exercises the buffer-credit leg

    // A deck with a non-zero return so the dividend strips from a GROWING base
    // every month — the long-horizon compounding stress. Equity and bond returns
    // are equal (see the control rationale above).
    let deck_cols = |dy: f64| {
        vec![
            flat_col(STOCKS, r, turns.len() + 4),
            flat_col(BONDS, r, turns.len() + 4),
            flat_col("SYNTH_DIV_FGN_ORD", dy, turns.len() + 4),
            flat_col("SYNTH_DIV_WHT_ORD", 0.0, turns.len() + 4), // zero withholding
            flat_col("SYNTH_CADUSD", 1.0, turns.len() + 4),
        ]
    };
    let mk_sampler = |dy: f64| {
        BlockBootstrapSampler::from_columns(
            deck_cols(dy),
            1,
            0,
            ts(2026, 1),
            SamplerId("fgn-div-long".into()),
        )
    };

    // OFF: no emission, buffer installed.
    let wealth_off = MCRunner::with_strategy_from_log(
        mk_sampler(div_yield),
        HoldAllEquity::new(),
        turns.clone(),
        &prior,
    )
    .expect("off")
    .with_cash_buffer(buffer_target, cashflow::CurrencyFacet::Usd)
    .run_path(&prior, 7)
    .portfolio_state
    .total_balance();

    // ON: emission, zero withholding, NO tax settlement, buffer installed.
    let result_on = MCRunner::with_strategy_from_log(
        mk_sampler(div_yield),
        HoldAllEquity::new(),
        turns.clone(),
        &prior,
    )
    .expect("on")
    .with_cash_buffer(buffer_target, cashflow::CurrencyFacet::Usd)
    .with_foreign_dividend_emission()
    .run_path(&prior, 7);
    let wealth_on = result_on.portfolio_state.total_balance();

    assert!(
        gross_foreign_dividend_total(&result_on.log) > 0.0,
        "dividend layer must fire"
    );
    // Relative tolerance: 240 months of f64 reconcile/scale round-trips on a
    // ~$3M+ terminal balance accumulate ULP noise; a STRUCTURAL leak (un-counted
    // or un-reinvested dividend cash) would be a fraction of the ~3%/yr stream,
    // i.e. percent-scale — orders of magnitude above this bound.
    let rel = (wealth_on - wealth_off).abs() / wealth_off;
    assert!(
        rel < 1e-9,
        "zero-rate dividend must conserve wealth over 240mo WITH a buffer: \
         on={wealth_on:.2} vs off={wealth_off:.2} (rel Δ={rel:.2e})"
    );
}

// ---------------------------------------------------------------------------
// Effective-dividend-tax-rate SENSE CHECK (inc5b magnitude validation).
// Not a hard assertion of an exact number — a guard that the per-character
// effective rate is in a SANE band (a top-bracket household, FTC live), so the
// inc5b ~50-80% bequest drag is a believable deferral-vs-annual-tax cost and not
// a punitive mis-rate (e.g. a dropped FTC double-taxing the foreign legs).
// ---------------------------------------------------------------------------

/// A deck placing the whole dividend on ONE chosen `SYNTH_DIV_*` character leg
/// (zero withholding), zero equity/bond return to isolate the dividend tax.
fn deck_on_leg(leg: &str, div_yield: f64, len: usize) -> Vec<Column> {
    let mut cols = vec![
        flat_col(STOCKS, 0.0, len),
        flat_col(BONDS, 0.0, len),
        flat_col("SYNTH_CADUSD", 1.0, len),
    ];
    cols.push(flat_col(leg, div_yield, len));
    cols
}

/// Sum the GROSS dividend across ALL four character legs in a completed path.
fn gross_all_dividend_total(log: &EventLog) -> f64 {
    use cashflow::facet::TaxFacet::*;
    log.iter()
        .filter(|env| env.variant == "CashflowEvent::IncomeObserved")
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if matches!(
                    facets.tax,
                    QualifiedDividendUS
                        | EligibleDividendCanadian
                        | ForeignDividendQualified
                        | ForeignDividendWithheld
                ) =>
            {
                Some(amount.to_f64_lossy())
            }
            _ => None,
        })
        .sum()
}

/// Settled domestic tax + gross dividend for a one-year tax-aware path that emits
/// the dividend on `leg` (zero withholding), at a realistic top-bracket salary.
fn tax_and_gross_on_leg(leg: &str, div_yield: f64) -> (f64, f64) {
    let member = MemberId::new();
    let (mut prior, types) = taxable_prior(member, 1_000_000);
    let turns = monthly_turns((2026, 1), 13);
    append_salary(&mut prior, ts(2026, 3), 200_000, member);

    let sampler = BlockBootstrapSampler::from_columns(
        deck_on_leg(leg, div_yield, turns.len() + 4),
        1,
        0,
        ts(2026, 1),
        SamplerId("leg-probe".into()),
    );
    let runner = MCRunner::with_strategy_from_log(sampler, HoldAllEquity::new(), turns, &prior)
        .expect("runner")
        .with_foreign_dividend_emission();
    let mut banks = BTreeMap::new();
    banks.insert(
        member,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let mut chain = ChainedRewriter::new(
        ChainedRewriter::new(
            SequencerRewriter::new(ProportionalSequencer, types.clone()),
            TaxSettlementRewriter::new(
                types.clone(),
                banks,
                tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
            ),
        ),
        CapturingRewriter::new(),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut chain)
        .unwrap();
    (
        chain.second().domestic_tax,
        gross_all_dividend_total(&result.log),
    )
}

#[test]
fn effective_dividend_tax_rate_is_sane_per_character() {
    let dy = 0.03 / 12.0; // ~3%/yr on the $1M base ⇒ ~$30k gross dividend
    // Baseline: salary only, no dividend (the marginal stack the dividend sits on).
    let (tax_base, _) = tax_and_gross_on_leg("SYNTH_DIV_US_QUAL", 0.0);
    let legs = [
        ("US_QUAL", "SYNTH_DIV_US_QUAL", 0.40),
        ("CA_ELIG", "SYNTH_DIV_CA_ELIG", 0.04),
        ("FGN_QUAL", "SYNTH_DIV_FGN_QUAL", 0.55),
        ("FGN_ORD", "SYNTH_DIV_FGN_ORD", 0.02),
    ];
    let mut blended = 0.0;
    for (name, sym, weight) in legs {
        let (tax_on, gross) = tax_and_gross_on_leg(sym, dy);
        let rate = (tax_on - tax_base) / gross;
        eprintln!(
            "{name:8} gross={gross:9.0} Δtax={:9.0} eff_rate={:.1}% (w={:.0}%)",
            tax_on - tax_base,
            rate * 100.0,
            weight * 100.0
        );
        blended += weight * rate;
        assert!(
            (0.0..0.60).contains(&rate),
            "{name} effective dividend rate {rate:.3} outside sane (0,60%) band"
        );
    }
    eprintln!(
        "BLENDED basket effective dividend tax rate = {:.1}%",
        blended * 100.0
    );
}

/// Two owners and a much larger pension: never assign everybody's income to
/// the largest account's owner, and never create an FTC for sheltered income.
#[test]
fn dividend_tax_and_foreign_credit_follow_actual_account_owners() {
    let alice = MemberId::new();
    let bob = MemberId::new();
    let (mut prior, _) = taxable_prior(alice, 100_000);
    let (other, _) = taxable_prior(bob, 300_000);
    // One household: Bob joins Alice's, with his date of birth; the merged
    // logs' own households are left out.
    let household = |e: &&events::EventEnvelope| {
        e.variant.starts_with("HouseholdEvent::") || e.variant.starts_with("PersonEvent::")
    };
    testkit::append_partner_added(
        &mut prior,
        domain::id::HouseholdId::new(),
        bob,
        ts(2020, 1),
        &testkit::ingest_actor(),
    );
    testkit::append_births(
        &mut prior,
        &[(bob, domain::time::Date::from_ymd(1967, 1, 1).unwrap())],
        ts(2020, 1),
    );
    for event in other.iter().filter(|e| !household(e)) {
        prior.append(event.clone()).unwrap();
    }
    let (pension_log, pension_types) = taxable_prior(alice, 2_000_000);
    let pension = *pension_types.keys().next().unwrap();
    for event in pension_log.iter().filter(|e| !household(e)) {
        let mut event = event.clone();
        if let Ok(AccountEvent::Opened {
            id,
            legal_owners,
            tax_attribution,
            brokerage,
            opened_at,
            currency,
            ..
        }) = portfolio::codec::account::decode(&event)
        {
            event = build_account_event(
                &AccountEvent::Opened {
                    id,
                    legal_owners,
                    tax_attribution,
                    account_type: AccountType::RothIra,
                    brokerage,
                    opened_at,
                    currency,
                },
                EventId::new(),
                ts(2020, 1),
                Actor::System(SystemActor::InitialPlanIngest),
            );
        }
        prior.append(event).unwrap();
    }
    let result = MCRunner::with_strategy_from_log(
        sampler(0.01, 0.0015, 1),
        HoldAllEquity::new(),
        monthly_turns((2026, 1), 1),
        &prior,
    )
    .unwrap()
    .with_rebalance_policy(0.0, 1)
    .with_foreign_dividend_emission()
    .run_path(&prior, 7);
    let mut gross = BTreeMap::new();
    let mut wht = BTreeMap::new();
    for event in result
        .log
        .iter()
        .filter_map(|e| cashflow::codec::decode(e).ok())
    {
        if let CashflowEvent::IncomeObserved {
            member,
            amount,
            facets,
            ..
        } = event
        {
            let totals = if facets.tax == TaxFacet::ForeignDividendWithheld {
                &mut gross
            } else if facets.tax == TaxFacet::ForeignWithholdingPaid {
                &mut wht
            } else {
                continue;
            };
            *totals.entry(member).or_insert(0.) += amount.to_f64_lossy();
        }
    }
    assert!((gross[&alice] - 1000.).abs() < 1e-6);
    assert!((gross[&bob] - 3000.).abs() < 1e-6);
    assert!((wht[&alice] - 150.).abs() < 1e-6);
    assert!((wht[&bob] - 450.).abs() < 1e-6);
    assert!(
        (result.portfolio_state.account(&pension).unwrap().balance() - 1_997_000.).abs() < 1e-6
    );
    assert!((result.portfolio_state.total_balance() - 2_396_400.).abs() < 1e-6);
}
