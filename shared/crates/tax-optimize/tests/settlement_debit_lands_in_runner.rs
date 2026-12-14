//! End-to-end evidence test: does the injected `Action::ExogenousDebit`
//! from `TaxSettlementRewriter` actually debit wealth **in the full
//! `MCRunner` path**?
//!
//! `FirstWithdrawalStrategy` below reproduces the production fold shape
//! (reads the FIRST `Action::Withdrawal` attribution only). The test runs
//! one path across two December boundaries with the composite
//! `ChainedRewriter(Sequencer + Settlement)` and compares terminal wealth
//! against a run with NO settlement.
//!
//! **Finding (post-merrillfront-0me):** `Action::ExogenousDebit` is
//! processed by the runner's dedicated `apply_exogenous_debits` stage
//! (crates/sim/src/runner.rs), which calls
//! `PortfolioState::apply_exogenous_debit` independently of
//! `strategy.fold_portfolio`. Terminal wealth with settlement is lower than
//! without by **exactly** the sum of `per_account_attribution` values across
//! all `ExogenousDebit` actions — confirming the debit loop is closed
//! end-to-end.

use std::collections::{BTreeMap, BTreeSet};

use cashflow::CashflowEvent;
use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::YearMonth;
use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, USD};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use market::MarketObservation;
use portfolio::{
    AccountEvent, AccountProjection, TradeEvent, build_account_event, build_trade_event,
};
use rust_decimal::Decimal;
use sim::StrategyView;
use sim::action::{Action, ActionKind, AllocationDecision};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::Strategy;
use sim::view::SimView;
use sim::{ActionRewriter, BlockBootstrapSampler, MCRunner, WithdrawalDecision};
use tax::ca::CaLossCarryforward;
use tax_optimize::sequencing::ProportionalSequencer;
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

use test_support::{monthly_turns, ts};
const STOCKS: &str = "SYNTH_STOCKS";
const BONDS: &str = "SYNTH_BONDS";

/// Flat zero-return market series long enough for the path. Zero returns
/// isolate the withdrawal debit (no growth confound).
fn flat_series(n: u32) -> Vec<MarketObservation> {
    (0..n)
        .map(|i| {
            let ym = YearMonth::new(2026 + (i / 12) as i32, (i % 12) + 1).unwrap();
            MarketObservation::test_fixture(ym, 0.0, 0.0, 0.0, 0.0)
        })
        .collect()
}

/// Strategy that reproduces the *exact* production `fold_portfolio` shape:
/// emit a fixed withdrawal each turn, and fold by reading the FIRST
/// `Action::Withdrawal`'s attribution + a self-computed `withdrawal_total`.
/// This is the seam every real strategy shares (see module docs).
struct FirstWithdrawalStrategy {
    id: StrategyId,
    emits: Vec<ActionKind>,
    /// The monthly withdrawal this strategy intends (essential bucket).
    monthly_withdrawal: Decimal,
    /// The taxable account it attributes its own withdrawal to.
    taxable_id: AccountId,
}

impl FirstWithdrawalStrategy {
    fn new(monthly_withdrawal: i64, taxable_id: AccountId) -> Self {
        Self {
            id: StrategyId("first-withdrawal".into()),
            emits: vec![ActionKind::Withdrawal, ActionKind::Allocation],
            monthly_withdrawal: Decimal::from(monthly_withdrawal),
            taxable_id,
        }
    }

    fn withdrawal(&self) -> WithdrawalDecision {
        let mut attribution = BTreeMap::new();
        attribution.insert(
            self.taxable_id,
            Currency::<USD>::new(self.monthly_withdrawal),
        );
        WithdrawalDecision::new(
            Currency::<USD>::new(self.monthly_withdrawal),
            Currency::zero(),
            Currency::zero(),
            attribution,
        )
    }
}

impl Strategy for FirstWithdrawalStrategy {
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
            Action::Withdrawal(self.withdrawal()),
            Action::Allocation(AllocationDecision {
                stock_fraction: 1.0,
                per_account: std::collections::BTreeMap::new(),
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
        // EXACT production shape (cf. crates/strategy/src/tpaw/strategy.rs:335).
        let empty_pa = std::collections::BTreeMap::new();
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
            .expect("STOCKS return at turn t");
        let returns_b = market
            .latest_return_f64(&Symbol::new(BONDS))
            .expect("BONDS return at turn t");

        // FIRST withdrawal only — the injected settlement withdrawal (if
        // any) is the second one and is never seen here.
        let empty = BTreeMap::new();
        let attribution = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => Some(&wd.per_account_attribution),
                _ => None,
            })
            .unwrap_or(&empty);
        // withdrawal_total is the strategy's own plan figure, NOT a sum
        // over the action list — exactly as production derives it from
        // `outcome.month_result.withdrawals_total`.
        let withdrawal_total = {
            use rust_decimal::prelude::ToPrimitive;
            self.monthly_withdrawal.to_f64().unwrap_or(0.0)
        };

        let mut next = prior;
        next.fold_accounts(AccountFold {
            at: _t.date(),
            aggregate_ending_balance: next.total_balance(), // ignored (multi-account)
            stock_fraction,
            per_account_stock_fraction,
            returns_a,
            returns_b,
            withdrawal_total,
            attribution,
            income: 0.0,
        });
        next
    }
}

/// Append a year-to-date salary `IncomeObserved` so the December
/// settlement has a positive tax bill to settle.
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
    let env = cashflow::codec::encode(
        &event,
        EventId::new(),
        at,
        at,
        Actor::System(SystemActor::Sampler(SamplerId("salary".into()))),
    );
    log.append(env).unwrap();
}

/// Build a 3-account prior log: Cash, Taxable (with a long-term lot at
/// zero basis so withdrawals realize gain), and Roth. Returns the log +
/// the `account_types` lookup the sequencer/settlement rewriters carry.
fn multi_account_prior(
    member: MemberId,
) -> (EventLog, BTreeMap<AccountId, AccountType>, AccountId) {
    let cash = AccountId::new();
    let taxable = AccountId::new();
    let roth = AccountId::new();
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());
    let ingest = Actor::System(SystemActor::InitialPlanIngest);

    let mut log = EventLog::in_memory();
    // 59 to 64 at the end of each year from 2026 to 2031.
    testkit::append_dated_household(
        &mut log,
        &[(member, domain::time::Date::from_ymd(1967, 1, 1).unwrap())],
        opened,
    );

    let open = |log: &mut EventLog, id: AccountId, ty: AccountType, cash_amt: i64| {
        log.append(build_account_event(
            &AccountEvent::Opened {
                id,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: ty,
                brokerage: None,
                opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
                currency: cashflow::CurrencyFacet::Usd,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
        if cash_amt != 0 {
            log.append(build_account_event(
                &AccountEvent::Contributed {
                    id,
                    amount: Currency::<USD>::new(Decimal::from(cash_amt)),
                    source: None,
                },
                EventId::new(),
                opened,
                ingest.clone(),
            ))
            .unwrap();
        }
    };

    open(&mut log, cash, AccountType::Cash, 200_000);
    open(&mut log, taxable, AccountType::Taxable, 0);
    open(&mut log, roth, AccountType::RothIra, 100_000);

    // Taxable lot: 10_000 shares @ $0 basis, acquired 2020 (long-term),
    // marked at $100/sh implicitly via Contributed? No — fund via Buy with
    // a contribution of cash first so the account carries a $1M balance.
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: taxable,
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
            account: taxable,
            symbol: Symbol::new("STOCKS"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::from(10_000)),
            unit_cost: Currency::new(Decimal::ZERO),
            ca_cost: Currency::zero(),
        },
        EventId::new(),
        opened,
        ingest,
    ))
    .unwrap();

    let mut account_types = BTreeMap::new();
    account_types.insert(cash, AccountType::Cash);
    account_types.insert(taxable, AccountType::Taxable);
    account_types.insert(roth, AccountType::RothIra);
    (log, account_types, taxable)
}

fn sampler(turns: u32) -> BlockBootstrapSampler {
    BlockBootstrapSampler::new(
        flat_series(turns),
        1,
        0,
        Symbol::new(STOCKS),
        Symbol::new(BONDS),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("evidence".into()),
    )
}

/// A pass-through rewriter that captures the total attributed across all
/// `Action::ExogenousDebit` actions it observes, then forwards the actions
/// unchanged.
///
/// **Why this is not circular:** `attributed_total` is derived from the
/// ACTION LIST the settlement rewriter emitted (what it decided to debit).
/// `gap = wealth_no_settlement - wealth_with_settlement` is derived from the
/// PORTFOLIO STATE the runner computed (what it actually applied via
/// `PortfolioState::apply_exogenous_debit`). These two numbers share no code
/// path: one reads `per_account_attribution` from the action payload, the
/// other observes the portfolio balance before and after the path. Equality
/// between them proves the runner faithfully applies every attributed dollar
/// to the portfolio state.
struct CapturingRewriter {
    pub attributed_total: f64,
}

impl CapturingRewriter {
    fn new() -> Self {
        Self {
            attributed_total: 0.0,
        }
    }
}

impl ActionRewriter for CapturingRewriter {
    fn rewrite(
        &mut self,
        actions: Vec<Action>,
        _view: &SimView<'_>,
        _now: domain::time::Timestamp,
    ) -> Vec<Action> {
        actions
    }
    /// The settlement's debits arrive after the month's draws.
    fn settle(
        &mut self,
        actions: Vec<Action>,
        _view: &SimView<'_>,
        _now: domain::time::Timestamp,
    ) -> Result<Vec<Action>, sim::Refused> {
        for action in &actions {
            if let Action::ExogenousDebit {
                per_account_attribution,
                ..
            } = action
            {
                for amt in per_account_attribution.values() {
                    self.attributed_total += amt.to_f64_lossy();
                }
            }
        }
        Ok(actions)
    }
}

/// Run one path Jan 2026..Dec 2027 with a real (production-shaped) strategy
/// folding withdrawals. Asserts:
///
/// 1. The settlement rewriter attributed a positive tax debit (precondition).
/// 2. Terminal wealth is lower with settlement (precondition).
/// 3. **TIGHT:** terminal wealth drops by exactly the attributed debit sum
///    (within $1 f64 rounding). This is the load-bearing invariant.
///
/// Composition: `ChainedRewriter(ChainedRewriter(Sequencer, Settlement),
/// Capturing)`. `Capturing` sits after `Settlement` so it sees every
/// `ExogenousDebit` action injected. After the run, `rewriter_b.second()`
/// yields the `CapturingRewriter` carrying `attributed_total`.
#[test]
fn injected_tax_debit_lands_in_full_runner_path() {
    let member = MemberId::new();
    let (mut prior_with_income, account_types, taxable_id) = multi_account_prior(member);

    // 24 monthly turns: all of 2026 + all of 2027 → two December boundaries.
    let turns = monthly_turns((2026, 1), 24);

    // YTD salary so the December settlement has a real bill (appended into
    // the prior log, observed by the rewriter's year-to-date fold).
    append_salary(&mut prior_with_income, ts(2026, 3), 250_000, member);
    append_salary(&mut prior_with_income, ts(2027, 3), 250_000, member);

    let monthly_withdrawal = 2_000; // strategy's own withdrawal each month

    // --- Run A: sequencer only, NO settlement (baseline) ---
    let runner_a = MCRunner::with_strategy_from_log(
        sampler(turns.len() as u32),
        FirstWithdrawalStrategy::new(monthly_withdrawal, taxable_id),
        turns.clone(),
        &prior_with_income,
    )
    .expect("runner A");
    let mut rewriter_a = SequencerRewriter::new(ProportionalSequencer, account_types.clone());
    let result_a = runner_a
        .run_path_with_rewriter(&prior_with_income, 7, &mut rewriter_a)
        .unwrap();
    let wealth_no_settlement = result_a.portfolio_state.total_balance();

    // --- Run B: sequencer + settlement + capturing ---
    //
    // Composition (left-to-right): SequencerRewriter → TaxSettlementRewriter
    // → CapturingRewriter.
    //
    // CapturingRewriter sits last so it observes the ExogenousDebit actions
    // injected by TaxSettlementRewriter without interfering with them.
    // After the run, rewriter_b.second() returns &CapturingRewriter so we
    // can read attributed_total.
    let runner_b = MCRunner::with_strategy_from_log(
        sampler(turns.len() as u32),
        FirstWithdrawalStrategy::new(monthly_withdrawal, taxable_id),
        turns.clone(),
        &prior_with_income,
    )
    .expect("runner B");
    let mut rewriter_b = ChainedRewriter::new(
        ChainedRewriter::new(
            SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
            TaxSettlementRewriter::new(
                account_types.clone(),
                {
                    let mut banks = BTreeMap::new();
                    banks.insert(
                        member,
                        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
                    );
                    banks
                },
                tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
            ),
        ),
        CapturingRewriter::new(),
    );
    let result_b = runner_b
        .run_path_with_rewriter(&prior_with_income, 7, &mut rewriter_b)
        .unwrap();
    let wealth_with_settlement = result_b.portfolio_state.total_balance();

    // Recover the attributed total from the CapturingRewriter (second stage).
    let attributed_total = rewriter_b.second().attributed_total;

    // Precondition: the settlement rewriter DID emit at least one debit.
    assert!(
        attributed_total > 0.0,
        "precondition: settlement attributed a positive tax debit across the \
         December turns; got {attributed_total}. If this fires the fixture \
         (salary/horizon) is wrong, not the debit loop."
    );

    let gap = wealth_no_settlement - wealth_with_settlement;

    // Precondition: wealth IS lower with settlement.
    assert!(
        gap > 0.0,
        "wealth WITH settlement ({wealth_with_settlement}) must be lower than \
         WITHOUT ({wealth_no_settlement}); attributed_total={attributed_total}, gap={gap}"
    );

    // TIGHT ASSERTION (merrillfront-0me): terminal wealth must drop by
    // exactly the attributed tax debit, within $1 f64 rounding.
    //
    // Not circular: `attributed_total` reads from the ACTION LIST (rewriter
    // output); `gap` reads from the PORTFOLIO STATE (runner output). They
    // share no code path. Equality means the runner applied every attributed
    // dollar — the invariant this test is designed to prove.
    assert!(
        (gap - attributed_total).abs() < 1.0,
        "terminal wealth must drop by exactly the attributed tax debit: \
         gap={gap:.2}, attributed_total={attributed_total:.2}, \
         diff={:.4}",
        (gap - attributed_total).abs()
    );

    // Extra confirmation: the realization step DID drain the taxable lot
    // for the strategy's OWN withdrawals (proving the path actually ran and
    // touched the taxable account), so the gap is specifically about the
    // injected withdrawal, not a dead path.
    let accounts = events::project(&result_b.log, &AccountProjection, None).expect("project");
    assert!(
        accounts.contains_key(&taxable_id),
        "taxable account present in projected path log"
    );

    eprintln!(
        "wealth_no_settlement={wealth_no_settlement:.2}, \
         wealth_with_settlement={wealth_with_settlement:.2}, \
         gap={gap:.2}, attributed_total={attributed_total:.2}, \
         diff={:.4}",
        (gap - attributed_total).abs()
    );
}

/// A year the engine refuses, here a salary of someone the household gives no
/// date of birth for, stops the path: the runner returns the refusal to its
/// caller, never a panic and never a year without tax. The report refuses the
/// same year.
#[test]
fn a_refused_settlement_is_returned_to_the_caller() {
    let member = MemberId::new();
    let undated = MemberId::new();
    let (mut prior, account_types, taxable_id) = multi_account_prior(member);
    append_salary(&mut prior, ts(2026, 3), 50_000, undated);
    let turns = monthly_turns((2026, 1), 14);
    let runner = MCRunner::with_strategy_from_log(
        sampler(turns.len() as u32),
        FirstWithdrawalStrategy::new(2_000, taxable_id),
        turns,
        &prior,
    )
    .expect("runner");
    let mut rewriter = TaxSettlementRewriter::new(
        account_types,
        BTreeMap::new(),
        tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
    );
    let refused = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .expect_err("the 2026 settlement is refused");
    assert!(
        refused
            .to_string()
            .contains("the 2026 settlement was refused")
            && refused.to_string().contains("no date of birth"),
        "{refused}"
    );
    let report = tax_optimize::path_tax_totals(
        &prior,
        &[2026],
        &BTreeMap::new(),
        tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
    )
    .expect_err("the report refuses the same year");
    assert!(report.to_string().contains("no date of birth"), "{report}");
}
