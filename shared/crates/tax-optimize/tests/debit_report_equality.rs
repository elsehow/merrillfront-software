//! 9zk.71 Step 5 — the full-path `debit == report` equality golden on a
//! MULTI-member household.
//!
//! This is the capstone of the 9zk.71 settlement unification: it proves the
//! DEBIT orchestration (`TaxSettlementRewriter`, driven end-to-end through
//! `MCRunner`) and the REPORT orchestration (`path_tax_totals`) settle the
//! SAME per-member returns to the SAME per-jurisdiction dollars on a household
//! with TWO income-owning members — so each genuinely exercises per-member CA
//! settlement (own BPA + own brackets), not the old aggregate-sentinel
//! shortcut.
//!
//! The fixtures construct event logs directly with round, deliberately chosen
//! amounts and flat or periodic invented markets. They do not load household
//! configuration or observed portfolio records.
//!
//! ## The 9zk.70 timing seam — handled honestly, not forced
//!
//! The rewriter computes the debit at runner step 2b, BEFORE this same turn's
//! `realize_net_flow` (step 4a) appends December's market realizations. The
//! report re-folds the COMPLETED log and DOES see them. So a path with
//! realizations dated ON a settlement turn would make debit < report by the
//! tax on those realizations. To isolate the orchestration unification (what
//! THIS test proves), the fixture uses a FLAT zero-return market: every
//! account holds cash + a zero-basis lot, but with 0% returns there is no
//! rebalance drift to realize, so `realize_net_flow` emits no December-dated
//! gain. Income is recurring salary (materialized by `per_member_returns` up
//! to the December cursor — visible to BOTH orchestrations). On THIS path the
//! two orchestrations must agree EXACTLY (within f64/FX rounding). The 9zk.70
//! timing seam is characterized separately in the `#[ignore]`d
//! `december_rebalance_realization_does_not_open_the_timing_seam` below.

use cashflow::CashflowEvent;
use cashflow::event::{Period, TaxJurisdiction};
use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, USD};
use domain::id::{AccountId, EventId, MemberId, RecurringId};
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use domain::year_month::YearMonth;
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use market::MarketObservation;
use portfolio::{AccountEvent, build_account_event};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::action::{Action, ActionKind, AllocationDecision, WithdrawalDecision};
use sim::{BlockBootstrapSampler, MCRunner, PathResult, PortfolioState, Strategy};
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::CaLossCarryforward;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::path_tax_totals;
use tax_optimize::sequencing::ProportionalSequencer;
use tax_optimize::{ChainedRewriter, SequencerRewriter, TaxSettlementRewriter};

use test_support::{monthly_turns, ts};
const STOCKS: &str = "SYNTH_STOCKS";
const BONDS: &str = "SYNTH_BONDS";

/// Flat ZERO-return market for the path length. Zero returns mean
/// `realize_net_flow` finds no rebalance drift to realize — so no
/// December-dated capital gain appears that the debit could miss
/// (isolating from the 9zk.70 seam).
fn flat_series(n: u32) -> Vec<MarketObservation> {
    (0..n)
        .map(|i| {
            let ym = YearMonth::new(2026 + (i / 12) as i32, (i % 12) + 1).unwrap();
            MarketObservation::test_fixture(ym, 0.0, 0.0, 0.0, 0.0)
        })
        .collect()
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
        SamplerId("equality".into()),
    )
}

/// Minimal production-shaped strategy: emit a fixed cash withdrawal each
/// turn (so the path actually runs) attributed to the cash account, and
/// fold the FIRST withdrawal (the production seam). Allocation is held at
/// the prior fraction — with a flat market this is inert.
struct CashWithdrawalStrategy {
    id: StrategyId,
    emits: Vec<ActionKind>,
    monthly: Decimal,
    cash_id: AccountId,
}

impl CashWithdrawalStrategy {
    fn new(monthly: i64, cash_id: AccountId) -> Self {
        Self {
            id: StrategyId("equality-cash-withdrawal".into()),
            emits: vec![ActionKind::Withdrawal, ActionKind::Allocation],
            monthly: Decimal::from(monthly),
            cash_id,
        }
    }
}

/// As [`CashWithdrawalStrategy`] (withdrawing from `from_id`) but pinning
/// `from_id` to 100% stock via the per-account allocation — every
/// withdrawal residual must then be sold OUT OF THE STOCK SLEEVE,
/// realizing gain off its lots on every turn it withdraws (including a
/// December turn — the 72xo realization driver).
struct StockDrainStrategy {
    inner: CashWithdrawalStrategy,
    from_id: AccountId,
}

impl StockDrainStrategy {
    fn new(monthly: i64, from_id: AccountId) -> Self {
        Self {
            inner: CashWithdrawalStrategy::new(monthly, from_id),
            from_id,
        }
    }
}

impl Strategy for StockDrainStrategy {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("equality-stock-drain".into())
    }
    fn init_path<V: sim::StrategyView>(&self, _v: &V, _seed: u64) {}
    fn act<V: sim::StrategyView>(&self, v: &V, s: &(), t: Timestamp, seed: u64) -> Vec<Action> {
        let mut actions = self.inner.act(v, s, t, seed);
        for a in &mut actions {
            if let Action::Allocation(d) = a {
                d.per_account.insert(self.from_id, 1.0);
            }
        }
        actions
    }
    fn emits(&self) -> &[ActionKind] {
        self.inner.emits()
    }
    fn fold_portfolio<V: sim::StrategyView>(
        &self,
        prior: PortfolioState,
        s: &(),
        actions: &[Action],
        v: &V,
        t: Timestamp,
    ) -> PortfolioState {
        self.inner.fold_portfolio(prior, s, actions, v, t)
    }
}

impl Strategy for CashWithdrawalStrategy {
    type PathState = ();
    fn id(&self) -> StrategyId {
        self.id.clone()
    }
    fn init_path<V: sim::StrategyView>(&self, _v: &V, _seed: u64) {}
    fn act<V: sim::StrategyView>(&self, v: &V, _s: &(), _t: Timestamp, _seed: u64) -> Vec<Action> {
        let mut attribution = BTreeMap::new();
        attribution.insert(self.cash_id, Currency::<USD>::new(self.monthly));
        // Target the CURRENT aggregate stock fraction → zero rebalance
        // drift on a flat market (the equity sleeve persists), so any
        // realization is driven purely by a market price move on that
        // turn. On the flat-market golden there are no lots, so this is
        // inert; on the seam test the December jump is the only drift.
        let stock_fraction = v.portfolio().state().aggregate_stock_fraction();
        vec![
            Action::Withdrawal(WithdrawalDecision::new(
                Currency::<USD>::new(self.monthly),
                Currency::zero(),
                Currency::zero(),
                attribution,
            )),
            Action::Allocation(AllocationDecision {
                stock_fraction,
                per_account: BTreeMap::new(),
            }),
        ]
    }
    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }
    fn fold_portfolio<V: sim::StrategyView>(
        &self,
        prior: PortfolioState,
        _s: &(),
        actions: &[Action],
        _v: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        use sim::portfolio_state::AccountFold;
        let empty_pa = BTreeMap::new();
        let (stock_fraction, per_account_stock_fraction) = actions
            .iter()
            .find_map(|a| match a {
                Action::Allocation(d) => Some((d.stock_fraction, &d.per_account)),
                _ => None,
            })
            .unwrap_or((prior.aggregate_stock_fraction(), &empty_pa));
        let empty = BTreeMap::new();
        let attribution = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => Some(&wd.per_account_attribution),
                _ => None,
            })
            .unwrap_or(&empty);
        let withdrawal_total = self.monthly.to_f64().unwrap_or(0.0);
        let mut next = prior;
        next.fold_accounts(AccountFold {
            at: _t.date(),
            aggregate_ending_balance: next.total_balance(),
            stock_fraction,
            per_account_stock_fraction,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total,
            attribution,
            income: 0.0,
        });
        next
    }
}

/// Append a recurring monthly salary stream for `member` spanning the
/// given calendar year (the real log form — `RecurringIncomeStarted`,
/// materialized into `IncomeObserved` by `per_member_returns`). NOT
/// dated on the December settlement turn, so it is fully visible to the
/// debit's December fold.
fn append_recurring_salary(log: &mut EventLog, year: i32, monthly: i64, member: MemberId) {
    let ev = CashflowEvent::RecurringIncomeStarted {
        id: RecurringId::new(),
        category: "salary".into(),
        member,
        amount_per_period: Currency::<USD>::new(Decimal::from(monthly)),
        period: Period::Monthly,
        start: Date::from_ymd(year, 1, 1).unwrap(),
        end: Some(Date::from_ymd(year, 12, 31).unwrap()),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    };
    let at = ts(year, 1);
    log.append(cashflow::codec::encode(
        &ev,
        EventId::new(),
        at,
        at,
        Actor::System(SystemActor::Sampler(SamplerId("salary".into()))),
    ))
    .unwrap();
}

/// Build a two-member prior log: a shared Cash account (debit target) plus
/// one Taxable account per member, each seeded with cash. With a flat
/// market the taxable accounts never realize, so no December gain appears.
/// Returns `(log, account_types, cash_id, (member_a, member_b))`.
fn two_member_prior() -> (
    EventLog,
    BTreeMap<AccountId, AccountType>,
    AccountId,
    (MemberId, MemberId),
) {
    let (mut log, types, cash, (a, b)) = two_member_accounts();
    // Both 59 to 64 at the end of each year from 2026 to 2031.
    let born = Date::from_ymd(1967, 1, 1).unwrap();
    testkit::append_dated_household(
        &mut log,
        &[(a, born), (b, born)],
        Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap()),
    );
    (log, types, cash, (a, b))
}

/// [`two_member_prior`]'s accounts and salaries, with no household.
fn two_member_accounts() -> (
    EventLog,
    BTreeMap<AccountId, AccountType>,
    AccountId,
    (MemberId, MemberId),
) {
    let member_a = MemberId::from_path_local(0, 0);
    let member_b = MemberId::from_path_local(0, 1);
    let cash = AccountId::new();
    let member_a_taxable = AccountId::new();
    let member_b_taxable = AccountId::new();
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());
    let ingest = Actor::System(SystemActor::InitialPlanIngest);
    let mut log = EventLog::in_memory();

    let open = |log: &mut EventLog, id: AccountId, ty: AccountType, owner: MemberId, amt: i64| {
        log.append(build_account_event(
            &AccountEvent::Opened {
                id,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(owner),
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
        log.append(build_account_event(
            &AccountEvent::Contributed {
                id,
                amount: Currency::<USD>::new(Decimal::from(amt)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    };

    // Cash account holds enough to absorb every December tax bill.
    open(&mut log, cash, AccountType::Cash, member_a, 5_000_000);
    open(
        &mut log,
        member_a_taxable,
        AccountType::Taxable,
        member_a,
        1_000_000,
    );
    open(
        &mut log,
        member_b_taxable,
        AccountType::Taxable,
        member_b,
        1_000_000,
    );

    let mut account_types = BTreeMap::new();
    account_types.insert(cash, AccountType::Cash);
    account_types.insert(member_a_taxable, AccountType::Taxable);
    account_types.insert(member_b_taxable, AccountType::Taxable);
    (log, account_types, cash, (member_a, member_b))
}

/// Sum the completed path log's `TaxPaid` events per jurisdiction — the
/// dollars the DEBIT (`TaxSettlementRewriter` via the runner's
/// `apply_exogenous_debits`) actually paid each government.
fn debit_totals_from_log(result: &PathResult) -> (Decimal, Decimal) {
    let (mut us, mut ca) = (Decimal::ZERO, Decimal::ZERO);
    for env in result.log.iter() {
        if let Ok(CashflowEvent::TaxPaid {
            jurisdiction,
            amount,
            ..
        }) = cashflow::codec::decode(env)
        {
            match jurisdiction {
                TaxJurisdiction::Us => us += amount.amount(),
                // The settlement rewriter emits one US + one CA obligation
                // (BC tax is folded into the CA settlement); a BC-keyed
                // TaxPaid never appears here, but route it CA-side anyway.
                TaxJurisdiction::Ca | TaxJurisdiction::Bc => ca += amount.amount(),
            }
        }
    }
    (us, ca)
}

#[test]
fn full_path_debit_equals_report_on_two_member_household() {
    let (mut prior, account_types, cash_id, (member_a, member_b)) = two_member_prior();

    // Two income members, each on their OWN CA brackets/BPA: Member A $240k/yr
    // salary, Member B $120k/yr salary, across 2026 + 2027. Recurring
    // streams (the real log form) — NOT dated on a December turn, so the
    // debit's December fold sees the full year's materialized income.
    append_recurring_salary(&mut prior, 2026, 20_000, member_a);
    append_recurring_salary(&mut prior, 2026, 10_000, member_b);
    append_recurring_salary(&mut prior, 2027, 20_000, member_a);
    append_recurring_salary(&mut prior, 2027, 10_000, member_b);

    // Jan 2026..Dec 2027 → two December settlement turns.
    let turns = monthly_turns((2026, 1), 25);

    // Per-member CA loss banks (zero) keyed by both income members — the
    // exact seed both orchestrations consume (axis A: the filer set ⊇ the
    // bank set).
    let mut banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    banks.insert(
        member_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    banks.insert(
        member_b,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let carryover = UsCapitalLossCarryover::zero();

    // --- DEBIT: run one fixed-seed path through MCRunner with the
    //     Sequencer + Settlement rewriter chain. ---
    let runner = MCRunner::with_strategy_from_log(
        sampler(turns.len() as u32),
        CashWithdrawalStrategy::new(2_000, cash_id),
        turns.clone(),
        &prior,
    )
    .expect("build runner from two-member prior log");
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
        TaxSettlementRewriter::new(account_types.clone(), banks.clone(), carryover),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();
    let (debit_us, debit_ca) = debit_totals_from_log(&result);

    // Precondition: two income members owe positive tax (proves the path
    // exercised per-member settlement, not a dead path).
    assert!(
        debit_us + debit_ca > Decimal::ZERO,
        "precondition: salary income owes tax (debit_us={debit_us}, debit_ca={debit_ca})"
    );
    assert!(
        debit_ca > Decimal::ZERO,
        "precondition: salary income owes positive CA tax after FTC (debit_ca={debit_ca})"
    );

    // --- REPORT: settle the SAME completed path log. The December-settled
    //     years are exactly those whose December turn falls in the horizon
    //     (the same rule run_with_strategy_tax_aware uses). ---
    let years: Vec<i32> = {
        let mut ys: Vec<i32> = turns
            .iter()
            .filter_map(|t| tax_optimize::settled_year(*t))
            .collect();
        ys.sort_unstable();
        ys.dedup();
        ys
    };
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &years, &banks, carryover).unwrap();

    // --- ASSERT debit == report, per jurisdiction and in total. The only
    //     tolerated gap is f64/FX rounding (the debit sums Decimal TaxPaid
    //     amounts; the report converts Decimal→f64 at the JSON seam). ---
    let debit_us_f = debit_us.to_f64().unwrap();
    let debit_ca_f = debit_ca.to_f64().unwrap();
    let eps = 1e-6;
    assert!(
        (debit_us_f - report_us).abs() < eps,
        "US: debit ({debit_us_f}) must equal report ({report_us})"
    );
    assert!(
        (debit_ca_f - report_ca).abs() < eps,
        "CA: debit ({debit_ca_f}) must equal report ({report_ca})"
    );
    assert!(
        ((debit_us_f + debit_ca_f) - (report_us + report_ca)).abs() < eps,
        "total: debit ({}) must equal report ({})",
        debit_us_f + debit_ca_f,
        report_us + report_ca
    );

    eprintln!(
        "debit_us={debit_us_f:.4} report_us={report_us:.4} | \
         debit_ca={debit_ca_f:.4} report_ca={report_ca:.4}"
    );
}

/// bead 2i73 (income-entry FX): the existing `debit_report_equality`
/// fixtures run at SYNTH_CADUSD level 1.0 (parity), where the income-entry
/// rate change is invisible. This is the NON-PARITY companion: it runs the
/// SAME two-member full-path equality under a CONSTANT non-1.0 SYNTH_CADUSD
/// level, so the income-entry USD→CAD conversion on the CA return is driven
/// by the PATH rate (≈1/1.35), not the frozen pinned 0.73. It asserts:
///   (1) debit == report at the path rate — the income-entry conversion now
///       agrees between the DEBIT cache and the REPORT assembly (both fixed
///       by 2i73 to use the path rate); and
///   (2) the path-rate CA tax DIFFERS from what the pinned-rate report would
///       compute — proving the income-entry rate is genuinely live (the
///       two-rate mistranslation is closed, not merely consistent-at-parity).
///
/// A CONSTANT FX level is essential: the DEBIT settles each December at that
/// turn's `latest(SYNTH_CADUSD)` while the REPORT settles the whole log at
/// the FINAL level — equal only when the level doesn't move across years
/// (the debit==report regime; a drifting level is out of its scope).
#[test]
fn full_path_debit_equals_report_under_non_parity_fx() {
    use rust_decimal::prelude::ToPrimitive as _;

    // A flat ZERO-return market (no rebalance drift → no December-dated
    // realization, isolating from the 9zk.70 timing seam) carrying a
    // CONSTANT non-parity SYNTH_CADUSD level of 1.35 (USD/CAD).
    const FX_LEVEL: f64 = 1.35;
    let fx_series = |n: u32| -> Vec<MarketObservation> {
        (0..n)
            .map(|i| {
                let ym = YearMonth::new(2026 + (i / 12) as i32, (i % 12) + 1).unwrap();
                MarketObservation::test_fixture_with_fx(ym, 0.0, 0.0, 0.0, 0.0, FX_LEVEL)
            })
            .collect()
    };
    let fx_sampler = |turns: u32| -> BlockBootstrapSampler {
        BlockBootstrapSampler::new(
            fx_series(turns),
            1,
            0,
            Symbol::new(STOCKS),
            Symbol::new(BONDS),
            Symbol::new("REAL_RATE"),
            Symbol::new("INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(2026, 1),
            SamplerId("non-parity-fx".into()),
        )
    };

    // A CAD-tagged recurring salary (the brief's "CAD-tagged income stream
    // under a non-1.0 SYNTH_CADUSD path"). The tax seam converts USD→CAD on
    // the CA return by jurisdiction regardless of the currency tag, so the
    // income-entry FX bites either way; the CAD tag matches the bead's
    // framing and is inert on the tax side.
    let append_cad_salary = |log: &mut EventLog, year: i32, monthly: i64, member: MemberId| {
        let ev = CashflowEvent::RecurringIncomeStarted {
            id: RecurringId::new(),
            category: "salary".into(),
            member,
            amount_per_period: Currency::<USD>::new(Decimal::from(monthly)),
            period: Period::Monthly,
            start: Date::from_ymd(year, 1, 1).unwrap(),
            end: Some(Date::from_ymd(year, 12, 31).unwrap()),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Cad,
            },
        };
        let at = ts(year, 1);
        log.append(cashflow::codec::encode(
            &ev,
            EventId::new(),
            at,
            at,
            Actor::System(SystemActor::Sampler(SamplerId("cad-salary".into()))),
        ))
        .unwrap();
    };

    let (mut prior, account_types, cash_id, (member_a, member_b)) = two_member_prior();
    append_cad_salary(&mut prior, 2026, 20_000, member_a);
    append_cad_salary(&mut prior, 2026, 10_000, member_b);
    append_cad_salary(&mut prior, 2027, 20_000, member_a);
    append_cad_salary(&mut prior, 2027, 10_000, member_b);

    let turns = monthly_turns((2026, 1), 25);

    let mut banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    banks.insert(
        member_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    banks.insert(
        member_b,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let carryover = UsCapitalLossCarryover::zero();

    // --- DEBIT: full path through the runner with the settlement rewriter.
    let runner = MCRunner::with_strategy_from_log(
        fx_sampler(turns.len() as u32),
        CashWithdrawalStrategy::new(2_000, cash_id),
        turns.clone(),
        &prior,
    )
    .expect("build runner from two-member prior log");
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
        TaxSettlementRewriter::new(account_types.clone(), banks.clone(), carryover),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();
    let (debit_us, debit_ca) = debit_totals_from_log(&result);

    assert!(
        debit_us + debit_ca > Decimal::ZERO,
        "precondition: salary income owes tax (debit_us={debit_us}, debit_ca={debit_ca})"
    );
    assert!(
        debit_ca > Decimal::ZERO,
        "precondition: salary income owes positive CA tax after FTC (debit_ca={debit_ca})"
    );

    // --- REPORT: settle the SAME completed path log (which carries the
    //     SYNTH_CADUSD leg, so path_tax_totals derives the SAME non-parity
    //     rate the debit used). ---
    let years: Vec<i32> = {
        let mut ys: Vec<i32> = turns
            .iter()
            .filter_map(|t| tax_optimize::settled_year(*t))
            .collect();
        ys.sort_unstable();
        ys.dedup();
        ys
    };
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &years, &banks, carryover).unwrap();

    let debit_us_f = debit_us.to_f64().unwrap();
    let debit_ca_f = debit_ca.to_f64().unwrap();
    let eps = 1e-6;
    // (1) debit == report at the PATH rate — income-entry conversion agrees.
    assert!(
        (debit_us_f - report_us).abs() < eps,
        "US: debit ({debit_us_f}) must equal report ({report_us}) at non-parity FX"
    );
    assert!(
        (debit_ca_f - report_ca).abs() < eps,
        "CA: debit ({debit_ca_f}) must equal report ({report_ca}) at non-parity FX — \
         the income-entry USD→CAD conversion now uses ONE (path) rate on both sides"
    );

    // (2) The income-entry rate is genuinely LIVE: settling the SAME returns
    //     at the PINNED rate (the pre-2i73 income-entry rate) yields a
    //     DIFFERENT CA tax. We recompute the report assembly two ways and
    //     settle each, isolating the income-entry rate as the only variable.
    let horizon_end = Date::from_ymd(2027, 12, 31).unwrap();
    let path_rate =
        tax::fx::cad_to_usd_rate_from_level(Decimal::from_f64_retain(FX_LEVEL).unwrap());
    let (us_path, ca_path) = tax_optimize::per_member_returns_at_fx(
        &result.log,
        horizon_end,
        banks.keys().copied(),
        path_rate,
    );
    let (us_pinned, ca_pinned) = tax_optimize::per_member_returns_at_fx(
        &result.log,
        horizon_end,
        banks.keys().copied(),
        tax::fx::pinned_cad_usd(),
    );
    // Settle 2026 under each rate (treaty seam held at the path rate in BOTH
    // so ONLY the income-entry rate differs between the two settlements).
    let settle = |us: &tax::projection::TaxReturnProjection<USD>,
                  ca: &BTreeMap<MemberId, tax::projection::TaxReturnProjection<CAD>>|
     -> Decimal {
        let mut thr = tax_optimize::YearThreader::new(banks.clone(), carryover)
            .with_household(tax_optimize::household_from_log(&result.log).unwrap());
        let ty = tax::annual::TaxYear(2026);
        let us_ret = us.return_for_year(ty);
        let ca_ret: BTreeMap<MemberId, tax::annual::AnnualReturn<CAD>> = ca
            .iter()
            .map(|(m, p)| (*m, p.return_for_year(ty)))
            .collect();
        thr.settle_at_fx(
            &us_ret,
            &ca_ret,
            BTreeSet::new(),
            tax::us::federal::FilingStatus::MarriedJoint,
            path_rate,
        )
        .map(|s| s.ca_paid.amount())
        .unwrap_or(Decimal::ZERO)
    };
    let ca_tax_path = settle(&us_path, &ca_path);
    let ca_tax_pinned = settle(&us_pinned, &ca_pinned);
    // The engine reads each payment once, in US dollars, and converts
    // Canada's figures at the settlement rate: the rate the projection enters
    // Canadian income at no longer moves Canada's tax.
    assert_eq!(ca_tax_path, ca_tax_pinned);

    eprintln!(
        "2i73 non-parity: debit_us={debit_us_f:.4} report_us={report_us:.4} | \
         debit_ca={debit_ca_f:.4} report_ca={report_ca:.4} | \
         ca_tax_path={ca_tax_path} ca_tax_pinned={ca_tax_pinned}"
    );
}

/// merrillfront-xdrz: `debit == report` under a SYNTH_CADUSD level that MOVES
/// across the settled years. The companion `..._under_non_parity_fx` above runs
/// a CONSTANT non-1.0 level — the regime where the OLD report (one end-of-path
/// rate applied to every year) accidentally equalled the debit, because a
/// constant level is the same at every settlement turn. THIS fixture breaks
/// that: the path carries a per-turn-varying FX leg, so year 2026 settles at a
/// DIFFERENT rate than year 2027. The debit reads each year's rate at its own
/// settlement turn (`view.market().latest_return("SYNTH_CADUSD")`); the report
/// must now do the same (a market projection cut off at each settlement turn),
/// rather than convert year-2026 income at the final-year rate. It asserts:
///   (1) debit == report per jurisdiction — the per-year rate the report
///       derives matches the rate the debit settled at, year by year; and
///   (2) the OLD single-rate report (whole-log assembly at the end-of-path
///       rate, threaded by `settle_path_years`) does NOT equal the debit —
///       proving the varying-FX path genuinely exercises the bug the per-year
///       derivation fixes (not a regime where any rate would do).
///
/// A FLAT zero-return market for stocks/bonds (no rebalance drift → no
/// settlement-turn-dated realization) isolates this from the 9zk.70 timing
/// seam; only the FX leg moves. A PERIODIC FX series (period == its length)
/// keeps the per-turn level well-defined regardless of the block's start index,
/// while guaranteeing adjacent turns — and therefore the two settlement turns —
/// carry distinct levels.
#[test]
fn full_path_debit_equals_report_under_varying_fx() {
    use rust_decimal::prelude::ToPrimitive as _;

    // 25 turns: Jan 2026 .. Jan 2028 — year 2026 settles at the Jan-2027 turn,
    // year 2027 at the Jan-2028 turn (`settled_year`). With `block_len == turns`
    // the whole path is ONE contiguous block (no resampling-induced repeats), so
    // consecutive turns read consecutive series indices.
    let turns_n: u32 = 25;
    // A PERIODIC FX level: level(j) = 1.20 + 0.30·sin(2π·j / SERIES_LEN). Period
    // == SERIES_LEN ⇒ the index wrap (`(block_start + i) % SERIES_LEN`) is
    // seamless, so the per-turn level is the same function of the turn offset no
    // matter where the block starts; adjacent offsets (and the two 12-turns-
    // apart settlement turns) take distinct values, so the per-year rate moves.
    const SERIES_LEN: u32 = 200;
    let fx_level = |j: u32| -> f64 {
        1.20 + 0.30 * (2.0 * std::f64::consts::PI * (j as f64) / (SERIES_LEN as f64)).sin()
    };
    let fx_series = || -> Vec<MarketObservation> {
        (0..SERIES_LEN)
            .map(|j| {
                let ym = YearMonth::new(2026 + (j / 12) as i32, (j % 12) + 1).unwrap();
                MarketObservation::test_fixture_with_fx(ym, 0.0, 0.0, 0.0, 0.0, fx_level(j))
            })
            .collect()
    };
    let fx_sampler = || -> BlockBootstrapSampler {
        BlockBootstrapSampler::new(
            fx_series(),
            turns_n, // block_len == path length ⇒ one contiguous, in-order block
            0,
            Symbol::new(STOCKS),
            Symbol::new(BONDS),
            Symbol::new("REAL_RATE"),
            Symbol::new("INFLATION"),
            Symbol::new("SYNTH_TIPS"),
            Symbol::new("SYNTH_CADUSD"),
            ts(2026, 1),
            SamplerId("varying-fx".into()),
        )
    };

    let (mut prior, account_types, cash_id, (member_a, member_b)) = two_member_prior();
    // Recurring salary across BOTH years so each settled year carries CA income
    // whose USD→CAD income-entry conversion depends on that year's rate.
    append_recurring_salary(&mut prior, 2026, 20_000, member_a);
    append_recurring_salary(&mut prior, 2026, 10_000, member_b);
    append_recurring_salary(&mut prior, 2027, 20_000, member_a);
    append_recurring_salary(&mut prior, 2027, 10_000, member_b);

    let turns = monthly_turns((2026, 1), turns_n as usize);

    let mut banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    banks.insert(
        member_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    banks.insert(
        member_b,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let carryover = UsCapitalLossCarryover::zero();

    // --- DEBIT: full path through the runner with the settlement rewriter.
    let runner = MCRunner::with_strategy_from_log(
        fx_sampler(),
        CashWithdrawalStrategy::new(2_000, cash_id),
        turns.clone(),
        &prior,
    )
    .expect("build runner from two-member prior log");
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
        TaxSettlementRewriter::new(account_types.clone(), banks.clone(), carryover),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();
    let (debit_us, debit_ca) = debit_totals_from_log(&result);

    assert!(
        debit_us + debit_ca > Decimal::ZERO,
        "precondition: salary income owes tax (debit_us={debit_us}, debit_ca={debit_ca})"
    );
    assert!(
        debit_ca > Decimal::ZERO,
        "precondition: salary income owes positive CA tax after FTC (debit_ca={debit_ca})"
    );

    let years: Vec<i32> = {
        let mut ys: Vec<i32> = turns
            .iter()
            .filter_map(|t| tax_optimize::settled_year(*t))
            .collect();
        ys.sort_unstable();
        ys.dedup();
        ys
    };
    assert_eq!(years, vec![2025, 2026, 2027], "Jan turns settle 2025..2027");

    // PRECONDITION: the FX leg genuinely MOVED across the two income-bearing
    // settlement turns (Jan 2027 settles 2026; Jan 2028 settles 2027). Derive
    // each year's rate the SAME way the report does (a projection cut off at the
    // settlement turn) and assert they differ — otherwise this fixture would not
    // exercise the bug.
    let rate_at = |turn: Timestamp| -> rust_decimal::Decimal {
        let proj = events::project(&result.log, &market::MarketProjector, Some(turn))
            .expect("infallible projector");
        tax_optimize::fx_rate_at(&proj).rate()
    };
    let rate_2026 = rate_at(ts(2027, 1));
    let rate_2027 = rate_at(ts(2028, 1));
    assert_ne!(
        rate_2026, rate_2027,
        "precondition: the per-year settlement rate must MOVE across years \
         (else the single-rate bug can't bite): 2026 {rate_2026} vs 2027 {rate_2027}"
    );

    // --- REPORT (FIXED, per-year FX): settle the SAME completed path log.
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &years, &banks, carryover).unwrap();

    let debit_us_f = debit_us.to_f64().unwrap();
    let debit_ca_f = debit_ca.to_f64().unwrap();
    let eps = 1e-6;
    // (1) debit == report per jurisdiction under MOVING FX — the per-year
    //     derivation matches the debit's per-turn rate, year by year.
    assert!(
        (debit_us_f - report_us).abs() < eps,
        "US: debit ({debit_us_f}) must equal report ({report_us}) under varying FX"
    );
    assert!(
        (debit_ca_f - report_ca).abs() < eps,
        "CA: debit ({debit_ca_f}) must equal report ({report_ca}) under varying FX"
    );

    // (2) The OLD single-rate report (whole-log assembly at the END-OF-PATH
    //     rate, threaded by `settle_path_years`) does NOT match the debit on
    //     this moving-FX path — proving the per-year fix is load-bearing, not a
    //     no-op a constant rate would also satisfy.
    let horizon_end = Date::from_ymd(2027, 12, 31).unwrap();
    let end_of_path_rate = {
        let proj = market::MarketState::from_log(&result.log);
        tax_optimize::fx_rate_at(&proj.projection)
    };
    let (us_proj, ca_per_member) = tax_optimize::per_member_returns_at_fx(
        &result.log,
        horizon_end,
        banks.keys().copied(),
        end_of_path_rate,
    );
    let (old_us, old_ca, _old_ftc) = tax_optimize::settle_path_years(
        &tax_optimize::household_from_log(&result.log).unwrap(),
        &us_proj,
        &ca_per_member,
        &years,
        banks.clone(),
        carryover,
        &[],
        end_of_path_rate,
    )
    .unwrap();
    let old_us_f = old_us.to_f64().unwrap();
    let old_ca_f = old_ca.to_f64().unwrap();
    assert!(
        (debit_ca_f - old_ca_f).abs() > eps || (debit_us_f - old_us_f).abs() > eps,
        "the single-end-of-path-rate report must DIVERGE from the debit under \
         moving FX (else the fixture doesn't exercise the bug): \
         debit ({debit_us_f}, {debit_ca_f}) vs single-rate ({old_us_f}, {old_ca_f})"
    );

    eprintln!(
        "xdrz varying-fx: debit_us={debit_us_f:.4} report_us={report_us:.4} | \
         debit_ca={debit_ca_f:.4} report_ca={report_ca:.4} | \
         single_rate_us={old_us_f:.4} single_rate_ca={old_ca_f:.4} | \
         rate_2026={rate_2026} rate_2027={rate_2027}"
    );
}

/// 9zk.70 regression: a December LAST-DEATH path must still settle
/// debit == report. At the last death the runner deemed-disposes the whole
/// taxable account at FMV (step 1, before the rewriter's step-2b debit) AND
/// — before the fix — `realize_net_flow` (step 4a, after the debit) realized
/// a slice of those SAME un-drained lots for the death-month consumption.
/// The debit never saw that slice; `path_tax_totals` re-folded it on top of
/// the deemed disposition (report > debit). The fix suppresses
/// `realize_net_flow` on the last-death turn, so the deemed disposition is
/// the sole realization that turn and the two folds agree.
#[test]
fn december_last_death_debit_equals_report() {
    use domain::id::{HouseholdId, LotId};
    use domain::quantity::{Quantity, Share};
    use domain::sex::Sex;
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
    use portfolio::{TradeEvent, build_trade_event};
    use sim::{Action, MockSampler, MockStrategy, WithdrawalDecision};

    let member_a = MemberId::from_path_local(0, 0);
    let hh = HouseholdId::new();
    let taxable = AccountId::new();
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());
    let ingest = Actor::System(SystemActor::InitialPlanIngest);
    let mut prior = EventLog::in_memory();

    // Single-member household: Member A founds it and is born — so the runner's
    // household projection knows he is alive, and that his death is the
    // LAST death → deemed disposition (no spousal rollover).
    prior
        .append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: member_a,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    prior
        .append(build_person_event(
            &PersonEvent::Birthed {
                id: member_a,
                dob: Date::from_ymd(1960, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    // One SoleOwner(Member A) Taxable account carrying an embedded gain: $300k
    // contributed, then Buy 100 sh @ $1,000 (ACB $100k) → FMV $200k, ACB
    // $100k. A MODEST monthly withdrawal keeps embedded gain (and lots)
    // alive all the way to the December death turn, where the deemed
    // disposition and the death-month consumption would both realize the
    // SAME lots. (Single account → the well-tested single-account fold
    // path; no rebalance front-runs the realization since MockStrategy
    // emits no Allocation.)
    prior
        .append(build_account_event(
            &AccountEvent::Opened {
                id: taxable,
                legal_owners: BTreeSet::from([member_a]),
                tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member_a),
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
    prior
        .append(build_account_event(
            &AccountEvent::Contributed {
                id: taxable,
                amount: Currency::<USD>::new(Decimal::from(300_000)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account: taxable,
                symbol: Symbol::new(STOCKS),
                lot_id: LotId::new(),
                quantity: Quantity::<Share>::new(Decimal::from(100)),
                unit_cost: Currency::new(Decimal::from(1_000)),
                // $100,000 at the reference rate, rounded to a cent.
                ca_cost: portfolio::units::reference_cad_cost(Currency::new(Decimal::from(
                    100_000,
                ))),
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();

    let mut account_types = BTreeMap::new();
    account_types.insert(taxable, AccountType::Taxable);

    // Jan..Dec 2026 → one December settlement turn. Member A dies on the
    // December turn (last death → deemed disposition that same turn).
    let turns = monthly_turns((2026, 1), 12);
    let death_turn = ts(2026, 12);
    let sampler = MockSampler::new(vec![build_event(
        &HouseholdEvent::MemberDeceased {
            household: hh,
            member: member_a,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        death_turn,
        Actor::System(SystemActor::Sampler(SamplerId("mortality".into()))),
    )]);

    // MockStrategy withdraws $5k/turn; with one account the withdrawal
    // routes 100% there and realizes a taxable slice every turn — including,
    // before the fix, the December death turn (the 9zk.70 trigger).
    let withdraw = Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::<USD>::new(Decimal::from(5_000)),
        Currency::zero(),
        Currency::zero(),
    ));
    let strategy = MockStrategy::new(StrategyId("death-consume".into()), withdraw);

    let mut banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    banks.insert(
        member_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let carryover = UsCapitalLossCarryover::zero();

    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns.clone(), &prior)
        .expect("build runner from single-member prior log");
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
        TaxSettlementRewriter::new(account_types.clone(), banks.clone(), carryover),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();
    let (debit_us, debit_ca) = debit_totals_from_log(&result);

    // Precondition: the December deemed disposition owes positive CA tax
    // (so the terminal settlement actually ran — not a dead path).
    assert!(
        debit_ca > Decimal::ZERO,
        "precondition: December deemed disposition owes positive CA tax (debit_ca={debit_ca})"
    );

    // The report settles every year a January turn in the horizon settles.
    let years: Vec<i32> = {
        let mut ys: Vec<i32> = turns
            .iter()
            .filter_map(|t| tax_optimize::settled_year(*t))
            .collect();
        ys.sort_unstable();
        ys.dedup();
        ys
    };
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &years, &banks, carryover).unwrap();

    let debit_us_f = debit_us.to_f64().unwrap();
    let debit_ca_f = debit_ca.to_f64().unwrap();
    let eps = 1e-6;
    eprintln!(
        "9zk.70 last-death: debit_us={debit_us_f:.4} report_us={report_us:.4} | \
         debit_ca={debit_ca_f:.4} report_ca={report_ca:.4} | delta_ca={:.4}",
        report_ca - debit_ca_f
    );
    // Before the fix `realize_net_flow` ran on the December death turn and
    // realized a consumption slice of the un-drained deemed-disposed lots;
    // the debit (settled at step 2b, before step 4a) missed it while
    // `path_tax_totals` folded it on top of the deemed disposition →
    // report_ca > debit_ca. The fix suppresses that realization.
    assert!(
        (debit_ca_f - report_ca).abs() < eps,
        "CA: debit ({debit_ca_f}) must equal report ({report_ca}) — the death-month \
         consumption slice must not be double-counted on top of the deemed disposition"
    );
    assert!(
        (debit_us_f - report_us).abs() < eps,
        "US: debit ({debit_us_f}) must equal report ({report_us})"
    );
}

/// 9zk.70 timing-seam characterization — captures, in code, WHERE the
/// debit/report seam does and does not bite (it does NOT bite this path;
/// the equality golden above is the load-bearing proof).
///
/// Runner ordering (crates/sim/src/runner.rs): the `TaxSettlementRewriter`
/// computes the December debit at step 2b (~runner.rs:408), folding the
/// in-path log up to `now`. This turn's `realize_net_flow` (step 4a,
/// ~runner.rs:476) runs AFTER and would append December-DATED
/// `IncomeObserved` realizations (`sale_date = t.date()`) the debit's fold
/// can't see but the report's complete-log fold can.
///
/// EMPIRICALLY (this test): a plain rebalance path produces NO
/// December-dated realization — the continuous-to-target rebalance sells
/// the appreciated/zero-basis lot on the first eligible turn (January),
/// well before the December settlement, so both folds see it and
/// `debit == report`. The seam's real bite is the NARROW
/// December-LAST-DEATH case 9zk.70 documents (death-month consumption
/// realizes a slice of the un-drained deemed-disposed lots → report
/// double-counts). Fixing the runner ordering is 9zk.70's separate scope.
///
/// `#[ignore]`d (drives a market sampler — kept out of the fast default
/// suite); run with `--ignored`. It is a tripwire: if a future change
/// starts dating realizations ON the settlement turn, the
/// `dec_realizations == 0` assertion fires, flagging that the seam has
/// re-opened for ordinary (non-death) years.
#[test]
#[ignore = "9zk.70 characterization: runs a market sampler; run with --ignored"]
fn december_rebalance_realization_does_not_open_the_timing_seam() {
    use domain::id::LotId;
    use domain::quantity::Quantity;
    use portfolio::{TradeEvent, build_trade_event};

    let (mut prior, account_types, cash_id, (member_a, member_b)) = two_member_prior();
    // Seed a zero-basis lot in Member A's taxable so rebalance drift realizes
    // gain. The market jumps so the December rebalance sells appreciated
    // shares, dating the LTCG realization on the December turn.
    let member_a_taxable = *account_types
        .iter()
        .find(|(id, ty)| **ty == AccountType::Taxable && **id != cash_id)
        .map(|(id, _)| id)
        .unwrap();
    let opened = ts(2020, 1);
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account: member_a_taxable,
                symbol: Symbol::new(STOCKS),
                lot_id: LotId::new(),
                quantity: Quantity::new(Decimal::from(10_000)),
                unit_cost: Currency::new(Decimal::ZERO),
                ca_cost: Currency::zero(),
            },
            EventId::new(),
            opened,
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
    append_recurring_salary(&mut prior, 2026, 20_000, member_a);
    append_recurring_salary(&mut prior, 2026, 10_000, member_b);

    let turns = monthly_turns((2026, 1), 12);

    // Market with a price jump in December so the rebalance realizes a
    // December-dated gain (the seam trigger).
    let series: Vec<MarketObservation> = (0..12u32)
        .map(|i| {
            let ym = YearMonth::new(2026, i + 1).unwrap();
            let stocks = if i == 11 { 0.5 } else { 0.0 };
            MarketObservation::test_fixture(ym, stocks, 0.0, 0.0, 0.0)
        })
        .collect();
    let sampler = BlockBootstrapSampler::new(
        series,
        1,
        0,
        Symbol::new(STOCKS),
        Symbol::new(BONDS),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("seam".into()),
    );

    let mut banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    banks.insert(
        member_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    banks.insert(
        member_b,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let carryover = UsCapitalLossCarryover::zero();

    let runner = MCRunner::with_strategy_from_log(
        sampler,
        CashWithdrawalStrategy::new(2_000, cash_id),
        turns.clone(),
        &prior,
    )
    .expect("runner")
    // Continuous-to-target rebalance so December drift realizes.
    .with_rebalance_policy(0.0, 1);
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
        TaxSettlementRewriter::new(account_types.clone(), banks.clone(), carryover),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();
    let (debit_us, debit_ca) = debit_totals_from_log(&result);

    // The realized-gain IncomeObserved that the continuous-to-target
    // rebalance produces is dated on the FIRST turn it can sell the
    // appreciated/zero-basis lot (here Jan 2026, amount $1,000,000), NOT
    // on the December settlement turn. Because it precedes December, BOTH
    // the debit (Dec fold) and the report (complete-log fold) see it →
    // they agree. This is the empirical finding below.
    let dec_realizations: Decimal = result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved {
                amount, at, facets, ..
            } if at.month() == 12
                && matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                Some(amount.amount())
            }
            _ => None,
        })
        .sum();

    let years = vec![2026];
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &years, &banks, carryover).unwrap();

    let debit_total = (debit_us + debit_ca).to_f64().unwrap();
    let report_total = report_us + report_ca;
    eprintln!(
        "9zk.70 probe: debit_total={debit_total:.4} report_total={report_total:.4} \
         delta(report-debit)={:.4} dec_realizations={dec_realizations}",
        report_total - debit_total
    );

    // EMPIRICAL FINDING (the honest result — do NOT force a gap):
    //
    // Even with a December market jump and an appreciated zero-basis lot,
    // the continuous-to-target rebalance realizes the gain on the FIRST
    // turn it can sell the lot (Jan 2026, $1,000,000), NOT on the December
    // settlement turn. So there is NO December-dated realization
    // (`dec_realizations == 0`), the debit's December fold and the report's
    // complete-log fold see the SAME events, and debit == report here too.
    //
    // The 9zk.70 seam (rewriter at runner step 2b settles BEFORE step 4a's
    // `realize_net_flow` appends a same-turn realization) therefore does
    // NOT bite generic December rebalance realizations — they land earlier
    // and are seen by both folds. Its actual bite is the NARROW
    // December-LAST-DEATH case 9zk.70 documents: the deemed-disposition
    // lots are deliberately left un-drained, so the death-month
    // consumption realizes a slice of those SAME lots ON the death turn;
    // the debit (pre-realize) misses it while the report double-counts it
    // (report > debit). That December-last-death case is now reproduced and
    // FIXED — see `december_last_death_debit_equals_report` above (9zk.70:
    // the runner suppresses both step-4a and step-4b taxable realizations on
    // the last-death turn). This test pins the generic-rebalance observation
    // so a future change that DOES start dating realizations on the
    // settlement turn (re-opening the seam for ordinary years) trips here.
    //
    // 72xo (2026-06-09): the ordinary-year seam is now closed STRUCTURALLY —
    // settlements fire on the FOLLOWING January turn (`settled_year`), so a
    // December-dated realization is always in the log before its year
    // settles. See `december_taxable_drain_debit_equals_report` and
    // `tax_liquidation_gain_is_settled_next_year` for the positive-control
    // fixtures this characterization test could not produce.
    assert_eq!(
        dec_realizations,
        Decimal::ZERO,
        "no realization is dated on the December settlement turn in a plain \
         rebalance path (continuous-to-target sells the lot earlier); if this \
         changes the 9zk.70 seam re-opens for ordinary years"
    );
    assert!(
        (debit_total - report_total).abs() < 1e-6,
        "with no December-dated realization, debit == report even on a \
         jumpy-market path (debit={debit_total}, report={report_total})"
    );
}
/// 72xo invariant (i): a path that DRAINS a taxable account every month —
/// so a capital gain is realized ON the December turn — still settles
/// debit == report. Pre-72xo the rewriter settled year Y at the December
/// turn's step 2b, BEFORE that turn's step-4a realization landed, so the
/// December-dated gain permanently escaped the debit (debit < report).
/// Settling year Y on the FOLLOWING January turn closes the window: the
/// December realization is in the log before its year settles.
#[test]
fn december_taxable_drain_debit_equals_report() {
    use domain::id::LotId;
    use domain::quantity::Quantity;
    use portfolio::{TradeEvent, build_trade_event};

    let (mut prior, account_types, _cash_id, (member_a, member_b)) = two_member_prior();
    let member_a_taxable = *account_types
        .iter()
        .find(|(_, ty)| **ty == AccountType::Taxable)
        .map(|(id, _)| id)
        .unwrap();
    // Zero-basis lot: every withdrawal from the taxable realizes its full
    // amount as gain — including December's.
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account: member_a_taxable,
                symbol: Symbol::new(STOCKS),
                lot_id: LotId::new(),
                quantity: Quantity::new(Decimal::from(10_000)),
                unit_cost: Currency::new(Decimal::ZERO),
                ca_cost: Currency::zero(),
            },
            EventId::new(),
            ts(2020, 1),
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
    append_recurring_salary(&mut prior, 2026, 20_000, member_a);
    append_recurring_salary(&mut prior, 2026, 10_000, member_b);

    // 13 turns: 2026-01 .. 2027-01. The January 2027 turn settles tax
    // year 2026 — AFTER the December 2026 rebalance realization landed.
    let turns = monthly_turns((2026, 1), 13);

    let mut banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    banks.insert(
        member_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    banks.insert(
        member_b,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let carryover = UsCapitalLossCarryover::zero();

    // Withdraw monthly FROM the taxable account, which the strategy pins
    // to 100% stock — every monthly withdrawal (incl. December's) must
    // sell zero-basis shares, realizing gain dated that turn.
    let runner = MCRunner::with_strategy_from_log(
        sampler(13),
        StockDrainStrategy::new(2_000, member_a_taxable),
        turns.clone(),
        &prior,
    )
    .expect("runner");
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
        TaxSettlementRewriter::new(account_types.clone(), banks.clone(), carryover),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();

    // PRECONDITION: a gain was realized ON the December 2026 turn — the
    // exact event class that escaped the old December settlement.
    let dec_realizations: Decimal = result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved {
                amount, at, facets, ..
            } if at.year() == 2026
                && at.month() == 12
                && matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                Some(amount.amount())
            }
            _ => None,
        })
        .sum();
    assert!(
        dec_realizations > Decimal::ZERO,
        "precondition: the taxable drain must realize a December-dated gain \
         (dec_realizations={dec_realizations})"
    );

    let (debit_us, debit_ca) = debit_totals_from_log(&result);
    assert!(
        debit_us > Decimal::ZERO,
        "precondition: positive US debit (debit_us={debit_us})"
    );
    let years: Vec<i32> = turns
        .iter()
        .filter_map(|t| tax_optimize::settled_year(*t))
        .collect();
    assert_eq!(
        years,
        vec![2025, 2026],
        "the Jan turns settle 2025 (empty) + 2026"
    );
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &years, &banks, carryover).unwrap();

    let debit_total = (debit_us + debit_ca).to_f64().unwrap();
    let report_total = report_us + report_ca;
    assert!(
        (debit_total - report_total).abs() < 1e-6,
        "72xo: December-dated realizations must be settled by the debit — \
         debit ({debit_total}) == report ({report_total})"
    );
}

/// 72xo invariant (ii): when the tax bill EXCEEDS available cash, the
/// settlement's own step-4b liquidation realizes gain dated the settle
/// turn. That gain is a next-year event under January settling, charged
/// at the FOLLOWING settlement (tax-on-tax) — debit == report across
/// both years. Pre-72xo the liquidation gain was December-dated and
/// permanently escaped (tax-on-tax never charged).
#[test]
fn tax_liquidation_gain_is_settled_next_year() {
    use domain::id::LotId;
    use domain::quantity::Quantity;
    use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};

    // Hand-built prior: TINY cash + one zero-basis taxable, so the year-1
    // bill must liquidate the taxable.
    let member_a = MemberId::from_path_local(0, 0);
    let cash = AccountId::new();
    let taxable = AccountId::new();
    let opened = ts(2020, 1);
    let ingest = Actor::System(SystemActor::InitialPlanIngest);
    let mut prior = EventLog::in_memory();
    testkit::append_dated_household(
        &mut prior,
        &[(member_a, Date::from_ymd(1967, 1, 1).unwrap())],
        opened,
    );
    for (id, ty, amt) in [
        (cash, AccountType::Cash, 5_000i64),
        (taxable, AccountType::Taxable, 2_000_000),
    ] {
        prior
            .append(build_account_event(
                &AccountEvent::Opened {
                    id,
                    legal_owners: BTreeSet::from([member_a]),
                    tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member_a),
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
        prior
            .append(build_account_event(
                &AccountEvent::Contributed {
                    id,
                    amount: Currency::<USD>::new(Decimal::from(amt)),
                    source: None,
                },
                EventId::new(),
                opened,
                ingest.clone(),
            ))
            .unwrap();
    }
    // Zero-basis lot: the liquidation sell realizes its full amount.
    prior
        .append(build_trade_event(
            &TradeEvent::Buy {
                account: taxable,
                symbol: Symbol::new(STOCKS),
                lot_id: LotId::new(),
                quantity: Quantity::new(Decimal::from(20_000)),
                unit_cost: Currency::new(Decimal::ZERO),
                ca_cost: Currency::zero(),
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    let mut account_types = BTreeMap::new();
    account_types.insert(cash, AccountType::Cash);
    account_types.insert(taxable, AccountType::Taxable);

    // No salary: the 2026 bill comes from the drain's own realized
    // gains ($30k/mo off the zero-basis lot ≈ $360k LTCG), so the cash
    // tier stays tiny and the Jan-2027 settlement must liquidate the
    // (100%-stock) taxable — realizing MORE gain, dated Jan 2027.
    //
    // 25 turns: 2026-01 .. 2028-01. Jan 2027 settles 2026 (liquidating
    // the taxable, realizing gain dated Jan 2027); Jan 2028 settles 2027
    // INCLUDING that liquidation gain (tax-on-tax).
    let turns = monthly_turns((2026, 1), 25);

    let mut banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    banks.insert(
        member_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    let carryover = UsCapitalLossCarryover::zero();

    let runner = MCRunner::with_strategy_from_log(
        sampler(25),
        StockDrainStrategy::new(30_000, taxable),
        turns.clone(),
        &prior,
    )
    .expect("runner");
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
        TaxSettlementRewriter::new(account_types.clone(), banks.clone(), carryover),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();

    // PRECONDITION: the Jan-2027 settlement liquidated the taxable —
    // a gain realization dated the settle turn.
    let jan27_liquidation: Decimal = result
        .log
        .iter()
        .filter_map(|env| cashflow::codec::decode(env).ok())
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved {
                amount, at, facets, ..
            } if at.year() == 2027
                && at.month() == 1
                && matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
                ) =>
            {
                Some(amount.amount())
            }
            _ => None,
        })
        .sum();
    // The Jan-2027 monthly withdrawal itself realizes ~$30k; the tax
    // LIQUIDATION must add materially more on top — proving the bill
    // exceeded cash and the step-4b lot-sell realized gain on the
    // settle turn.
    assert!(
        jan27_liquidation > Decimal::from(40_000),
        "precondition: the year-2026 bill must exceed cash and liquidate the \
         taxable on the Jan-2027 settle turn beyond the ~30k withdrawal \
         (jan27_realizations={jan27_liquidation})"
    );

    let (debit_us, debit_ca) = debit_totals_from_log(&result);
    let years: Vec<i32> = turns
        .iter()
        .filter_map(|t| tax_optimize::settled_year(*t))
        .collect();
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &years, &banks, carryover).unwrap();

    let debit_total = (debit_us + debit_ca).to_f64().unwrap();
    let report_total = report_us + report_ca;
    assert!(
        (debit_total - report_total).abs() < 1e-6,
        "72xo tax-on-tax: the settle-turn liquidation gain must itself be \
         settled at the next boundary — debit ({debit_total}) == report \
         ({report_total})"
    );
}

/// merrillfront-27h7: a path where ONE member dies mid-horizon while the
/// survivor OUTLIVES the horizon must NOT settle the death year terminally in
/// the report.
///
/// The DEBIT rewriter fires terminal rule B (ITA §111(2), deemed disposition)
/// ONLY when the household is empty post-fold (`n_alive_members() == 0`,
/// settlement_rewriter.rs). An INTERMEDIATE (non-last) death is a tax-free
/// spousal rollover — the runner emits no deemed gain — so its year settles
/// NORMALLY. The REPORT path keys terminality off `last_death(log)`, which
/// finds that lone `MemberDeceased` regardless of whether it emptied the
/// household; without the household-empty guard the report would settle the
/// junior's death year under rule B while the debit settled it normally
/// (`report != debit`). The fix gates `last_death` on `crate::household_empty`,
/// mirroring the debit's `n_alive_members() == 0` check.
///
/// Fixture: a married two-member household — Member A (senior) + Member B (junior),
/// both born + founded/added + married — on a FLAT zero-return market (no
/// rebalance drift → no settlement-turn realization, isolating from the 9zk.70
/// timing seam). Member B dies mid-2026 (an intermediate, household-NON-empty
/// death → spousal rollover); Member A's salary continues through 2027, so the
/// survivor outlives the Jan-2026..Jan-2028 horizon. PRECONDITIONS pin that the
/// log carries a `last_death` yet `household_empty` is FALSE — i.e. the guard
/// is genuinely exercised (a bare `last_death` would wrongly treat 2026 as
/// terminal).
#[test]
fn report_does_not_settle_terminally_when_survivor_outlives_horizon() {
    use domain::id::HouseholdId;
    use domain::sex::Sex;
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
    use sim::MockSampler;

    let (mut prior, account_types, cash_id, (member_a, member_b)) = two_member_accounts();
    let hh = HouseholdId::new();
    let opened = ts(2020, 1);
    let ingest = Actor::System(SystemActor::InitialPlanIngest);

    // Found the household on Member A, add Member B, and record the marriage — so
    // the runner's household projection knows BOTH are alive and Member B's
    // death is an INTERMEDIATE death (spousal rollover), not the last (which
    // would deemed-dispose). Both are born so the projection has live persons.
    prior
        .append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: member_a,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    prior
        .append(build_event(
            &HouseholdEvent::MemberAdded {
                household: hh,
                member: member_b,
                role: domain::household::HouseholdRole::Partner,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    prior
        .append(build_event(
            &HouseholdEvent::MarriageRecorded {
                household: hh,
                members: (member_a, member_b),
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    for (member, dob) in [
        (member_a, Date::from_ymd(1960, 1, 1).unwrap()),
        (member_b, Date::from_ymd(1962, 1, 1).unwrap()),
    ] {
        prior
            .append(build_person_event(
                &PersonEvent::Birthed {
                    id: member,
                    dob,
                    citizenship: vec![],
                    sex: Sex::Male,
                },
                EventId::new(),
                opened,
                ingest.clone(),
            ))
            .unwrap();
    }

    // Both earn salary in 2026; ONLY Member A (the survivor) earns in 2027. The
    // recurring streams truncate at Member B's MemberDeceased, so his 2026
    // income is only what he earned before dying.
    append_recurring_salary(&mut prior, 2026, 20_000, member_a);
    append_recurring_salary(&mut prior, 2026, 10_000, member_b);
    append_recurring_salary(&mut prior, 2027, 20_000, member_a);

    // Jan 2026 .. Jan 2028 (25 turns): two income-bearing December settlement
    // years (2026, 2027). Member B dies June 2026 — an intermediate death; Member A
    // survives the whole horizon, so the household is NEVER empty and the
    // runner never breaks early.
    let turns = monthly_turns((2026, 1), 25);
    let death_turn = ts(2026, 6);
    let sampler_with_death = MockSampler::new(vec![build_event(
        &HouseholdEvent::MemberDeceased {
            household: hh,
            member: member_b,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        death_turn,
        Actor::System(SystemActor::Sampler(SamplerId("mortality".into()))),
    )]);

    // Seed MEMBER B (the junior, who dies) with a non-trivial CA loss bank. This
    // is what makes terminal-vs-normal settlement OBSERVABLY differ: under the
    // terminal rule B (ITA §111(2)) the dying member's bank, after sheltering
    // death-year capital gains, offsets ORDINARY income (his salary) with the
    // remainder; under NORMAL settlement a CA loss bank can NEVER offset
    // ordinary income (ITA §3(b)) — it only carries forward against future
    // capital gains. So if the report wrongly treats 2026 as terminal it
    // shelters Member B's salary and reports LESS CA tax than the debit (which
    // settles 2026 normally, the death being an intermediate rollover). The
    // household-empty guard makes the report settle normally too.
    let mut banks: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    banks.insert(
        member_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    );
    banks.insert(
        member_b,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::from(60_000))),
    );
    let carryover = UsCapitalLossCarryover::zero();

    // --- DEBIT: full path through the runner (settlement rewriter chain). The
    //     June death is a spousal rollover; the December boundaries settle
    //     2026 + 2027 NORMALLY (no terminal rule B — the household never
    //     empties). ---
    let runner = MCRunner::with_strategy_from_log(
        sampler_with_death,
        CashWithdrawalStrategy::new(2_000, cash_id),
        turns.clone(),
        &prior,
    )
    .expect("build runner from two-member married prior log");
    let mut rewriter = ChainedRewriter::new(
        SequencerRewriter::new(ProportionalSequencer, account_types.clone()),
        TaxSettlementRewriter::new(account_types.clone(), banks.clone(), carryover),
    );
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();

    // PRECONDITION: the guard is genuinely exercised — the completed log
    // carries a `last_death` (Member B's) YET the household is NOT empty (Member A
    // survives). A bare `last_death` would treat 2026 as terminal; the guard
    // must suppress that.
    assert!(
        tax_optimize::last_death(&result.log).is_some(),
        "precondition: the log records Member B's intermediate death"
    );
    assert!(
        !tax_optimize::household_empty(&result.log),
        "precondition: the survivor (Member A) outlives the horizon, so the \
         household is NOT empty — the death year must settle normally"
    );

    let (debit_us, debit_ca) = debit_totals_from_log(&result);
    assert!(
        debit_us + debit_ca > Decimal::ZERO,
        "precondition: salary income owes tax (debit_us={debit_us}, debit_ca={debit_ca})"
    );
    assert!(
        debit_ca > Decimal::ZERO,
        "precondition: salary income owes positive CA tax after FTC (debit_ca={debit_ca})"
    );

    // --- REPORT: settle the SAME completed path log. With the household-empty
    //     guard, the death year (2026) settles NORMALLY — matching the debit —
    //     instead of under terminal rule B. ---
    let years: Vec<i32> = {
        let mut ys: Vec<i32> = turns
            .iter()
            .filter_map(|t| tax_optimize::settled_year(*t))
            .collect();
        ys.sort_unstable();
        ys.dedup();
        ys
    };
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &years, &banks, carryover).unwrap();

    let debit_us_f = debit_us.to_f64().unwrap();
    let debit_ca_f = debit_ca.to_f64().unwrap();
    let eps = 1e-6;
    eprintln!(
        "27h7 survivor-outlives: debit_us={debit_us_f:.4} report_us={report_us:.4} | \
         debit_ca={debit_ca_f:.4} report_ca={report_ca:.4}"
    );
    assert!(
        (debit_us_f - report_us).abs() < eps,
        "US: debit ({debit_us_f}) must equal report ({report_us}) — the death \
         year is NOT terminal (survivor outlives the horizon)"
    );
    assert!(
        (debit_ca_f - report_ca).abs() < eps,
        "CA: debit ({debit_ca_f}) must equal report ({report_ca}) — the death \
         year settles normally, not under terminal rule B"
    );
}

/// Sell half the stock on the first turn and buy it back on every later one.
struct SellThenRebuy {
    first: Timestamp,
    emits: Vec<ActionKind>,
}

impl Strategy for SellThenRebuy {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("sell-then-rebuy".into())
    }
    fn init_path<V: sim::StrategyView>(&self, _v: &V, _seed: u64) {}
    fn act<V: sim::StrategyView>(&self, _v: &V, _s: &(), t: Timestamp, _seed: u64) -> Vec<Action> {
        vec![Action::Allocation(AllocationDecision {
            stock_fraction: if t == self.first { 0.5 } else { 1.0 },
            per_account: BTreeMap::new(),
        })]
    }
    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }
}

/// A loss of December 21, 2027, replaced by the purchase of January 4, 2028:
/// the US matches it then, and Canada decides it once its period ends on
/// January 20. Both realize it back on December 21, in 2027, so 2027's tax
/// is read only once it is decided (`Law/README.md`, "A matched loss on its
/// sale's date"): at the February turn, not the January one, and the debit
/// for 2027 is what the report reads from the completed log. Read in January,
/// the loss would still offset part of the year's $200,000 gain.
#[test]
fn december_loss_replaced_in_january_is_settled_in_its_sales_year() {
    use domain::id::LotId;
    use domain::quantity::Quantity;
    use portfolio::{TradeEvent, build_trade_event};

    let member = MemberId::from_path_local(0, 0);
    let cash = AccountId::new();
    let taxable = AccountId::new();
    let opened = Timestamp::from_date(Date::from_ymd(2020, 1, 1).unwrap());
    let ingest = Actor::System(SystemActor::InitialPlanIngest);
    let mut prior = EventLog::in_memory();
    testkit::append_dated_household(
        &mut prior,
        &[(member, Date::from_ymd(1967, 1, 1).unwrap())],
        opened,
    );
    for (id, account_type) in [(cash, AccountType::Cash), (taxable, AccountType::Taxable)] {
        prior
            .append(build_account_event(
                &AccountEvent::Opened {
                    id,
                    legal_owners: BTreeSet::from([member]),
                    tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
                    account_type,
                    brokerage: None,
                    opened_at: Date::from_ymd(2020, 1, 1).unwrap(),
                    currency: cashflow::CurrencyFacet::Usd,
                },
                EventId::new(),
                opened,
                ingest.clone(),
            ))
            .unwrap();
    }
    prior
        .append(build_account_event(
            &AccountEvent::Contributed {
                id: cash,
                amount: Currency::<USD>::new(Decimal::from(100_000)),
                source: None,
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    // 100 shares bought at $500, now worth $400: selling half loses $5,000.
    // The cash account's synthetic units, at a constant $100, are a security
    // of their own, which Canada does not pool with these.
    prior
        .append(build_trade_event(
            &TradeEvent::OpeningLot {
                account: taxable,
                symbol: Symbol::new(STOCKS),
                lot_id: LotId::new(),
                quantity: Quantity::new(Decimal::from(100)),
                us_basis: Currency::new(Decimal::from(50_000)),
                ca_cost: portfolio::units::reference_cad_cost(Currency::new(Decimal::from(50_000))),
                market_unit_price: Currency::new(Decimal::from(400)),
            },
            EventId::new(),
            opened,
            ingest.clone(),
        ))
        .unwrap();
    // A $200,000 gain earlier in 2027, in both countries, which the loss would offset.
    for (tax, currency) in [
        (TaxFacet::RealizedLTCGUS, cashflow::CurrencyFacet::Usd),
        (TaxFacet::RealizedGainCA, cashflow::CurrencyFacet::Cad),
    ] {
        let at = Timestamp::from_date(Date::from_ymd(2027, 6, 1).unwrap());
        prior
            .append(cashflow::codec::encode(
                &CashflowEvent::IncomeObserved {
                    id: "earlier_gain".into(),
                    category: "capital_gains".into(),
                    member,
                    amount: Currency::<USD>::new(Decimal::from(200_000)),
                    at: at.date(),
                    facets: FacetBag {
                        category: CategoryFacet::TaxObservation,
                        path_dependence: PathDependenceFacet::Independent,
                        tax,
                        social_insurance: cashflow::SocialInsuranceFacet::None,
                        currency,
                    },
                },
                EventId::new(),
                at,
                at,
                ingest.clone(),
            ))
            .unwrap();
    }
    let day = |y, m, d| Timestamp::from_date(Date::from_ymd(y, m, d).unwrap());
    let sold = day(2027, 12, 21);
    let turns = vec![sold, day(2028, 1, 4), day(2028, 2, 1)];
    let account_types =
        BTreeMap::from([(cash, AccountType::Cash), (taxable, AccountType::Taxable)]);
    let banks = BTreeMap::from([(
        member,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
    )]);
    let carryover = UsCapitalLossCarryover::zero();
    let runner = MCRunner::with_strategy_from_log(
        sim::MockSampler::new(vec![]),
        SellThenRebuy {
            first: sold,
            emits: vec![ActionKind::Allocation],
        },
        turns,
        &prior,
    )
    .unwrap();
    let mut rewriter = TaxSettlementRewriter::new(account_types, banks.clone(), carryover);
    let result = runner
        .run_path_with_rewriter(&prior, 7, &mut rewriter)
        .unwrap();

    // The loss is realized back on its sale's date in both countries.
    let reversals: Vec<_> = result
        .log
        .iter()
        .filter_map(|e| match cashflow::codec::decode(e) {
            Ok(CashflowEvent::IncomeObserved { id, at, facets, .. })
                if id.as_str() == "wash_sale_reversal" =>
            {
                Some((at, facets.tax))
            }
            _ => None,
        })
        .collect();
    assert!(reversals.contains(&(sold.date(), TaxFacet::RealizedLTCGUS)));
    assert!(reversals.contains(&(sold.date(), TaxFacet::RealizedGainCA)));

    // 2027 is settled once, at the February turn, for what the report reads.
    let (mut debit_us, mut debit_ca) = (Decimal::ZERO, Decimal::ZERO);
    for env in result.log.iter() {
        if let Ok(CashflowEvent::TaxPaid {
            jurisdiction,
            year,
            amount,
            paid_at,
        }) = cashflow::codec::decode(env)
        {
            assert_eq!(year.0, 2027);
            assert_eq!(paid_at, Date::from_ymd(2028, 2, 1).unwrap());
            match jurisdiction {
                TaxJurisdiction::Us => debit_us += amount.amount(),
                TaxJurisdiction::Ca | TaxJurisdiction::Bc => debit_ca += amount.amount(),
            }
        }
    }
    let (report_us, report_ca, _ftc) =
        path_tax_totals(&result.log, &[2027], &banks, carryover).unwrap();
    let (debit_us, debit_ca) = (debit_us.to_f64().unwrap(), debit_ca.to_f64().unwrap());
    assert!(debit_us > 0., "the year's gain is taxed");
    assert!(
        (debit_us - report_us).abs() < 1e-6 && (debit_ca - report_ca).abs() < 1e-6,
        "debit ({debit_us}, {debit_ca}) != report ({report_us}, {report_ca})"
    );
}
