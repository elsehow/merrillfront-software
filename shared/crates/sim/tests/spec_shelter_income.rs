//! Does each country tax, as it arises, what `shared/spec` says it does?
//!
//! `Merrillfront/Law/Taxed.lean` says what a country's law for a tax year
//! taxes of the gains a household's books realize: the gains realized on
//! dates in that year, in the accounts it does not shelter
//! (`TaxTreatment.taxed`). A gain falls in the tax year of the date it is
//! realized: a sale on December 31 counts in that year, one on January 1 in
//! the next. `Simulator/Lots/Spec.lean` keeps the record beside the books:
//! every gain, with its date and its account, in every account alike
//! (`Kept.realized`). Which accounts each country shelters is our reading, in
//! `tax::treatment`: the US shelters an RRSP, an IRA, a 529 plan and an HSA,
//! not a TFSA; Canada shelters an RRSP, a TFSA and an IRA, not a 529 plan or
//! an HSA.
//!
//! These tests transcribe `taxed` and run `Lots/Examples.lean`'s invented
//! taxpayer, a US citizen resident in Canada, through the simulator: ten
//! shares bought on January 5, 2026 for $1,000 and sold for $1,400, a gain of
//! $400, in an ordinary account, an RRSP, a TFSA and a 529 plan on June 1,
//! 2026, and in the ordinary account on December 31, 2026 and on January 1,
//! 2027. Each sale is a rebalance inside its account, so no money leaves it.
//! What production taxes is what its tax projection puts on each country's
//! return for the year from the run's log: the realized gains of Schedule D
//! on the US return, the capital gains of line 12700 on Canada's. Both
//! countries' books are run with the same costs, at parity, as the spec's
//! examples are, so a sale realizes the same gain in each.
//!
//! The spec states gains only. Production taxes interest and dividends paid
//! into an account on the same shelters; a test pays a dividend into each
//! account.
//!
//! The last tests run one household of the same accounts through the
//! runner, without a custody opening and from one on the proved books, and
//! check that they tax the same gains, the spec's.
//!
//! Every input is invented.
use cashflow::CashflowEvent;
use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, CurrencyFacet, ExchangeRate, USD};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::rate::ReturnRate;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use sim::action::{Action, AllocationDecision};
use sim::{BlockBootstrapSampler, Column, MCRunner, MockStrategy};
use std::collections::BTreeMap;
use tax::treatment::{CANADA, TaxTreatment, US};
use tax::{Jurisdiction, TaxLineKey, TaxReturnProjection, lines};

/// A hundredth of a cent.
const TOLERANCE: f64 = 1e-4;

fn day(y: i32, m: u32, d: u32) -> Date {
    Date::from_ymd(y, m, d).unwrap()
}

fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

fn plan529() -> AccountType {
    AccountType::Plan529 {
        beneficiary: MemberId::from_path_local(9, 9),
    }
}

// --- The spec ----------------------------------------------------------------

/// `Realized` (`Law/Taxed.lean`): a gain realized on a date, in an account, in
/// dollars; negative for a loss. Each example's account is the only one of
/// its kind, so its type names it.
struct Realized {
    date: Date,
    account: AccountType,
    gain: f64,
}

/// `TaxTreatment.taxed`: what a country's law for `year` taxes of the record,
/// the gains realized on dates in that year in the accounts it does not
/// shelter. The tax year of a date is its calendar year (`Date.taxYear`).
fn taxed(treatment: &TaxTreatment, year: i32, record: &[Realized]) -> f64 {
    record
        .iter()
        .filter(|r| r.date.year() == year && !treatment.shelters(r.account))
        .map(|r| r.gain)
        .sum()
}

/// `Lots/Examples.lean`'s `sale`: ten shares bought on January 5, 2026 for
/// $1,000 in `account` and sold on `sold` for $1,400. The books record the
/// gain on the day of the sale, in its account.
fn sale_record(account: AccountType, sold: Date) -> Vec<Realized> {
    vec![Realized {
        date: sold,
        account,
        gain: 400.,
    }]
}

// --- Production --------------------------------------------------------------

/// No market movement, the US and Canadian dollars at parity, and `dividend`
/// a month's US qualified dividend yield.
fn sampler(dividend: f64) -> BlockBootstrapSampler {
    let flat = |symbol: &str, value: f64| Column::Sampled {
        symbol: Symbol::new(symbol),
        series: vec![ReturnRate::new(Decimal::try_from(value).unwrap()); 24],
    };
    BlockBootstrapSampler::from_columns(
        vec![
            flat("SYNTH_STOCKS", 0.),
            flat("SYNTH_BONDS", 0.),
            flat("SYNTH_CADUSD", 1.),
            flat("SYNTH_DIV_US_QUAL", dividend),
        ],
        1,
        0,
        Timestamp::from_date(day(2026, 1, 1)),
        SamplerId("spec-shelter".into()),
    )
}

/// The account of `kind`, held as `holding` says, holding the ten shares
/// bought on January 5, 2026 for $1,000, and C$1,000 in Canada's books, now
/// worth $1,400.
fn opened(kind: AccountType, holding: TaxAttribution) -> (EventLog, AccountId) {
    let account = AccountId::new();
    let bought = Timestamp::from_date(day(2026, 1, 5));
    let mut log = EventLog::in_memory();
    log.append(build_account_event(
        &AccountEvent::Opened {
            id: account,
            legal_owners: holding.owners().into_iter().collect(),
            tax_attribution: holding,
            account_type: kind,
            brokerage: None,
            opened_at: day(2026, 1, 5),
            currency: CurrencyFacet::Usd,
        },
        EventId::new(),
        bought,
        ingest(),
    ))
    .unwrap();
    log.append(build_trade_event(
        &TradeEvent::OpeningLot {
            account,
            symbol: Symbol::new("SYNTH_STOCKS"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::from(10)),
            us_basis: Currency::new(Decimal::from(1_000)),
            ca_cost: Currency::<CAD>::new(Decimal::from(1_000)),
            market_unit_price: Currency::new(Decimal::from(140)),
        },
        EventId::new(),
        bought,
        ingest(),
    ))
    .unwrap();
    (log, account)
}

/// The taxpayer's account of `kind`, run for one turn on `on`: the account is
/// moved to `stocks` of its value in stocks, so none sells every share for
/// bonds and all holds them. A dividend paid into the account is reinvested
/// in it.
fn run(kind: AccountType, on: Date, stocks: f32, dividend: f64) -> Run {
    let owner = MemberId::new();
    run_held(
        kind,
        TaxAttribution::SoleOwner(owner),
        owner,
        on,
        stocks,
        dividend,
    )
}

/// [`run`] for an account held as `holding`, reading `owner`'s Canadian
/// return.
fn run_held(
    kind: AccountType,
    holding: TaxAttribution,
    owner: MemberId,
    on: Date,
    stocks: f32,
    dividend: f64,
) -> Run {
    let (prior, account) = opened(kind, holding);
    let strategy = MockStrategy::new(
        StrategyId("spec-shelter".into()),
        Action::Allocation(AllocationDecision {
            stock_fraction: stocks,
            per_account: BTreeMap::new(),
        }),
    );
    let result = MCRunner::with_strategy_from_log(
        sampler(dividend),
        strategy,
        vec![Timestamp::from_date(on)],
        &prior,
    )
    .expect("an invented taxpayer runs")
    .with_foreign_dividend_emission()
    .run_path(&prior, 0);
    Run {
        log: result.log,
        owner,
        account,
    }
}

struct Run {
    log: EventLog,
    owner: MemberId,
    account: AccountId,
}

/// Each country's return for a year, as production's tax projection folds it
/// from the run's log, at parity.
struct Returns {
    us: tax::AnnualReturn<USD>,
    canada: tax::AnnualReturn<CAD>,
}

impl Run {
    fn returns(&self, year: i32) -> Returns {
        let parity =
            ExchangeRate::<CAD, USD>::new(Decimal::ONE, Timestamp::from_date(day(2026, 1, 1)));
        let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us).with_fx_rate(parity);
        let mut canada = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, self.owner)
            .with_fx_rate(parity);
        for envelope in self
            .log
            .iter()
            .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        {
            let event: CashflowEvent = cashflow::codec::decode(envelope).unwrap();
            us.observe(&event);
            canada.observe(&event);
        }
        Returns {
            us: us.return_for_year(tax::TaxYear(year)),
            canada: canada.return_for_year(tax::TaxYear(year)),
        }
    }

    /// What production taxes of the year's realized gains: on the US return,
    /// Schedule D's short and long terms; on Canada's, line 12700, before the
    /// inclusion rate.
    fn gains(&self, year: i32) -> (f64, f64) {
        let returns = self.returns(year);
        let us = [
            lines::US_1040_SCH_D_SHORT_TERM,
            lines::US_1040_SCH_D_LONG_TERM,
        ]
        .into_iter()
        .map(|line| amount(&returns.us.line_items, line))
        .sum();
        (
            us,
            amount(&returns.canada.line_items, lines::CA_T1_LINE_12700),
        )
    }

    /// The dates of the sales the log records in the account.
    fn sold_on(&self) -> Vec<Date> {
        self.log
            .iter()
            .filter(|e| e.variant == "TradeEvent::Sell")
            .filter(|e| {
                matches!(portfolio::codec::trade::decode(e).unwrap(),
                    TradeEvent::Sell { account, .. } if account == self.account)
            })
            .map(|e| e.occurred_at.date())
            .collect()
    }
}

fn amount<C: domain::currency::CurrencyTag>(
    lines: &BTreeMap<TaxLineKey, Currency<C>>,
    line: &str,
) -> f64 {
    lines
        .get(&TaxLineKey::from(line))
        .map_or(0., |amount| amount.to_f64_lossy())
}

/// Production taxes, for `year`, what the spec's `taxed` takes of `record` in
/// each country.
fn agree(run: &Run, record: &[Realized], year: i32, what: &str) -> (f64, f64) {
    let (us, canada) = run.gains(year);
    let (us_spec, canada_spec) = (taxed(&US, year, record), taxed(&CANADA, year, record));
    assert!(
        (us - us_spec).abs() <= TOLERANCE,
        "{what}, {year}: the US taxes {us}, the spec {us_spec}"
    );
    assert!(
        (canada - canada_spec).abs() <= TOLERANCE,
        "{what}, {year}: Canada taxes {canada}, the spec {canada_spec}"
    );
    (us_spec, canada_spec)
}

// --- Each account, sold on June 1, 2026 --------------------------------------

/// `Lots/Examples.lean`, "Each account, sold on June 1, 2026": a TFSA's gain
/// is taxed by the US and not by Canada, which shelters it; an RRSP's by
/// neither, the US under the treaty; a 529 plan's by Canada and not by the
/// US; an ordinary account's by both. The spec's numbers are checked too, so
/// the transcription cannot agree with production by both being wrong.
#[test]
fn each_country_taxes_a_sale_in_the_accounts_it_does_not_shelter() {
    let june = day(2026, 6, 1);
    for (kind, us, canada) in [
        (AccountType::Tfsa, 400., 0.),
        (AccountType::Rrsp, 0., 0.),
        (plan529(), 0., 400.),
        (AccountType::Taxable, 400., 400.),
    ] {
        let run = run(kind, june, 0., 0.);
        let record = sale_record(kind, june);
        let what = format!("{kind:?}");
        assert_eq!(agree(&run, &record, 2026, &what), (us, canada), "{what}");
        // Nothing in 2027.
        assert_eq!(agree(&run, &record, 2027, &what), (0., 0.), "{what}");
    }
}

/// Claiming Canada taxes the TFSA's gain, or the US the 529 plan's, fails:
/// production puts neither on that return.
#[test]
fn neither_country_taxes_a_gain_in_an_account_it_shelters() {
    let june = day(2026, 6, 1);
    let (_, canada) = run(AccountType::Tfsa, june, 0., 0.).gains(2026);
    assert!(
        canada.abs() <= TOLERANCE,
        "Canada taxes the TFSA's {canada}"
    );
    let (us, _) = run(plan529(), june, 0., 0.).gains(2026);
    assert!(us.abs() <= TOLERANCE, "the US taxes the 529 plan's {us}");
    // The RRSP's is on neither return.
    assert_eq!(run(AccountType::Rrsp, june, 0., 0.).gains(2026), (0., 0.));
}

/// The record beside the books: a sale in an account some country taxes is
/// logged on its trade date, in the account it sold from.
#[test]
fn a_taxed_sale_is_recorded_on_its_date_in_its_account() {
    let june = day(2026, 6, 1);
    for kind in [
        AccountType::Taxable,
        AccountType::Tfsa,
        plan529(),
        AccountType::Hsa,
    ] {
        assert_eq!(run(kind, june, 0., 0.).sold_on(), vec![june], "{kind:?}");
    }
}

/// Each owner's part of a gain, as the account's holding divides it
/// (`TaxAttribution::divide`), goes on that owner's return: a 529 plan held in
/// common, three quarters Ada's and a quarter Ben's, puts $300 of its $400 on
/// Ada's Canadian return and $100 on Ben's, and nothing on the US return.
#[test]
fn each_owners_part_of_a_gain_goes_on_their_own_return() {
    use domain::contribution_share::ContributionShare;
    let (ada, ben) = (MemberId::new(), MemberId::new());
    let share = |s: &str| ContributionShare::new(s.parse().unwrap()).unwrap();
    let in_common = TaxAttribution::split_by_contribution(BTreeMap::from([
        (ada, share("0.75")),
        (ben, share("0.25")),
    ]))
    .unwrap();
    let june = day(2026, 6, 1);
    for (owner, part) in [(ada, 300.), (ben, 100.)] {
        let run = run_held(plan529(), in_common.clone(), owner, june, 0., 0.);
        let (us, canada) = run.gains(2026);
        assert!(us.abs() <= TOLERANCE, "the US taxes {us}");
        assert!(
            (canada - part).abs() <= TOLERANCE,
            "{part}: Canada taxes {canada}"
        );
    }
}

// --- December 31 and January 1 -----------------------------------------------

/// `Lots/Examples.lean`, "December 31 and January 1": sold on December 31,
/// 2026, the ordinary account's gain counts in 2026, in both countries, and
/// not in 2027; sold on January 1, 2027, it counts in 2027 and not in 2026.
#[test]
fn a_gain_counts_in_the_tax_year_of_its_date() {
    let december = day(2026, 12, 31);
    let run_december = run(AccountType::Taxable, december, 0., 0.);
    let record = sale_record(AccountType::Taxable, december);
    assert_eq!(
        agree(&run_december, &record, 2026, "December 31"),
        (400., 400.)
    );
    assert_eq!(agree(&run_december, &record, 2027, "December 31"), (0., 0.));

    let january = day(2027, 1, 1);
    let run_january = run(AccountType::Taxable, january, 0., 0.);
    let record = sale_record(AccountType::Taxable, january);
    assert_eq!(agree(&run_january, &record, 2026, "January 1"), (0., 0.));
    assert_eq!(
        agree(&run_january, &record, 2027, "January 1"),
        (400., 400.)
    );
}

// --- Interest and dividends, beyond the spec ---------------------------------

/// A dividend paid into each account, which holds $1,400 of stock: a month's
/// 1% US qualified dividend, $14, reinvested in the account. Production taxes
/// it on the same shelters as a gain: a TFSA's on the US return alone (line
/// 3a), a 529 plan's or an HSA's on Canada's alone (foreign income, line
/// 12100), an ordinary account's on both and an RRSP's on neither. The spec
/// does not state income yet (`Law/README.md`); this is production's reading
/// of `taxed` for it.
#[test]
fn a_dividend_is_taxed_in_the_accounts_its_country_does_not_shelter() {
    let june = day(2026, 6, 1);
    for kind in [
        AccountType::Tfsa,
        plan529(),
        AccountType::Hsa,
        AccountType::Rrsp,
        AccountType::Taxable,
    ] {
        let returns = run(kind, june, 1., 0.01).returns(2026);
        let us = amount(&returns.us.line_items, lines::US_1040_LINE_3A);
        let canada = amount(&returns.canada.line_items, lines::CA_T1_LINE_12100_FOREIGN);
        let paid = |shelters: bool| if shelters { 0. } else { 14. };
        assert!(
            (us - paid(US.shelters(kind))).abs() <= TOLERANCE,
            "{kind:?}: the US taxes {us}"
        );
        assert!(
            (canada - paid(CANADA.shelters(kind))).abs() <= TOLERANCE,
            "{kind:?}: Canada taxes {canada}"
        );
    }
}

// --- With a pooled cost book ---------------------------------------------------

/// Withdraws all of each named account's $1,400 on the turn, through the
/// accounts' own fold, as a strategy does, so each sells its ten shares.
#[derive(Clone)]
struct WithdrawAll {
    from: BTreeMap<AccountId, f64>,
}

impl sim::strategy::Strategy for WithdrawAll {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("spec-shelter-withdraw".into())
    }
    fn init_path<V: sim::StrategyView>(&self, _: &V, _: u64) {}
    fn emits(&self) -> &[sim::action::ActionKind] {
        &[sim::action::ActionKind::Withdrawal]
    }
    fn act<V: sim::StrategyView>(&self, _: &V, _: &(), _: Timestamp, _: u64) -> Vec<Action> {
        let total: f64 = self.from.values().sum();
        vec![Action::Withdrawal(sim::action::WithdrawalDecision::new(
            Currency::from_f64(total),
            Currency::zero(),
            Currency::zero(),
            self.from
                .iter()
                .map(|(id, amount)| (*id, Currency::from_f64(*amount)))
                .collect(),
        ))]
    }
    fn fold_portfolio<V: sim::StrategyView>(
        &self,
        mut prior: sim::portfolio_state::PortfolioState,
        _: &(),
        actions: &[Action],
        _: &V,
        t: Timestamp,
    ) -> sim::portfolio_state::PortfolioState {
        let Action::Withdrawal(wd) = &actions[0] else {
            unreachable!("a withdrawal")
        };
        let total: f64 = self.from.values().sum();
        prior.fold_accounts(sim::portfolio_state::AccountFold {
            at: t.date(),
            aggregate_ending_balance: (prior.total_balance() - total).max(0.),
            stock_fraction: prior.aggregate_stock_fraction(),
            per_account_stock_fraction: &BTreeMap::new(),
            returns_a: 0.,
            returns_b: 0.,
            withdrawal_total: total,
            attribution: &wd.per_account_attribution,
            income: 0.,
        });
        prior
    }
}

/// The invented taxpayer's household: an account of each of `kinds`, each
/// holding the ten shares bought on January 5, 2026 for $1,000 and C$1,000,
/// now worth $1,400, all the taxpayer's own.
fn household(kinds: &[AccountType]) -> (EventLog, MemberId, Vec<AccountId>) {
    let owner = MemberId::new();
    let bought = Timestamp::from_date(day(2026, 1, 5));
    let mut log = EventLog::in_memory();
    let mut ids = vec![];
    for kind in kinds {
        let account = AccountId::new();
        ids.push(account);
        log.append(build_account_event(
            &AccountEvent::Opened {
                id: account,
                legal_owners: [owner].into(),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: *kind,
                brokerage: None,
                opened_at: day(2026, 1, 5),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            bought,
            ingest(),
        ))
        .unwrap();
        log.append(build_trade_event(
            &TradeEvent::OpeningLot {
                account,
                symbol: Symbol::new("SYNTH_STOCKS"),
                lot_id: LotId::new(),
                quantity: Quantity::new(Decimal::from(10)),
                us_basis: Currency::new(Decimal::from(1_000)),
                ca_cost: Currency::<CAD>::new(Decimal::from(1_000)),
                market_unit_price: Currency::new(Decimal::from(140)),
            },
            EventId::new(),
            bought,
            ingest(),
        ))
        .unwrap();
    }
    (log, owner, ids)
}

/// The pooled cost book of `log`'s household: its ordinary accounts bound
/// with their costs, and its other accounts admitted as the scoring
/// command's custody source admits them, each lot one share of one declared
/// property; and each account's future purchases, in named funds.
fn pooled_opening(log: &EventLog) -> sim::opening_sales::PooledOpening {
    use sim::portfolio_state::purchases::{Instrument, PurchasePolicy, PurchaseProperty};
    use tax::custody::{Custody, PropertyBinding};
    let holdings = portfolio::project_holdings(log).unwrap();
    let accounts = events::project(log, &portfolio::AccountProjection, None).unwrap();
    let ordinary = |id: &AccountId| {
        matches!(
            accounts[id].account_type,
            AccountType::Taxable | AccountType::CaNonRegistered
        )
    };
    let bindings = |ordinary_ones: bool| -> Vec<PropertyBinding> {
        holdings
            .per_account
            .iter()
            .filter(|(id, _)| ordinary(id) == ordinary_ones)
            .flat_map(|(id, held)| {
                held.lots.iter().map(|lot| PropertyBinding {
                    account: *id,
                    lot: lot.id,
                    // One property a security.
                    property: format!("declared-{}", lot.symbol.as_str()),
                    shares_per_native_unit: Decimal::ONE,
                })
            })
            .collect()
    };
    let others = accounts
        .iter()
        .filter(|(id, _)| !ordinary(id))
        .map(|(id, account)| (*id, account.clone()))
        .collect();
    let mut custody = Custody::open(&accounts, &holdings, &bindings(true)).unwrap();
    custody
        .bind_observed_holdings(&others, &holdings, &bindings(false))
        .unwrap();
    let fund = |symbol: &str, price: f64| {
        (
            Symbol::new(symbol),
            Instrument {
                fraction: 1.,
                opening_price_usd: price,
            },
        )
    };
    let property = |symbol: &str, property: &str| {
        (
            Symbol::new(symbol),
            PurchaseProperty {
                property: property.into(),
                shares_per_native_unit: Decimal::ONE,
            },
        )
    };
    sim::opening_sales::PooledOpening {
        fund_history: Default::default(),
        custody,
        valuation: cashflow::accounting::AccountingValuation::new(Decimal::ONE, Decimal::ONE)
            .unwrap(),
        purchase_policies: accounts
            .keys()
            .map(|id| {
                (
                    *id,
                    PurchasePolicy {
                        equity: [fund("VTI", 140.)].into(),
                        bond: [fund("BND", 100.)].into(),
                    },
                )
            })
            .collect(),
        purchase_properties: accounts
            .keys()
            .map(|id| {
                (
                    *id,
                    [
                        property("VTI", "declared-VTI"),
                        property("BND", "declared-BND"),
                    ]
                    .into(),
                )
            })
            .collect(),
        cash_growth: BTreeMap::new(),
        usd_cash: None,
        cad_cash: None,
        cash_reserve: None,
        acquisition_history: Default::default(),
    }
}

/// Runs `log`'s household through the runner without a custody opening, and
/// from one on the proved books, with the same strategy, and gives each run.
fn both_runners<St: sim::strategy::Strategy + Clone>(
    log: &EventLog,
    owner: MemberId,
    on: Date,
    strategy: St,
) -> [(Run, &'static str); 2] {
    let turns = vec![Timestamp::from_date(on)];
    let unpooled =
        MCRunner::with_strategy_from_log(sampler(0.), strategy.clone(), turns.clone(), log)
            .expect("an invented household runs")
            .run_path(log, 0);
    let custody = sim::opening_sales::initial_state_routed(
        log,
        Some(on),
        Some(pooled_opening(log)),
        &Default::default(),
    )
    .expect("an invented household opens on the proved books");
    let proved = MCRunner::with_strategy_and_portfolio(sampler(0.), strategy, turns, custody)
        .run_path(log, 0);
    // A custody opening keeps the proved books, realizing, as its cost book;
    // so does a path without one, by default.
    assert!(proved.portfolio_state.proved_books_open());
    assert!(proved.portfolio_state.opened_from_custody());
    assert!(unpooled.portfolio_state.proved_books_open());
    let run = |log| Run {
        log,
        owner,
        account: AccountId::new(),
    };
    [
        (run(unpooled.log), "without a custody opening"),
        (run(proved.log), "from custody on the proved books"),
    ]
}

/// What each run taxes in 2026 and 2027, checked against the spec's `taxed`
/// of `kinds`' sales on `on`, with every account's sale logged on its date.
fn agree_in_both(
    runs: [(Run, &'static str); 2],
    ids: &[AccountId],
    kinds: &[AccountType],
    on: Date,
) {
    let record: Vec<_> = kinds
        .iter()
        .flat_map(|kind| sale_record(*kind, on))
        .collect();
    let mut taxed_by = vec![];
    for (run, what) in runs {
        // Each account's sale is logged on its trade date, in its account.
        let sold: Vec<_> = run
            .log
            .iter()
            .filter(|e| e.variant == "TradeEvent::Sell")
            .map(|e| match portfolio::codec::trade::decode(e).unwrap() {
                TradeEvent::Sell { account, .. } => (account, e.occurred_at.date()),
                _ => unreachable!("a sale"),
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect();
        let mut expected: Vec<_> = ids.iter().map(|id| (*id, on)).collect();
        expected.sort();
        assert_eq!(sold, expected, "{what}");
        assert_eq!(agree(&run, &record, 2026, what), (800., 1_200.), "{what}");
        assert_eq!(agree(&run, &record, 2027, what), (0., 0.), "{what}");
        taxed_by.push(run.gains(2026));
    }
    assert_eq!(taxed_by[0], taxed_by[1]);
}

/// The accounts of the household of `both_runners`' tests: an ordinary
/// account, a TFSA, a 529 plan and an HSA.
fn shelter_kinds() -> [AccountType; 4] {
    [
        AccountType::Taxable,
        AccountType::Tfsa,
        plan529(),
        AccountType::Hsa,
    ]
}

/// The same invented household through both runners: an ordinary account, a
/// TFSA, a 529 plan and an HSA, each selling its ten shares for $1,400 on
/// June 1, 2026 to pay a withdrawal. Without a custody opening and from
/// custody on the proved books, each gain is taxed where the spec's `taxed`
/// taxes it: the ordinary account's $400 in both countries, the TFSA's on the
/// US return alone, the 529 plan's and the HSA's on Canada's alone, $800 in
/// the US and $1,200 in Canada. Canada pools the 529 plan's and the HSA's
/// cost with the ordinary account's; the TFSA is observed, its owner the US's.
#[test]
fn the_custody_runner_taxes_each_accounts_gain_as_the_other_runner_does() {
    let june = day(2026, 6, 1);
    let kinds = shelter_kinds();
    let (log, owner, ids) = household(&kinds);
    let custody = pooled_opening(&log).custody;
    assert_eq!(custody.tax_owner(ids[0]), Ok(owner));
    assert!(custody.tax_owner(ids[1]).is_err());
    assert_eq!(custody.custody_owner(ids[1]), Ok(owner));
    assert_eq!(custody.tax_owner(ids[2]), Ok(owner));
    assert_eq!(custody.tax_owner(ids[3]), Ok(owner));
    let strategy = WithdrawAll {
        from: ids.iter().map(|id| (*id, 1_400.)).collect(),
    };
    agree_in_both(
        both_runners(&log, owner, june, strategy),
        &ids,
        &kinds,
        june,
    );
}

/// The same household, each account moving all its stocks to bonds on June
/// 1, 2026, a rebalance inside the account, as `run` does: the gains are
/// taxed as the withdrawal's are, in each run. From custody the bonds
/// bought are named funds, the 529 plan's and the HSA's at their Canadian
/// cost in the taxpayer's pool.
#[test]
fn the_custody_runner_taxes_each_accounts_rebalance_as_the_other_runner_does() {
    let june = day(2026, 6, 1);
    let kinds = shelter_kinds();
    let (log, owner, ids) = household(&kinds);
    let strategy = MockStrategy::new(
        StrategyId("spec-shelter".into()),
        Action::Allocation(AllocationDecision {
            stock_fraction: 0.,
            per_account: BTreeMap::new(),
        }),
    );
    agree_in_both(
        both_runners(&log, owner, june, strategy),
        &ids,
        &kinds,
        june,
    );
}

/// There is no tax-free sale path: a custody opening that leaves out a TFSA,
/// a 529 plan or an HSA, in which a country taxes what arises, is refused,
/// rather than run with that account's sales taxed nowhere.
#[test]
fn a_custody_opening_that_leaves_out_a_taxed_account_is_refused() {
    for kind in [AccountType::Tfsa, plan529(), AccountType::Hsa] {
        let (log, owner, _) = household(&[kind]);
        let mut opening = pooled_opening(&log);
        let holdings = portfolio::project_holdings(&log).unwrap();
        let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
        opening.custody = tax::custody::Custody::open(&accounts, &holdings, &[]).unwrap();
        let strategy = WithdrawAll {
            from: BTreeMap::new(),
        };
        let refused = MCRunner::with_strategy_from_pooled_log(
            sampler(0.),
            strategy,
            vec![Timestamp::from_date(day(2026, 6, 1))],
            &log,
            opening,
        );
        assert!(refused.is_err(), "{kind:?}");
        // Bound, as the household's opening binds it, it is in the book.
        let id = *accounts.keys().next().unwrap();
        assert_eq!(pooled_opening(&log).custody.custody_owner(id), Ok(owner));
    }
}
