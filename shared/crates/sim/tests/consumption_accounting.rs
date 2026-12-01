//! qgvdaq: real account folds, then runner tax emission. Unlike the legacy
//! MockStrategy tests, these actually debit wealth before the reporting step.
use std::collections::{BTreeMap, BTreeSet};

use cashflow::{CashflowEvent, TaxFacet};
use domain::AccountType;
use domain::currency::{Currency, CurrencyFacet, ExchangeRate};
use domain::id::{AccountId, EventId, LotId, MemberId};
use domain::quantity::Quantity;
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use portfolio::{AccountEvent, AccountHoldings, Holdings, Lot, LotBasis, TradeEvent};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use sim::action::{Action, ActionKind, WithdrawalDecision};
use sim::portfolio_state::{AccountFold, PortfolioState};
use sim::strategy::Strategy;
use sim::withdrawal_sourcing::SleevePriority;
use sim::{FrozenDriver, IdentityRewriter, KernelRunner, MCRunner, MockSampler, StrategyView};

fn date(year: i32, month: u32) -> Date {
    Date::from_ymd(year, month, 1).unwrap()
}

#[derive(Clone, Default)]
struct Step {
    spend: f64,
    income: f64,
    read_nominal_income: bool,
    growth: f64,
    gift: f64,
    priority: SleevePriority,
    attributed: bool,
    cover: f64,
    tax: f64,
    inflation: Option<f64>,
    closing_fx: Option<f64>,
}

impl Step {
    fn income<V: StrategyView>(&self, view: &V, t: Timestamp) -> f64 {
        if self.read_nominal_income {
            view.cashflow()
                .net_income_at_mfn(cashflow::MfnWindow::from_origin(
                    cashflow::YearMonth::from_date(t.date()),
                    1,
                ))[0]
        } else {
            self.income
        }
    }
}

#[derive(Clone)]
struct Spending {
    steps: Vec<Step>,
    account: AccountId,
    cash: Option<AccountId>,
}

impl Strategy for Spending {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("consumption-accounting".into())
    }
    fn init_path<V: StrategyView>(&self, _: &V, _: u64) {}
    fn emits(&self) -> &[ActionKind] {
        &[ActionKind::Withdrawal]
    }
    fn act<V: StrategyView>(&self, view: &V, _: &(), t: Timestamp, _: u64) -> Vec<Action> {
        let step = &self.steps[t.date().month() as usize - 1];
        let mut wd = WithdrawalDecision::new(
            Currency::from_f64(step.spend),
            Currency::zero(),
            Currency::zero(),
            if step.attributed {
                BTreeMap::from([(self.account, Currency::from_f64(step.spend))])
            } else {
                BTreeMap::new()
            },
        );
        if step.cover > 0.0 {
            wd.per_account_attribution = BTreeMap::from([
                (self.account, Currency::from_f64(step.spend - step.cover)),
                (self.cash.unwrap(), Currency::from_f64(step.cover)),
            ]);
        }
        wd.income_offset = Currency::from_f64(step.income(view, t).min(step.spend));
        wd.charitable_inkind = Currency::from_f64(step.gift);
        let mut actions = vec![Action::Withdrawal(wd)];
        if step.tax > 0.0 {
            actions.push(Action::ExogenousDebit {
                per_account_attribution: BTreeMap::from([(
                    self.account,
                    Currency::from_f64(step.tax),
                )]),
                kind: sim::action::ExogenousDebitKind::Tax { payments: vec![] },
            });
        }
        actions
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        mut prior: PortfolioState,
        _: &(),
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let step = &self.steps[t.date().month() as usize - 1];
        let income = step.income(view, t);
        if step.read_nominal_income {
            close(income * prior.basis_price_level(), 100.);
        }
        prior.set_sleeve_priority(step.priority);
        prior.set_cad_to_usd(Some(ExchangeRate::new(Decimal::new(8, 1), t)));
        let detached = if step.cover > 0.0 {
            prior.detach_hedge_bucket(&self.cash.unwrap())
        } else {
            None
        };
        let Action::Withdrawal(wd) = &actions[0] else {
            unreachable!()
        };
        prior.fold_accounts(AccountFold {
            at: t.date(),
            aggregate_ending_balance: (prior.total_balance() + income - step.spend).max(0.0),
            stock_fraction: prior.aggregate_stock_fraction(),
            per_account_stock_fraction: &BTreeMap::new(),
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: step.spend,
            attribution: &wd.per_account_attribution,
            income,
        });
        // The fixed-plan strategy likewise folds cashflow and growth separately.
        // Even an empty second fold must not lose/reprice the first sale.
        if let Some(inflation) = step.inflation {
            prior.grow_with_nominal_contracts(
                step.growth,
                step.growth,
                inflation,
                &BTreeMap::new(),
            );
        } else {
            prior.fold_accounts(AccountFold {
                at: t.date(),
                aggregate_ending_balance: prior.total_balance() * (1.0 + step.growth),
                stock_fraction: prior.aggregate_stock_fraction(),
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: step.growth,
                returns_b: step.growth,
                withdrawal_total: 0.0,
                attribution: &BTreeMap::new(),
                income: 0.0,
            });
        }
        if let Some(fx) = step.closing_fx {
            prior.set_cad_to_usd(Some(ExchangeRate::new(
                Decimal::from_f64_retain(fx).unwrap(),
                t,
            )));
        }
        if let Some((native, currency)) = detached {
            let cash = self.cash.unwrap();
            prior.reattach_hedge_bucket(cash, native, currency);
            let paid = prior.draw_usd_from_hedge_bucket(cash, step.cover);
            prior.credit_usd_to_account(&self.account, paid, t.date());
        }
        prior
    }
}

fn fixture(bonds: bool, extra_cash: Option<f64>) -> (EventLog, PortfolioState, AccountId) {
    fixture_accounting(bonds, extra_cash, false)
}

fn fixture_accounting(
    bonds: bool,
    extra_cash: Option<f64>,
    pooled: bool,
) -> (EventLog, PortfolioState, AccountId) {
    let id = AccountId::new();
    let owner = MemberId::new();
    let mut log = EventLog::in_memory();
    let mut lots = vec![Lot {
        id: LotId::new(),
        symbol: Symbol::new("SYNTH_STOCKS"),
        quantity: Quantity::new(Decimal::from(100)),
        basis: LotBasis {
            us_per_unit: Currency::from_f64(1.0),
            ca_per_unit: Currency::from_f64(1.5),
        },
        market_unit_price: Currency::from_f64(2.0),
        acquired_at: date(2020, 1),
        purchased_at: None,
    }];
    if bonds {
        lots.push(Lot {
            id: LotId::new(),
            symbol: Symbol::new("SYNTH_BONDS"),
            quantity: Quantity::new(Decimal::from(100)),
            basis: LotBasis {
                us_per_unit: Currency::from_f64(0.5),
                ca_per_unit: Currency::from_f64(0.75),
            },
            market_unit_price: Currency::from_f64(1.0),
            acquired_at: date(2020, 1),
            purchased_at: None,
        });
    }
    let mut holdings = Holdings {
        per_account: BTreeMap::from([(
            id,
            AccountHoldings {
                balance: Currency::from_f64(if bonds { 300.0 } else { 200.0 }),
                lots,
            },
        )]),
    };
    let mut types = BTreeMap::from([(id, AccountType::Taxable)]);
    if let Some(cash) = extra_cash {
        let cash_id = AccountId::new();
        types.insert(cash_id, AccountType::Cash);
        holdings.per_account.insert(
            cash_id,
            AccountHoldings {
                balance: Currency::from_f64(cash),
                lots: vec![],
            },
        );
    }
    for (account, ty) in types {
        log.append(portfolio::build_account_event(
            &AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: ty,
                brokerage: None,
                opened_at: date(2020, 1),
                currency: CurrencyFacet::Usd,
            },
            EventId::new(),
            Timestamp::from_date(date(2020, 1)),
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
    }
    let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
    let mut state = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
    if pooled {
        let bindings: Vec<_> = holdings
            .per_account
            .iter()
            .flat_map(|(account, held)| {
                held.lots
                    .iter()
                    .map(|lot| tax::ca::acb_book::PropertyBinding {
                        account: *account,
                        lot: lot.id,
                        property: format!("declared-fixture-{}", lot.symbol.as_str()),
                        shares_per_native_unit: Decimal::ONE,
                    })
            })
            .collect();
        state
            .install_pooled_book(
                tax::ca::acb_book::Book::from_holdings(&accounts, &holdings, &bindings).unwrap(),
            )
            .unwrap();
    }
    (log, state, id)
}

#[test]
fn both_runners_close_every_native_sale_against_its_actual_dated_cost_operation() {
    use sim::portfolio_state::CanadianWindowObservation;
    let (log, state, id) = fixture_accounting(true, None, true);
    let turns: Vec<_> = (1..=4)
        .map(|m| Timestamp::from_date(date(2027, m)))
        .collect();
    let strategy = Spending {
        account: id,
        cash: None,
        steps: vec![
            Step {
                spend: 60.,
                tax: 20.,
                inflation: Some(0.25),
                closing_fx: Some(0.5),
                ..Default::default()
            },
            Step {
                spend: 20.,
                ..Default::default()
            },
            Step::default(),
            Step::default(),
        ],
    };
    let full = MCRunner::with_strategy_and_portfolio(
        MockSampler::new(vec![]),
        strategy.clone(),
        turns.clone(),
        state.clone(),
    )
    .run_path(&log, 42);
    let kernel = KernelRunner::new(strategy, turns.clone(), state)
        .with_forensic_sells()
        .with_overlay_seams()
        .run_path_with_rewriter(
            &log,
            &FrozenDriver {
                seed: 42,
                emissions: vec![vec![]; turns.len()],
                turn_timestamps: turns,
            },
            &mut IdentityRewriter,
        );
    let mut observations = vec![];
    for result in [&full, &kernel] {
        let book = result.portfolio_state.pooled_book().unwrap();
        let closed: Vec<_> = result
            .log
            .iter()
            .filter_map(|e| CanadianWindowObservation::decode(e).ok())
            .collect();
        assert!(!closed.is_empty());
        assert_eq!(closed.len(), sells(&result.log).len());
        let ids: BTreeSet<_> = closed
            .iter()
            .map(|o| o.source_sale.acb_transaction.unwrap())
            .collect();
        assert_eq!(ids.len(), closed.len());
        assert!(closed.iter().any(|o| o.source_sale.tax.ca_gain >= 0.));
        for observation in &closed {
            let accounted = observation.accounted_sale(book).unwrap();
            close(
                accounted.gain.to_f64_lossy(),
                observation.source_sale.tax.ca_gain
                    * observation
                        .source_valuation
                        .usd_price_level()
                        .to_f64()
                        .unwrap(),
            );
        }
        observations.push(closed);
    }
    assert_eq!(observations[0], observations[1]);
    assert_eq!(full.portfolio_state, kernel.portfolio_state);
}

fn run(bonds: bool, cash: Option<f64>, steps: Vec<Step>) -> (sim::runner::PathResult, AccountId) {
    let (mut log, state, id) = fixture(bonds, cash);
    let turns: Vec<_> = (1..=steps.len() as u32)
        .map(|m| Timestamp::from_date(date(2027, m)))
        .collect();
    let mut emissions = vec![vec![]; turns.len()];
    let nominal = steps.iter().any(|s| s.read_nominal_income);
    for (index, step) in steps
        .iter()
        .enumerate()
        .filter(|(_, s)| s.read_nominal_income)
    {
        let t = turns[index];
        log.append(cashflow::codec::encode(
            &CashflowEvent::IncomePlanned {
                id: format!("nominal-{index}").into(),
                category: "income".into(),
                member: MemberId::from_path_local(0, 0),
                amount: Currency::from_f64(100.),
                planned_for: t.date(),
                facets: cashflow::FacetBag {
                    category: cashflow::CategoryFacet::Income,
                    path_dependence: cashflow::PathDependenceFacet::Nominal,
                    tax: TaxFacet::TaxFree,
                    social_insurance: Default::default(),
                    currency: CurrencyFacet::Usd,
                },
            },
            EventId::new(),
            turns[0],
            turns[0],
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
        emissions[index].push(market::codec::encode(
            &market::MarketEvent::ReturnsObserved {
                symbol: Symbol::new("SYNTH_US_CONTRACT_INFLATION"),
                return_: domain::rate::ReturnRate::new(
                    Decimal::from_f64_retain(step.inflation.unwrap()).unwrap(),
                ),
            },
            EventId::new(),
            t,
            t,
            Actor::System(SystemActor::InitialPlanIngest),
        ));
    }
    let strategy = Spending {
        steps,
        account: id,
        cash: state
            .accounts()
            .find_map(|(id, a)| (a.account_type == AccountType::Cash).then_some(*id)),
    };
    let runner = MCRunner::with_strategy_and_portfolio(
        MockSampler::new(emissions.iter().flatten().cloned().collect()),
        strategy.clone(),
        turns.clone(),
        state.clone(),
    );
    let full = runner.run_path(&log, 42);
    if nominal {
        let mut scratch = sim::runner::CompletedPathScratch::default();
        let view = runner.view_for_completed_path(&full, &mut scratch);
        let scored = view
            .cashflow_scored()
            .net_income_at_mfn(cashflow::MfnWindow::from_origin(
                cashflow::YearMonth::from_date(turns[0].date()),
                turns.len(),
            ));
        assert_eq!(scored.len(), 3);
        for (actual, expected) in scored.into_iter().zip([100., 80., 100.]) {
            close(actual, expected);
        }
    }
    let driver = FrozenDriver {
        seed: 42,
        emissions,
        turn_timestamps: turns.clone(),
    };
    let kernel = KernelRunner::new(strategy, turns, state)
        .with_forensic_sells()
        .with_overlay_seams()
        .run_path_with_rewriter(&log, &driver, &mut IdentityRewriter);
    assert_eq!(
        full.portfolio_state.clone_without_lots(),
        kernel.portfolio_state.clone_without_lots(),
        "both backends must preserve the same financial state"
    );
    for (id, account) in full.portfolio_state.accounts() {
        let other = kernel.portfolio_state.account(id).unwrap();
        if account.account_type == AccountType::Cash {
            // Reattached cash has an opaque legacy-generated lot id. Compare
            // its quantities/bases, not that identity; taxable ids stay exact.
            let lots = |a: &sim::portfolio_state::RuntimeAccount| {
                a.lots_iter()
                    .map(|l| (l.quantity, l.basis, l.acquired_at, l.asset_class))
                    .collect::<Vec<_>>()
            };
            assert_eq!(lots(account), lots(other));
        } else {
            assert_eq!(account, other);
        }
    }
    assert_eq!(sells(&full.log), sells(&kernel.log));
    assert_eq!(incomes(&full.log), incomes(&kernel.log));
    let valued = |log: &EventLog| {
        log.iter()
            .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
            .map(|e| cashflow::codec::decode_with_valuation(e).unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(valued(&full.log), valued(&kernel.log));
    (full, id)
}

fn sells(log: &EventLog) -> Vec<TradeEvent> {
    log.iter()
        .filter(|e| e.variant == "TradeEvent::Sell")
        .map(|e| portfolio::codec::trade::decode(e).unwrap())
        .collect()
}
fn incomes(log: &EventLog) -> Vec<CashflowEvent> {
    log.iter()
        .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        .map(|e| cashflow::codec::decode(e).unwrap())
        .collect()
}
fn gain(log: &EventLog, facet: TaxFacet) -> f64 {
    incomes(log)
        .iter()
        .filter_map(|ev| match ev {
            CashflowEvent::IncomeObserved { amount, facets, .. } if facets.tax == facet => {
                Some(amount.to_f64_lossy())
            }
            _ => None,
        })
        .sum()
}
fn close(actual: f64, expected: f64) {
    assert!((actual - expected).abs() < 1e-8, "{actual} != {expected}");
}
fn assert_sale(ev: &TradeEvent, qty: f64, price: f64) {
    let TradeEvent::Sell {
        quantity,
        unit_proceeds,
        ..
    } = ev
    else {
        panic!("not a sale")
    };
    close(quantity.amount().to_f64().unwrap(), qty);
    close(unit_proceeds.to_f64_lossy(), price);
}

#[test]
fn consumption_and_tax_liquidation_keep_distinct_same_month_valuations() {
    let (result, _) = run(
        false,
        None,
        vec![Step {
            spend: 100.,
            tax: 20.,
            inflation: Some(0.25),
            closing_fx: Some(0.5),
            ..Step::default()
        }],
    );
    let receipts: Vec<_> = result
        .log
        .iter()
        .filter_map(|e| cashflow::codec::decode_with_valuation(e).ok())
        .filter_map(|(event, valuation)| match event {
            CashflowEvent::IncomeObserved { amount, facets, .. }
                if facets.tax == TaxFacet::RealizedLTCGUS =>
            {
                Some((amount.to_f64_lossy(), valuation.unwrap()))
            }
            _ => None,
        })
        .collect();
    assert_eq!(receipts.len(), 2);
    close(receipts[0].0, 50.);
    close(receipts[0].1.usd_price_level().to_f64().unwrap(), 1.);
    close(receipts[0].1.cad_to_usd().to_f64().unwrap(), 0.8);
    close(receipts[1].0, 12.);
    close(receipts[1].1.usd_price_level().to_f64().unwrap(), 1.25);
    close(receipts[1].1.cad_to_usd().to_f64().unwrap(), 0.5);
    let nominal: f64 = receipts
        .iter()
        .map(|(gain, valuation)| gain * valuation.usd_price_level().to_f64().unwrap())
        .sum();
    close(nominal, 65.);
    close(result.portfolio_state.total_balance(), 80.);
}

#[test]
fn partial_consumption_preserves_price_and_both_native_bases() {
    for attributed in [false, true] {
        for cash in [None, Some(0.0)] {
            let (result, id) = run(
                false,
                cash,
                vec![Step {
                    spend: 100.0,
                    attributed,
                    ..Step::default()
                }],
            );
            close(result.portfolio_state.total_balance(), 100.0);
            let a = result.portfolio_state.account(&id).unwrap();
            close(a.equity.lots[0].quantity, 50.0);
            close(a.equity.lots[0].basis.us_per_unit, 1.0);
            close(a.equity.lots[0].basis.ca_per_unit, 1.5);
            assert_sale(&sells(&result.log)[0], 50.0, 2.0);
            close(gain(&result.log, TaxFacet::RealizedLTCGUS), 50.0);
            close(gain(&result.log, TaxFacet::RealizedGainCA), 50.0);
        }
    }
}

#[test]
fn full_and_overdrawn_accounts_emit_sale_even_when_ending_value_is_zero() {
    for spend in [200.0, 250.0] {
        for cash in [None, Some(0.0)] {
            let (result, id) = run(
                false,
                cash,
                vec![Step {
                    spend,
                    ..Step::default()
                }],
            );
            close(result.portfolio_state.total_balance(), 0.0);
            assert!(
                result
                    .portfolio_state
                    .account(&id)
                    .unwrap()
                    .equity
                    .lots
                    .is_empty()
            );
            assert_sale(&sells(&result.log)[0], 100.0, 2.0);
            close(gain(&result.log, TaxFacet::RealizedLTCGUS), 100.0);
            close(gain(&result.log, TaxFacet::RealizedGainCA), 100.0);
        }
    }
}

#[test]
fn sale_then_growth_does_not_reprice_the_sale() {
    let (result, id) = run(
        false,
        None,
        vec![Step {
            spend: 100.0,
            growth: 0.1,
            ..Step::default()
        }],
    );
    close(result.portfolio_state.total_balance(), 110.0);
    close(
        result.portfolio_state.account(&id).unwrap().equity.lots[0].quantity,
        50.0,
    );
    assert_sale(&sells(&result.log)[0], 50.0, 2.0);
}

#[test]
fn reinvestment_after_full_liquidation_has_fresh_basis_and_later_gain() {
    let (result, _) = run(
        false,
        None,
        vec![
            Step {
                spend: 200.0,
                ..Step::default()
            },
            Step {
                income: 100.0,
                growth: 0.2,
                ..Step::default()
            },
            Step {
                spend: 60.0,
                ..Step::default()
            },
        ],
    );
    close(result.portfolio_state.total_balance(), 60.0);
    let sales = sells(&result.log);
    assert_eq!(sales.len(), 2);
    assert_sale(&sales[0], 100.0, 2.0);
    assert_sale(&sales[1], 50.0, 1.2);
    close(gain(&result.log, TaxFacet::RealizedLTCGUS), 100.0);
    close(gain(&result.log, TaxFacet::RealizedSTCGUS), 10.0);
    close(gain(&result.log, TaxFacet::RealizedGainCA), 112.5);
}

#[test]
fn only_the_income_shortfall_sells_assets() {
    for cash in [None, Some(0.0)] {
        let (result, id) = run(
            false,
            cash,
            vec![Step {
                spend: 150.0,
                income: 50.0,
                ..Step::default()
            }],
        );
        close(result.portfolio_state.total_balance(), 100.0);
        close(
            result.portfolio_state.account(&id).unwrap().equity.lots[0].quantity,
            50.0,
        );
        assert_sale(&sells(&result.log)[0], 50.0, 2.0);
        let (result, _) = run(
            false,
            cash,
            vec![Step {
                spend: 100.0,
                income: 150.0,
                ..Step::default()
            }],
        );
        close(result.portfolio_state.total_balance(), 250.0);
        assert!(sells(&result.log).is_empty());
    }
}

#[test]
fn sleeve_priority_drains_the_sleeve_that_actually_funded_consumption() {
    for cash in [None, Some(0.0)] {
        for attributed in [false, true] {
            for (priority, eq_qty, bd_qty) in [
                (SleevePriority::ProRata, 50.0, 50.0),
                (SleevePriority::BondFirst, 75.0, 0.0),
                (SleevePriority::EquityFirst, 25.0, 100.0),
            ] {
                let (result, id) = run(
                    true,
                    cash,
                    vec![Step {
                        spend: 150.0,
                        priority,
                        attributed,
                        ..Step::default()
                    }],
                );
                let a = result.portfolio_state.account(&id).unwrap();
                close(a.equity.lots.iter().map(|l| l.quantity).sum(), eq_qty);
                close(a.bond.lots.iter().map(|l| l.quantity).sum(), bd_qty);
                close(a.equity.value(), eq_qty * 2.0);
                close(a.bond.value(), bd_qty);
                close(gain(&result.log, TaxFacet::RealizedLTCGUS), 75.0);
            }
        }
    }
}

#[test]
fn cash_share_of_default_routing_is_not_a_taxable_sale() {
    let (result, id) = run(
        false,
        Some(200.0),
        vec![Step {
            spend: 200.0,
            ..Step::default()
        }],
    );
    close(result.portfolio_state.total_balance(), 200.0);
    close(
        result.portfolio_state.account(&id).unwrap().balance(),
        100.0,
    );
    assert_eq!(sells(&result.log).len(), 1);
    assert_sale(&sells(&result.log)[0], 50.0, 2.0);
    close(gain(&result.log, TaxFacet::RealizedLTCGUS), 50.0);
}

#[test]
fn in_kind_gift_and_cash_sale_debit_exactly_the_transferred_sleeves() {
    let (result, id) = run(
        true,
        None,
        vec![Step {
            spend: 180.0,
            gift: 120.0,
            ..Step::default()
        }],
    );
    let a = result.portfolio_state.account(&id).unwrap();
    close(a.balance(), 120.0);
    close(a.equity.value(), 160.0 / 3.0);
    close(a.bond.value(), 200.0 / 3.0);
    close(a.equity.lots[0].quantity, 80.0 / 3.0);
    close(a.bond.lots[0].quantity, 200.0 / 3.0);
    close(gain(&result.log, TaxFacet::CharitableContribution), 120.0);
    close(gain(&result.log, TaxFacet::RealizedLTCGUS), 30.0);
    close(gain(&result.log, TaxFacet::RealizedGainCA), 30.0);
}

#[test]
fn later_tax_payment_uses_remaining_shares_at_the_same_price() {
    let (result, id) = run(
        false,
        None,
        vec![Step {
            spend: 100.0,
            tax: 20.0,
            ..Step::default()
        }],
    );
    close(result.portfolio_state.total_balance(), 80.0);
    close(
        result.portfolio_state.account(&id).unwrap().equity.lots[0].quantity,
        40.0,
    );
    let sales = sells(&result.log);
    assert_eq!(sales.len(), 2);
    assert_sale(&sales[0], 50.0, 2.0);
    assert_sale(&sales[1], 10.0, 2.0);
    close(gain(&result.log, TaxFacet::RealizedLTCGUS), 60.0);
    close(gain(&result.log, TaxFacet::RealizedGainCA), 60.0);
}

#[test]
fn detached_cash_sleeve_refund_is_neither_a_sale_nor_new_basis() {
    let (result, id) = run(
        false,
        Some(200.0),
        vec![Step {
            spend: 150.0,
            cover: 100.0,
            ..Step::default()
        }],
    );
    close(result.portfolio_state.total_balance(), 250.0);
    let a = result.portfolio_state.account(&id).unwrap();
    close(a.balance(), 150.0);
    assert_eq!(a.equity.lots.len(), 1);
    close(a.equity.lots[0].quantity, 75.0);
    close(a.equity.lots[0].basis.us_per_unit, 1.0);
    close(a.equity.lots[0].basis.ca_per_unit, 1.5);
    assert_sale(&sells(&result.log)[0], 25.0, 2.0);
    close(gain(&result.log, TaxFacet::RealizedLTCGUS), 25.0);
    close(gain(&result.log, TaxFacet::RealizedGainCA), 25.0);
}

#[test]
fn nominal_income_uses_pre_growth_prices_in_full_kernel_and_scoring() {
    let (result, _) = run(
        false,
        None,
        [0.25, -0.2, 0.10]
            .into_iter()
            .map(|inflation| Step {
                read_nominal_income: true,
                inflation: Some(inflation),
                ..Step::default()
            })
            .collect(),
    );
    // Opening prices are1,1.25,1; real income100+80+100. The final
    // closing price1.1 is for remaining assets, not the third receipt.
    close(result.portfolio_state.total_balance(), 480.);
    close(result.portfolio_state.basis_price_level(), 1.1);
}

fn currency_cash_fixture() -> (EventLog, PortfolioState, AccountId, MemberId) {
    native_currency_cash_fixture(CurrencyFacet::Usd)
}

fn native_currency_cash_fixture(
    currency: CurrencyFacet,
) -> (EventLog, PortfolioState, AccountId, MemberId) {
    use tax::ca::currency::usd_cash::{Book, Custody};
    let id = AccountId::new();
    let owner = MemberId::new();
    let mut log = EventLog::in_memory();
    let at = Timestamp::from_date(date(2027, 1));
    for event in [
        AccountEvent::Opened {
            id,
            legal_owners: BTreeSet::from([owner]),
            tax_attribution: TaxAttribution::SoleOwner(owner),
            account_type: AccountType::Cash,
            brokerage: None,
            opened_at: at.date(),
            currency,
        },
        AccountEvent::Contributed {
            id,
            amount: Currency::from_f64(1000.),
            source: None,
        },
    ] {
        log.append(portfolio::build_account_event(
            &event,
            EventId::new(),
            at,
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
    }
    let holdings = events::project(&log, &portfolio::HoldingsProjection, None).unwrap();
    let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
    let input = sim::opening_sales::PooledOpening {
        fund_history: Default::default(),
        canadian_loss_policy: None,
        acquisition_history: Default::default(),
        cash_reserve: None,
        book: tax::ca::acb_book::Book::from_holdings(&accounts, &holdings, &[]).unwrap(),
        valuation: cashflow::accounting::AccountingValuation::new(Decimal::ONE, Decimal::new(8, 1))
            .unwrap(),
        purchase_policies: BTreeMap::new(),
        purchase_properties: BTreeMap::new(),
        cash_growth: BTreeMap::from([(
            id,
            sim::portfolio_state::cash::CashGrowth::ConstantNominal,
        )]),
        cad_cash: if currency == CurrencyFacet::Cad {
            Some(
                sim::portfolio_state::cad_cash::InvestmentCash::section988_investment(
                    tax::us::currency::Book::from_opening(
                        tax::us::currency::BasisMethod::ConsistentProRataBankAccounts,
                        [(
                            id,
                            tax::us::currency::Custody {
                                owner,
                                units: Currency::from_f64(1000.),
                                cost: Currency::from_f64(600.),
                            },
                        )]
                        .into(),
                    )
                    .unwrap(),
                ),
            )
        } else {
            None
        },
        usd_cash: if currency == CurrencyFacet::Usd {
            Some(
                Book::from_opening(
                    BTreeMap::from([(
                        id,
                        Custody {
                            owner,
                            units: Currency::from_f64(1000.),
                        },
                    )]),
                    &BTreeMap::from([(owner, Currency::from_f64(1000.))]),
                )
                .unwrap(),
            )
        } else {
            None
        },
    };
    let state = sim::opening_sales::initial_state(&log, Some(at.date()), Some(input)).unwrap();
    (log, state, id, owner)
}

#[test]
fn currency_cash_is_carried_through_both_runners_and_emits_source_priced_gains_once() {
    run_currency_cash_with_reserve(false);
}

#[test]
fn cad_investment_cash_full_and_kernel_emit_nominal_us_gain_once_without_spendable_income() {
    use tax::numeraire::NominalReturnProjection;
    let (log, initial, id, owner) = native_currency_cash_fixture(CurrencyFacet::Cad);
    let turns = vec![
        Timestamp::from_date(date(2027, 1)),
        Timestamp::from_date(date(2027, 2)),
    ];
    let strategy = Spending {
        account: id,
        cash: None,
        steps: vec![
            Step {
                spend: 400.,
                inflation: Some(1.),
                closing_fx: Some(0.5),
                tax: 100.,
                growth: 0.7,
                ..Default::default()
            },
            Step {
                income: 80.,
                inflation: Some(0.),
                growth: -0.8,
                ..Default::default()
            },
        ],
    };
    let full = MCRunner::with_strategy_and_portfolio(
        MockSampler::new(vec![]),
        strategy.clone(),
        turns.clone(),
        initial.clone(),
    )
    .run_path(&log, 42);
    let kernel = KernelRunner::new(strategy, turns.clone(), initial.clone())
        .with_forensic_sells()
        .with_overlay_seams()
        .run_path_with_rewriter(
            &log,
            &FrozenDriver {
                seed: 42,
                emissions: vec![vec![], vec![]],
                turn_timestamps: turns,
            },
            &mut IdentityRewriter,
        );
    assert_eq!(full.portfolio_state, kernel.portfolio_state);
    let held = full
        .portfolio_state
        .cad_cash_book()
        .unwrap()
        .book()
        .custody(id)
        .unwrap();
    close(held.units.to_f64_lossy(), 500.);
    close(held.cost.to_f64_lossy(), 340.);
    close(full.portfolio_state.total_balance(), 200.);
    close(
        initial
            .cad_cash_book()
            .unwrap()
            .book()
            .custody(id)
            .unwrap()
            .units
            .to_f64_lossy(),
        1000.,
    );
    let read = |log: &EventLog| {
        let mut us = NominalReturnProjection::<domain::currency::USD>::new(
            tax::TaxReturnProjection::new_for_member(tax::Jurisdiction::Us, owner),
        );
        let mut ca = NominalReturnProjection::<domain::currency::CAD>::new(
            tax::TaxReturnProjection::new_for_member(tax::Jurisdiction::Ca, owner),
        );
        let mut observations = vec![];
        for env in log.iter() {
            if let Ok((event, valuation)) = cashflow::codec::decode_with_valuation(env)
                && matches!(&event, CashflowEvent::IncomeObserved { facets, .. } if facets.tax == TaxFacet::CurrencyInvestmentGainUS)
            {
                if let CashflowEvent::IncomeObserved { facets, .. } = &event {
                    assert_eq!(facets.category, cashflow::CategoryFacet::TaxObservation);
                    assert_eq!(
                        facets.path_dependence,
                        cashflow::PathDependenceFacet::Independent
                    );
                    assert_eq!(facets.currency, CurrencyFacet::Usd);
                }
                let valuation = valuation.unwrap();
                us.observe_accounted(&event, valuation);
                ca.observe_accounted(&event, valuation);
                observations.push((event, valuation));
            }
        }
        assert_eq!(observations.len(), 2);
        for ((event, valuation), (gain, price)) in observations.iter().zip([(100., 1.), (-10., 2.)])
        {
            let CashflowEvent::IncomeObserved { amount, .. } = event else {
                unreachable!()
            };
            close(amount.to_f64_lossy(), gain);
            close(valuation.usd_price_level().to_f64().unwrap(), price);
        }
        close(
            us.return_for_year(tax::TaxYear(2027))
                .as_nominal()
                .line(tax::lines::US_1040_LINE_8Z_CURRENCY)
                .to_f64_lossy(),
            80.,
        );
        assert!(
            ca.return_for_year(tax::TaxYear(2027))
                .as_nominal()
                .line_items
                .is_empty()
        );
        observations
    };
    assert_eq!(read(&full.log), read(&kernel.log));
}

#[test]
fn bound_cash_reserve_preserves_full_kernel_cashflow_and_tax_parity() {
    run_currency_cash_with_reserve(true);
}

fn run_currency_cash_with_reserve(reserve: bool) {
    use tax::numeraire::NominalReturnProjection;
    let (log, mut initial, id, owner) = currency_cash_fixture();
    if reserve {
        initial.install_bound_cash_buffer(id, 500.).unwrap();
    }
    let turns = vec![
        Timestamp::from_date(date(2027, 1)),
        Timestamp::from_date(date(2027, 2)),
    ];
    let strategy = Spending {
        account: id,
        cash: None,
        steps: vec![
            Step {
                spend: 400.,
                inflation: Some(1.),
                closing_fx: Some(0.5),
                tax: 100.,
                growth: 0.7,
                ..Default::default()
            },
            Step {
                income: 100.,
                inflation: Some(0.),
                growth: -0.8,
                ..Default::default()
            },
        ],
    };
    let full = MCRunner::with_strategy_and_portfolio(
        MockSampler::new(vec![]),
        strategy.clone(),
        turns.clone(),
        initial.clone(),
    )
    .run_path(&log, 42);
    let kernel = KernelRunner::new(strategy, turns.clone(), initial.clone())
        .with_forensic_sells()
        .with_overlay_seams()
        .run_path_with_rewriter(
            &log,
            &FrozenDriver {
                seed: 42,
                emissions: vec![vec![], vec![]],
                turn_timestamps: turns,
            },
            &mut IdentityRewriter,
        );
    assert_eq!(full.portfolio_state, kernel.portfolio_state);
    let book = full.portfolio_state.usd_cash_book().unwrap();
    close(
        book.custody(id).unwrap().units.amount().to_f64().unwrap(),
        600.,
    );
    close(book.owner_cost(owner).unwrap().to_f64_lossy(), 650.);
    close(full.portfolio_state.total_balance(), 300.);
    assert!(
        full.portfolio_state
            .account(&id)
            .unwrap()
            .lots_iter()
            .next()
            .is_none()
    );
    close(
        initial
            .usd_cash_book()
            .unwrap()
            .custody(id)
            .unwrap()
            .units
            .amount()
            .to_f64()
            .unwrap(),
        1000.,
    );
    let read = |log: &EventLog| {
        let mut ca = NominalReturnProjection::<domain::currency::CAD>::new(
            tax::TaxReturnProjection::new_for_member(tax::Jurisdiction::Ca, owner),
        );
        let mut us = NominalReturnProjection::<domain::currency::USD>::new(
            tax::TaxReturnProjection::new(tax::Jurisdiction::Us),
        );
        let mut observations = vec![];
        for env in log.iter() {
            if let Ok((event, valuation)) = cashflow::codec::decode_with_valuation(env) {
                if matches!(&event, CashflowEvent::IncomeObserved { facets, .. } if facets.tax == TaxFacet::CurrencyCapitalGainCA)
                {
                    let valuation =
                        valuation.expect("cash withdrawal retains its transaction price");
                    ca.observe_accounted(&event, valuation);
                    us.observe_accounted(&event, valuation);
                    observations.push((event, valuation));
                }
            }
        }
        assert_eq!(observations.len(), 2);
        close(
            ca.return_for_year(tax::TaxYear(2027))
                .as_nominal()
                .line(tax::lines::CA_T1_LINE_12700)
                .to_f64_lossy(),
            100.,
        );
        assert!(
            us.return_for_year(tax::TaxYear(2027))
                .as_nominal()
                .line_items
                .is_empty()
        );
        observations
    };
    assert_eq!(read(&full.log), read(&kernel.log));
}

#[test]
fn bound_cash_only_reserve_keeps_income_above_target_and_acquires_cost() {
    for target in [1100., 2000.] {
        let (_, mut state, id, owner) = currency_cash_fixture();
        state.install_bound_cash_buffer(id, target).unwrap();
        state.fold_accounts(AccountFold {
            at: date(2027, 1),
            aggregate_ending_balance: 1500.,
            stock_fraction: 0.,
            per_account_stock_fraction: &BTreeMap::new(),
            returns_a: 0.,
            returns_b: 0.,
            withdrawal_total: 0.,
            attribution: &BTreeMap::new(),
            income: 500.,
        });
        close(state.total_balance(), 1500.);
        let book = state.usd_cash_book().unwrap();
        close(
            book.custody(id).unwrap().units.amount().to_f64().unwrap(),
            1500.,
        );
        close(book.owner_cost(owner).unwrap().to_f64_lossy(), 1625.);
        assert!(state.account(&id).unwrap().lots_iter().next().is_none());
    }
}

#[test]
fn currency_cash_deposits_and_failed_operations_preserve_exact_custody() {
    let (_, mut state, id, owner) = currency_cash_fixture();
    let reference = state.clone();
    state
        .try_apply_bound_exogenous_credit(
            &BTreeMap::from([(id, Currency::from_f64(200.))]),
            date(2027, 1),
        )
        .unwrap();
    close(
        state
            .usd_cash_book()
            .unwrap()
            .custody(id)
            .unwrap()
            .units
            .amount()
            .to_f64()
            .unwrap(),
        1200.,
    );
    close(
        state
            .usd_cash_book()
            .unwrap()
            .owner_cost(owner)
            .unwrap()
            .to_f64_lossy(),
        1250.,
    );
    close(state.total_balance(), 1200.);
    assert!(state.account(&id).unwrap().lots_iter().next().is_none());
    assert_eq!(
        reference
            .usd_cash_book()
            .unwrap()
            .custody(id)
            .unwrap()
            .units
            .amount()
            .to_f64()
            .unwrap(),
        1000.
    );
    let before = state.clone();
    assert!(
        state
            .install_cash_growth(&BTreeMap::from([(
                id,
                sim::portfolio_state::cash::CashGrowth::ConstantReal
            )]))
            .is_err()
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(
            || state.apply_exogenous_debit(&BTreeMap::from([(id, Currency::from_f64(1.))]), false)
        ))
        .is_err()
    );
    assert_eq!(state, before);
}

#[test]
fn currency_cash_stays_reconciled_after_repeated_inflated_cashflows() {
    let (_, mut state, id, owner) = currency_cash_fixture();
    for turn in 0..24 {
        let price = state.basis_price_level();
        state
            .try_apply_bound_exogenous_credit(
                &BTreeMap::from([(id, Currency::from_f64(100. / price))]),
                date(2027 + turn / 12, (turn % 12 + 1) as u32),
            )
            .unwrap();
        let receipt = state.withdraw_tax_attribution(
            &BTreeMap::from([(id, Currency::from_f64(75. / price))]),
            date(2027 + turn / 12, (turn % 12 + 1) as u32),
        );
        assert_eq!(receipt.len(), 1);
        state.grow_with_nominal_contracts(0.1, -0.1, 0.003, &BTreeMap::new());
        let cash = state.usd_cash_book().unwrap();
        close(
            cash.custody(id).unwrap().units.amount().to_f64().unwrap(),
            1000. + 25. * (turn + 1) as f64,
        );
        close(
            state.total_balance() * state.basis_price_level(),
            cash.custody(id).unwrap().units.amount().to_f64().unwrap(),
        );
        assert!(cash.owner_cost(owner).unwrap().amount() > Decimal::ZERO);
    }
}

#[test]
fn currency_cash_keeps_a_positive_decimal_remainder_on_an_almost_full_tax_payment() {
    let (_, mut state, id, _) = currency_cash_fixture();
    state.grow_with_nominal_contracts(0., 0., 1., &BTreeMap::new());
    let remainder = Decimal::new(1, 20);
    let payment = Currency::new(Decimal::from(500) - remainder);
    state.withdraw_tax_attribution(&BTreeMap::from([(id, payment)]), date(2027, 1));
    assert_eq!(
        state
            .usd_cash_book()
            .unwrap()
            .custody(id)
            .unwrap()
            .units
            .amount(),
        remainder * Decimal::from(2)
    );
    assert!(state.total_balance() > 0.);
    let rest = Currency::from_f64_retain(state.total_balance());
    state.withdraw_tax_attribution(&BTreeMap::from([(id, rest)]), date(2027, 2));
    assert_eq!(
        state
            .usd_cash_book()
            .unwrap()
            .custody(id)
            .unwrap()
            .units
            .amount(),
        Decimal::ZERO
    );
    assert_eq!(state.total_balance(), 0.);
}

#[test]
fn currency_cash_startup_requires_cost_and_matching_source_owner() {
    let (log, state, id, _) = currency_cash_fixture();
    let mut input = sim::opening_sales::PooledOpening {
        fund_history: Default::default(),
        canadian_loss_policy: None,
        acquisition_history: Default::default(),
        cash_reserve: None,
        book: state.pooled_book().unwrap().clone(),
        valuation: state.accounting_valuation(),
        purchase_policies: BTreeMap::new(),
        purchase_properties: BTreeMap::new(),
        cash_growth: BTreeMap::from([(
            id,
            sim::portfolio_state::cash::CashGrowth::ConstantNominal,
        )]),
        cad_cash: None,
        usd_cash: None,
    };
    assert!(
        sim::opening_sales::initial_state(&log, Some(date(2027, 1)), Some(input.clone()))
            .unwrap_err()
            .to_string()
            .contains("currency cost book")
    );
    let other = MemberId::new();
    input.usd_cash = Some(
        tax::ca::currency::usd_cash::Book::from_opening(
            BTreeMap::from([(
                id,
                tax::ca::currency::usd_cash::Custody {
                    owner: other,
                    units: Currency::from_f64(1000.),
                },
            )]),
            &BTreeMap::from([(other, Currency::from_f64(1000.))]),
        )
        .unwrap(),
    );
    assert!(
        sim::opening_sales::initial_state(&log, Some(date(2027, 1)), Some(input))
            .unwrap_err()
            .to_string()
            .contains("owner")
    );
}
