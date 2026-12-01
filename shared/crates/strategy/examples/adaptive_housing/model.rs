//! Native execution adapter for the synthetic experiment. No custom wealth
//! evolution: MCRunner, housing Book, consumption fold and account growth own it.
use super::opportunities::Offer;
use super::policy::{Choice, Decision, Mode, decide};
use domain::{currency::Currency, id::EventId, rate::ReturnRate, symbol::Symbol, time::Timestamp};
use events::{Actor, EventEnvelope, EventLog, SamplerId, StrategyId, SystemActor};
use scoring::goal_utility::{Profile, Scorer, funding, housing};
use serde::Serialize;
use serde_json::json;
use sim::{
    MCRunner, PortfolioState, Sampler, StrategyView,
    action::{Action, ActionKind, AllocationDecision, WithdrawalDecision},
    action_rewriter::IdentityRewriter,
    housing_accounting::{Book, HomeChoice, HousingObservation, Month, Occupancy, World},
    mortgage::{Mortgage, RateConvention},
    strategy::Strategy,
    view::SimView,
};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
};
use strategy::conditional_plan::{Assumptions, Forecast, ForecastPolicy};

pub const MONTHS: usize = 24;
pub const DECISION: usize = 6;
pub const TRAVEL: f64 = 2000.;
const WEALTH: f64 = 120_000.;
const INCOME: f64 = 1000.;
const ESSENTIAL: f64 = 1000.;
const RENT: f64 = 1000.;

fn at(month: usize) -> Timestamp {
    test_support::ts(2026 + (month / 12) as i32, (month % 12 + 1) as u32)
}

pub struct Model {
    anchor: ForecastPolicy,
    scorer: Scorer,
    housing: Vec<housing::Phase>,
    offers: Vec<Offer>,
    choices: Vec<Choice>,
}

struct Selection {
    owned: bool,
    rung: u8,
    bedrooms: u32,
    niceness: u32,
    rent: f64,
    purchase: Option<HomeChoice>,
}

fn selection(choice: Choice, offers: &[Offer]) -> Selection {
    match choice {
        Choice::Stay => Selection {
            owned: true,
            rung: 1,
            bedrooms: 4,
            niceness: 80,
            rent: 0.,
            purchase: Some(home()),
        },
        Choice::Sell => Selection {
            owned: false,
            rung: 0,
            bedrooms: 3,
            niceness: 80,
            rent: RENT,
            purchase: None,
        },
        Choice::Priced(id) => {
            let offer = offers
                .iter()
                .find(|o| o.choice == choice)
                .expect("unknown offer identity");
            let price = offer.cost_mid_cad;
            let rung = id.checked_add(2).unwrap();
            Selection {
                owned: offer.owned,
                rung,
                bedrooms: offer.bedrooms,
                niceness: offer.niceness,
                rent: if offer.owned { 0. } else { price },
                purchase: offer.owned.then(|| HomeChoice {
                    key: format!("family:r{rung}"),
                    price_cad: price,
                    // Explicit synthetic financing, not inferred from prices:
                    // 20% down, 2% closing, 2% annual carrying, 5% sale cost,
                    // 240-month zero-rate loan, FX one (same toy rate regime).
                    carrying_cad: price * 0.02 / 12.,
                    closing_cad: price * 0.02,
                    selling_fraction: 0.05,
                    service_cad: offer.service_cad,
                    rate_spread: 0.,
                    mortgage: Mortgage::new(
                        Currency::from_f64(price * 0.8),
                        240,
                        240,
                        RateConvention::Monthly,
                        at(DECISION).date(),
                    ),
                }),
            }
        }
    }
}

fn home() -> HomeChoice {
    HomeChoice {
        key: "family:r1".into(),
        price_cad: 100_000.,
        carrying_cad: 2000.,
        closing_cad: 2000.,
        selling_fraction: 0.05,
        service_cad: 2000.,
        rate_spread: 0.,
        mortgage: Mortgage::new(
            Currency::from_f64(80_000.),
            240,
            240,
            RateConvention::Monthly,
            at(0).date(),
        ),
    }
}

fn project(book: &Book, month: usize, choice: Choice, offers: &[Offer]) -> (Forecast, Month) {
    let selected = selection(choice, offers);
    let mut forecast = Forecast {
        income: vec![INCOME; MONTHS],
        essential: vec![ESSENTIAL; MONTHS],
        flexible: vec![TRAVEL; MONTHS],
    };
    let mut book = book.clone();
    let mut current = None;
    for m in month..MONTHS {
        let owned = selected.owned;
        let quote = book.prepare(
            m,
            World {
                cad_to_usd: 1.,
                house_return: 0.,
                government_annual_rate: 0.,
            },
            selected.purchase.clone(),
        );
        let due = quote.cash_due_usd();
        forecast.essential[m] += due + selected.rent;
        forecast.income[m] += quote.sale_proceeds_usd();
        let quote = quote.with_observation(HousingObservation {
            essential_demand_usd: forecast.essential[m],
            flexible_demand_usd: Some(TRAVEL),
            occupancy: Some(Occupancy {
                phase: "family".into(),
                rung: selected.rung,
                owned,
            }),
        });
        if m == month {
            current = Some(quote.clone());
        }
        // A declared full-payment forecast is not actual funded accounting.
        book = quote.settle(due).0;
    }
    (forecast, current.unwrap())
}

impl Model {
    pub fn new() -> Self {
        let housing = vec![housing::Phase {
            phase: "family".into(),
            goal: "family_housing_quality".into(),
            start_month: 0,
            end_month: MONTHS as u32,
            target: housing::Home {
                bedrooms: 4,
                niceness_percentile: 80,
            },
            replaces: vec!["family_grade_r1".into()],
        }];
        let profile: Profile = serde_json::from_value(json!({
            "schema_version": 3, "kind": scoring::goal_utility::FRAMEWORK,
            "id": "synthetic-housing-over-tpaw", "respondent": "synthetic-not-household",
            "review_status": "draft", "review_source": "", "rra": 0.79,
            "rra_source": "working RRA; not a source for goal weights",
            "bindings": {"household": "0".repeat(64), "scoring": "1".repeat(64), "accounting": "2".repeat(64)},
            "essentials": {"mapping": scoring::goal_utility::ESSENTIAL_MAPPING,
                "interpretation": "any positive monthly shortfall, separate eligibility", "weight": null},
            "admissibility": {"event": "any_lived_month_positive_shortfall_v1",
                "max_failure_probability": 0.00001, "sampling_alpha": 0.05,
                "source": "proposed tolerance; exact toy population, sampling alpha unused"},
            "housing": housing, "spending": ["travel"],
            "goals": [
                {"id": "family_housing_quality", "priority": 1,
                 "score_definition": housing::MAPPING, "interpretation": "toy fixed aspiration", "weight": 1.},
                {"id": "travel", "priority": 2, "score_definition": funding::MAPPING,
                 "interpretation": "toy delivered funding", "weight": 0.5}
            ]
        })).unwrap();
        Self {
            anchor: ForecastPolicy::new(
                project(&Book::default(), 0, Choice::Stay, &[]).0,
                WEALTH,
                Assumptions {
                    gamma: 0.79,
                    stock_monthly: 0.,
                    bond_monthly: 0.,
                    stock_annual_log_variance: 0.03,
                },
            )
            .unwrap(),
            scorer: profile.compile().unwrap(),
            housing,
            offers: vec![],
            choices: vec![Choice::Stay, Choice::Sell],
        }
    }

    pub fn with_offers(mut self, offers: Vec<Offer>, retain_synthetic_fallback: bool) -> Self {
        let ids: BTreeSet<_> = offers.iter().map(|o| o.choice).collect();
        assert_eq!(ids.len(), offers.len(), "duplicate option identity");
        assert!(offers.iter().all(|o| matches!(o.choice, Choice::Priced(_))));
        self.choices = vec![Choice::Stay];
        if retain_synthetic_fallback {
            self.choices.push(Choice::Sell);
        }
        self.choices.extend(offers.iter().map(|o| o.choice));
        self.offers = offers;
        self
    }

    pub fn choices(&self) -> &[Choice] {
        &self.choices
    }

    /// Prefix replay supplies the native funded book, without any outer suffix.
    /// In production this would be the observed-state continuation interface.
    pub fn observed_book(&self, prefix: &[f64]) -> PortfolioState {
        assert_eq!(prefix.len(), DECISION);
        MCRunner::with_strategy_and_portfolio(
            Tape(prefix),
            Policy {
                model: self,
                mode: Mode::Fixed(Choice::Stay),
            },
            (0..DECISION).map(at).collect(),
            PortfolioState::new(WEALTH, 0.5),
        )
        .run_path(&EventLog::in_memory(), 777)
        .portfolio_state
    }

    pub fn can_enter(&self, opening: &PortfolioState, choice: Choice) -> bool {
        let book = opening.housing_book().cloned().unwrap_or_default();
        let (forecast, quote) = project(&book, DECISION, choice, &self.offers);
        let policy = self.anchor.revised(forecast).unwrap();
        let w = policy
            .step(DECISION, opening.spendable_balance(), 0., 0., true)
            .month_result;
        let funded = quote.cash_due_usd()
            * (w.withdrawals_essential / quote.essential_demand_usd().unwrap()).clamp(0., 1.);
        // This is the existing Book::settle purchase-funding check, NOT the
        // lifetime essential event's magnitude or probability tolerance.
        funded + 0.01 >= quote.upfront_usd()
    }

    pub fn world(&self, prefix: f64, future: f64) -> Vec<f64> {
        let mut returns = vec![0.; MONTHS];
        returns[DECISION - 1] = prefix;
        returns[DECISION] = future;
        returns
    }

    fn finish(&self, state: PathState, portfolio: &PortfolioState) -> Outcome {
        assert_eq!(state.months.len(), MONTHS);
        let periods: Vec<_> = state
            .months
            .iter()
            .map(|r| housing::Period {
                month: r.month as u32,
                phase: Some("family".into()),
                home: Some(housing::Home {
                    bedrooms: r.bedrooms,
                    niceness_percentile: r.niceness,
                }),
                funded: r.essential_paid + 0.01 >= r.essential_need * 0.99,
            })
            .collect();
        let measured = housing::measure(&self.housing, Some(&periods), MONTHS as u32)
            .unwrap()
            .unwrap();
        let housing_attainment = measured["family_housing_quality"].attainment;
        let series = vec![funding::Series {
            goal: "travel".into(),
            unit: funding::Unit::RealUsd,
            overlapping_credit: false,
            years: (0..2)
                .map(|year| funding::Year {
                    year: 2026 + year as i32,
                    funded: state.months[12 * year..12 * (year + 1)]
                        .iter()
                        .map(|m| m.travel_funded)
                        .sum(),
                    planned: 12. * TRAVEL,
                })
                .collect(),
        }];
        let funded = funding::measure(
            Some(&series),
            &["travel".into()],
            &BTreeSet::new(),
            &BTreeSet::from(["travel".into()]),
        )
        .unwrap()
        .unwrap();
        let goals = BTreeMap::from([
            ("family_housing_quality".into(), housing_attainment),
            ("travel".into(), funded["travel"].attainment),
        ]);
        let need: f64 = state.months.iter().map(|r| r.essential_need).sum();
        let short: f64 = state
            .months
            .iter()
            .map(|r| (r.essential_need - r.essential_paid).max(0.))
            .sum();
        Outcome {
            utility: self
                .scorer
                .score(&goals, (1. - short / need).clamp(0., 1.))
                .unwrap()
                .utility,
            essential_failure: state
                .months
                .iter()
                .any(|r| r.essential_paid < r.essential_need),
            housing_attainment,
            travel_attainment: funded["travel"].attainment,
            travel_planned: funded["travel"].planned_usd,
            terminal_liquid: portfolio.total_balance(),
            terminal_estate_diagnostic_only: portfolio.net_worth_f64(),
            decision: state.decision,
            months: state.months,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Record {
    pub month: usize,
    pub owned: bool,
    pub bedrooms: u32,
    pub niceness: u32,
    pub opening_liquid: f64,
    pub essential_need: f64,
    pub essential_paid: f64,
    pub travel_funded: f64,
    pub housing_cash: f64,
    pub sale_proceeds: f64,
}

#[derive(Serialize)]
pub struct Outcome {
    pub utility: f64,
    pub essential_failure: bool,
    pub housing_attainment: f64,
    pub travel_attainment: f64,
    pub travel_planned: f64,
    pub terminal_liquid: f64,
    pub terminal_estate_diagnostic_only: f64,
    pub decision: Option<Decision>,
    pub months: Vec<Record>,
}

#[derive(Default)]
struct PathState {
    observed_returns: Vec<f64>,
    months: Vec<Record>,
    pending: Option<Month>,
    decision: Option<Decision>,
}

struct Policy<'a> {
    model: &'a Model,
    mode: Mode,
}

impl Strategy for Policy<'_> {
    type PathState = RefCell<PathState>;
    fn id(&self) -> StrategyId {
        StrategyId("synthetic-adaptive-housing-poc".into())
    }
    fn init_path<V: StrategyView>(&self, _: &V, _: u64) -> Self::PathState {
        RefCell::default()
    }
    fn emits(&self) -> &[ActionKind] {
        &[ActionKind::Withdrawal, ActionKind::Allocation]
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _: u64,
    ) -> Vec<Action> {
        let month = t.months_since(at(0)) as usize;
        let mut state = state.borrow_mut();
        let choice = if month < DECISION {
            Choice::Stay
        } else {
            match self.mode {
                Mode::Fixed(choice) => choice,
                Mode::Adaptive => {
                    if month == DECISION {
                        state.decision = Some(decide(self.model, &state.observed_returns));
                    }
                    state.decision.as_ref().unwrap().chosen.unwrap_or_else(|| {
                        panic!(
                            "no eligible continuation in toy model: {:?}",
                            state.decision
                        )
                    })
                }
            }
        };
        let portfolio = view.portfolio();
        let book = portfolio
            .state()
            .housing_book()
            .cloned()
            .unwrap_or_default();
        let (forecast, quote) = project(&book, month, choice, &self.model.offers);
        let revised = self.model.anchor.revised(forecast).unwrap();
        // Planning sees current wealth and its own forecast, never sampled
        // current/future investment returns. Actual growth occurs after spending.
        let w = revised
            .step(month, portfolio.state().spendable_balance(), 0., 0., true)
            .month_result;
        let amount = Currency::from_f64_retain;
        let withdrawal = WithdrawalDecision::new(
            amount(w.withdrawals_essential),
            amount(w.withdrawals_flexible),
            amount(w.withdrawals_discretionary),
            sim::account_routing::proportional_by_balance(
                portfolio.state(),
                amount(w.withdrawals_total),
            ),
        )
        .with_prescribed_discretionary(amount(w.prescribed_discretionary))
        .with_income_offset(amount(INCOME + quote.sale_proceeds_usd()));
        state.pending = Some(quote);
        vec![
            Action::Withdrawal(withdrawal),
            Action::Allocation(AllocationDecision {
                stock_fraction: w.after_withdrawals_allocation_savings_portfolio,
                per_account: BTreeMap::new(),
            }),
        ]
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        state: &Self::PathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let mut state = state.borrow_mut();
        let quote = state.pending.take().unwrap();
        let Action::Withdrawal(w) = &actions[0] else {
            panic!("missing withdrawal")
        };
        let Action::Allocation(a) = &actions[1] else {
            panic!("missing allocation")
        };
        let need = quote.essential_demand_usd().unwrap();
        let paid = w.essential.to_f64_lossy();
        let funded = quote.cash_due_usd() * (paid / need).clamp(0., 1.);
        let month = t.months_since(at(0)) as usize;
        let choice = if month < DECISION {
            Choice::Stay
        } else {
            match self.mode {
                Mode::Fixed(c) => c,
                Mode::Adaptive => state.decision.as_ref().unwrap().chosen.unwrap(),
            }
        };
        let selected = selection(choice, &self.model.offers);
        state.months.push(Record {
            month,
            owned: selected.owned,
            bedrooms: selected.bedrooms,
            niceness: selected.niceness,
            opening_liquid: prior.total_balance(),
            essential_need: need,
            essential_paid: paid,
            travel_funded: (w.flexible.to_f64_lossy() + w.discretionary.to_f64_lossy()).min(TRAVEL),
            housing_cash: funded,
            sale_proceeds: quote.sale_proceeds_usd(),
        });
        state.observed_returns.push(
            view.market()
                .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
                .unwrap(),
        );
        let next = quote.fold(prior, w, a, t, INCOME, funded);
        sim::consumption_accounting::grow_accounts(next, a, view, t)
    }
}

struct Tape<'a>(&'a [f64]);
impl Sampler for Tape<'_> {
    type PathState = ();
    fn init_path(&self, _: &SimView, _: u64) {}
    fn sample(
        &self,
        _: &SimView,
        _: &mut (),
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        ["SYNTH_STOCKS", "SYNTH_BONDS"]
            .into_iter()
            .map(|symbol| {
                let event = market::events::MarketEvent::ReturnsObserved {
                    symbol: Symbol::new(symbol),
                    return_: ReturnRate::new(
                        rust_decimal::Decimal::from_f64_retain(
                            self.0[t.months_since(at(0)) as usize],
                        )
                        .unwrap(),
                    ),
                };
                let id = EventId::from_path_local(seed, *counter);
                *counter += 1;
                market::codec::encode(
                    &event,
                    id,
                    t,
                    t,
                    Actor::System(SystemActor::Sampler(SamplerId("synthetic-tape".into()))),
                )
            })
            .collect()
    }
}

pub fn run(model: &Model, mode: Mode, returns: &[f64]) -> Outcome {
    assert_eq!(returns.len(), MONTHS);
    let runner = MCRunner::with_strategy_and_portfolio(
        Tape(returns),
        Policy { model, mode },
        (0..MONTHS).map(at).collect(),
        PortfolioState::new(WEALTH, 0.5),
    );
    let (path, state) =
        runner.run_path_with_rewriter_and_state(&EventLog::in_memory(), 777, &mut IdentityRewriter);
    model.finish(state.into_inner(), &path.portfolio_state)
}
