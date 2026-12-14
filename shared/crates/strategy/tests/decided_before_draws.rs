//! A month is decided before it is drawn (`Run.nonAnticipating` in the Lean
//! spec): two worlds that agree before month `T` and differ in its draws —
//! its returns, rates and inflation, or the household's own events (a death,
//! a disability that cuts a salary) — give every strategy the same decisions
//! up to and including month `T`, and different ones after.
//!
//! The runner makes this structural: a month opens (the levels its market
//! opens at), the strategy decides, and only then do the month's draws
//! exist: its household events and its market's row. This test would fail if
//! any strategy, or the runner, let a decision read the month's own draws.
//! Every registered family is here, the conditional plan included.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use domain::time::Timestamp;
use events::{EventEnvelope, EventLog};
use preference::PreferenceSnapshot;
use sim::action::{Action, ActionKind};
use sim::optimizable::OptimizableStrategy;
use sim::portfolio_state::PortfolioState;
use sim::sampler_chain::SamplerChain;
use sim::strategy::Strategy;
use sim::view::SimView;
use sim::{CanonicalChainConfig, MCRunner, StrategyView, canonical_v3_chain};

/// The month, from the plan's first, whose draws the second world changes.
const T: usize = 7;
const MONTHS: usize = T + 3;

/// An invented household: two members, one account, spending in USD and
/// CAD, a CAD pension, and a disability-insurance contract. Alice's salary
/// has a yearly raise, so a disability's cut lands before its later steps.
const PLAN: &str = r#"
evaluation_date: 2026-05-08
tax: proportional
initial_wealth: 1000000
members:
  - {name: alice, birth_year: 1966, sex: female}
  - {name: bob, birth_year: 1962, sex: male}
income:
  - {name: alice_salary, member: alice, amount_per_yr: 90000, end_year: 2031, real_growth_rate: 0.02}
  - {name: bob_pension, member: bob, amount_per_yr: 30000, end_year: 2045, currency: cad}
expenses:
  essential:
    - {name: rent, amount_per_yr: 36000, end_year: 2085}
    - {name: cad_groceries, amount_per_yr: 12000, end_year: 2085, currency: cad}
  flexible:
    - {name: travel, amount_per_yr: 12000, end_year: 2085}
goals:
  - id: travel
    priority: 1
    binds: [{lines: [travel]}]
disability_insurance:
  alice:
    monthly_premium: 80
    monthly_benefit: 5000
    elimination_months: 3
    benefit_to_age: 65
    own_occ: true
    benefit_taxable: false
    currency: cad
"#;

fn plan_log(name: &str) -> EventLog {
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("decided_before_draws");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.yaml"));
    std::fs::write(&path, PLAN).unwrap();
    plan_loader::load_plan(&path)
        .expect("invented plan loads")
        .log
}

/// How the second world's month `T` differs from the first's.
#[derive(Clone, Copy, Debug)]
enum Change {
    /// Every return, rate and inflation of the month moved.
    Market,
    /// A member dies in the month (and only then).
    Death {
        household: domain::id::HouseholdId,
        member: domain::id::MemberId,
    },
    /// A member's salary is cut by a disability from the month on.
    Disabled { salary: domain::id::RecurringId },
}

/// The production chain; in the second world month `T`'s draws are changed,
/// nothing before it.
struct World<C> {
    chain: C,
    changed: Option<(Timestamp, Change)>,
}

impl<C: SamplerChain> SamplerChain for World<C> {
    type PathState = C::PathState;
    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        self.chain.init_path(view, seed)
    }
    fn opening(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        self.chain.opening(view, state, t, seed, counter)
    }
    fn fire(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let drawn = self.chain.fire(view, state, t, seed, counter);
        let Some((at, change)) = self.changed else {
            return drawn;
        };
        match change {
            // A member who died in month `T` dies once.
            Change::Death { member, .. } if t > at => drawn
                .into_iter()
                .filter(|env| {
                    !matches!(plan::codec::household::decode(env),
                        Ok(plan::HouseholdEvent::MemberDeceased { member: m, .. }) if m == member)
                })
                .collect(),
            _ if t != at => drawn,
            Change::Market => drawn
                .into_iter()
                .map(|env| {
                    let Ok(market::MarketEvent::ReturnsObserved { symbol, return_ }) =
                        market::codec::decode(&env)
                    else {
                        return env;
                    };
                    let moved = market::MarketEvent::ReturnsObserved {
                        symbol,
                        return_: domain::rate::ReturnRate::new(
                            return_.value() - rust_decimal::Decimal::new(3, 1),
                        ),
                    };
                    market::codec::encode(
                        &moved,
                        env.id,
                        env.occurred_at,
                        env.recorded_at,
                        env.actor,
                    )
                })
                .collect(),
            Change::Death { household, member } => {
                let mut drawn: Vec<_> = drawn
                    .into_iter()
                    .filter(|env| {
                        !matches!(plan::codec::household::decode(env),
                            Ok(plan::HouseholdEvent::MemberDeceased { member: m, .. }) if m == member)
                    })
                    .collect();
                drawn.insert(
                    0,
                    plan::codec::household::encode(
                        &plan::HouseholdEvent::MemberDeceased {
                            household,
                            member,
                            wealth_at_death: domain::currency::Currency::zero(),
                        },
                        domain::id::EventId::from_path_local(seed, u64::MAX),
                        t,
                        t,
                        events::Actor::System(events::SystemActor::InitialPlanIngest),
                    ),
                );
                drawn
            }
            Change::Disabled { salary } => {
                let mut drawn = drawn;
                drawn.insert(
                    0,
                    cashflow::codec::encode(
                        &cashflow::CashflowEvent::RecurringIncomeModified {
                            id: salary,
                            change: cashflow::RecurringChange::PercentIncrease(-0.6),
                            at: t.date(),
                        },
                        domain::id::EventId::from_path_local(seed, u64::MAX - 1),
                        t,
                        t,
                        events::Actor::System(events::SystemActor::InitialPlanIngest),
                    ),
                );
                drawn
            }
        }
    }
}

/// A month's decision, and what it was made on: the balance, the members
/// alive and the month's income.
#[derive(Clone, Debug, PartialEq)]
struct Decision {
    actions: String,
    balance: f64,
    alive: usize,
    income: f64,
}

/// A strategy that records every decision it makes, by month.
struct Recorded<St> {
    inner: St,
    decisions: Arc<Mutex<BTreeMap<Timestamp, Decision>>>,
}

impl<St: Strategy> Strategy for Recorded<St> {
    type PathState = St::PathState;
    fn forecast_sources(&self) -> Option<std::sync::Arc<sim::forecast_source::ForecastSources>> {
        self.inner.forecast_sources()
    }
    fn funding_policy(&self) -> sim::portfolio_state::funding::FundingPolicy {
        self.inner.funding_policy()
    }
    fn id(&self) -> events::StrategyId {
        self.inner.id()
    }
    fn init_path<V: StrategyView>(&self, view: &V, seed: u64) -> Self::PathState {
        self.inner.init_path(view, seed)
    }
    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        let actions = self.inner.act(view, state, t, seed);
        let (mut income, mut essential, mut flexible) = ([0.], [0.], [0.]);
        view.cashflow().income_essential_flex_by_mfn(
            cashflow::MfnWindow::from_origin(cashflow::YearMonth::from_date(t.date()), 1),
            &mut income,
            &mut essential,
            &mut flexible,
        );
        let decision = Decision {
            actions: format!("{actions:?}"),
            balance: view.portfolio().balance_f64(),
            alive: view.household().n_alive_members(),
            income: income[0],
        };
        self.decisions.lock().unwrap().insert(t, decision);
        actions
    }
    fn emits(&self) -> &[ActionKind] {
        self.inner.emits()
    }
    fn events_bring<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        self.inner.events_bring(view, state, t, seed)
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        state: &Self::PathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        self.inner.fold_portfolio(prior, state, actions, view, t)
    }
}

/// Account ids a run mints (a sleeve's bucket) are fresh in every run: name
/// each by the order it first appears in.
fn named_accounts(decisions: BTreeMap<Timestamp, Decision>) -> BTreeMap<Timestamp, Decision> {
    let mut names: Vec<String> = Vec::new();
    decisions
        .into_iter()
        .map(|(t, mut decision)| {
            let mut out = String::new();
            let mut rest = decision.actions.as_str();
            while let Some(at) = rest.find("AccountId(") {
                let (before, after) = rest.split_at(at + "AccountId(".len());
                let end = after.find(')').expect("closed account id");
                let id = after[..end].to_string();
                let n = names.iter().position(|x| *x == id).unwrap_or_else(|| {
                    names.push(id);
                    names.len() - 1
                });
                out.push_str(before);
                out.push_str(&format!("#{n}"));
                rest = &after[end..];
            }
            out.push_str(rest);
            decision.actions = out;
            (t, decision)
        })
        .collect()
}

/// How a run settles tax: not at all, or as the CLI runs the conditional
/// plan, its decisions reading the projected tax.
#[derive(Clone, Copy, Debug)]
enum Tax {
    Off,
    Projected,
}

impl Tax {
    fn rewriter(self, log: &EventLog) -> Box<dyn sim::ActionRewriter> {
        match self {
            Tax::Off => Box::new(sim::IdentityRewriter),
            Tax::Projected => {
                let types = events::project(log, &portfolio::AccountProjection, None)
                    .expect("invented accounts")
                    .iter()
                    .map(|(id, account)| (*id, account.account_type))
                    .collect::<BTreeMap<_, _>>();
                Box::new(tax_optimize::ChainedRewriter::new(
                    tax_optimize::SequencerRewriter::new(
                        tax_optimize::sequencing::TaxAwareSequencer::new(types.clone()),
                        types.clone(),
                    ),
                    tax_optimize::TaxSettlementRewriter::new(
                        types,
                        BTreeMap::new(),
                        Default::default(),
                    )
                    .with_tax_forecast(true)
                    .with_consumption_funding(true),
                ))
            }
        }
    }
}

/// Each month's decisions in a world, for one strategy, with tax settled as
/// `tax` says.
fn decisions_taxed<St: Strategy + Sync>(
    strategy: St,
    log: &EventLog,
    turns: &[Timestamp],
    changed: Option<(Timestamp, Change)>,
    seed: u64,
    tax: Tax,
) -> BTreeMap<Timestamp, Decision> {
    let decisions = Arc::new(Mutex::new(BTreeMap::new()));
    let anchor = turns[0];
    let chain = World {
        chain: canonical_v3_chain(CanonicalChainConfig::production(anchor, None)).unwrap(),
        changed,
    };
    let runner = MCRunner::with_strategy_from_log(
        chain,
        Recorded {
            inner: strategy,
            decisions: decisions.clone(),
        },
        turns.to_vec(),
        log,
    )
    .expect("runner from the invented plan");
    runner
        .run_path_with_rewriter(log, seed, &mut tax.rewriter(log))
        .unwrap();
    let decided = decisions.lock().unwrap().clone();
    named_accounts(decided)
}

/// Parameters at the middle of a strategy's search space, with `fixed` ones
/// outside it.
fn midpoint_params<St: OptimizableStrategy>(fixed: &serde_json::Value) -> St::Params {
    let mut params: serde_json::Map<String, serde_json::Value> = St::parameter_space()
        .dims
        .iter()
        .map(|d| (d.name.clone(), serde_json::json!((d.min + d.max) / 2.)))
        .collect();
    params.extend(
        fixed
            .as_object()
            .into_iter()
            .flatten()
            .map(|(k, v)| (k.clone(), v.clone())),
    );
    serde_json::from_value(serde_json::Value::Object(params)).expect("midpoint parameters")
}

/// The ways month `T` can differ: its market, a member's death, a
/// disability that cuts the earning member's salary.
fn changes(log: &EventLog) -> Vec<Change> {
    let household = sim::HouseholdSnapshot::from_log(log).expect("invented household");
    let salaries = sim::income_seam::member_salary_streams_from_log(log);
    let (&earner, salary) = salaries.iter().next().expect("an earning member");
    let other = household
        .sorted_alive_member_ids()
        .into_iter()
        .find(|m| *m != earner)
        .expect("a second member");
    vec![
        Change::Market,
        Change::Death {
            household: household.id().expect("founded household"),
            member: other,
        },
        Change::Disabled { salary: salary.id },
    ]
}

/// The same decisions before and in month `T` in both worlds, different ones
/// after it, for `strategy` built by `build` from the invented plan.
fn assert_decided_before<St: Strategy + Sync>(name: &str, log: &EventLog, build: impl Fn() -> St) {
    assert_decided_before_taxed(name, log, Tax::Off, build)
}

/// [`assert_decided_before`], with tax settled as `tax` says.
fn assert_decided_before_taxed<St: Strategy + Sync>(
    name: &str,
    log: &EventLog,
    tax: Tax,
    build: impl Fn() -> St,
) {
    let turns = test_support::monthly_turns((2026, 5), MONTHS);
    for change in changes(log) {
        for seed in [3, 11] {
            let same = decisions_taxed(build(), log, &turns, None, seed, tax);
            let other = decisions_taxed(build(), log, &turns, Some((turns[T], change)), seed, tax);
            assert_eq!(same.len(), MONTHS, "{name}: every month decided");
            for t in &turns[..=T] {
                assert_eq!(
                    same[t], other[t],
                    "{name} (seed {seed}): its decision at {t:?} read month {:?}'s {change:?}",
                    turns[T]
                );
            }
            // What the change reaches that later months are decided on: the
            // balance after a market move, the household after a death, the
            // income after a disability.
            let reached = |t: &Timestamp| match change {
                Change::Market => same[t].balance != other[t].balance,
                Change::Death { .. } => same[t].alive != other[t].alive,
                Change::Disabled { .. } => same[t].income != other[t].income,
            };
            assert!(
                turns[T + 1..].iter().all(reached),
                "{name} (seed {seed}): month {:?}'s {change:?} should reach what later months \
                 are decided on",
                turns[T],
            );
        }
    }
}

/// [`assert_decided_before`] for an optimizable strategy at the middle of its
/// search space.
fn assert_decided_before_draws<St: OptimizableStrategy + Sync>(
    name: &str,
    fixed: serde_json::Value,
) {
    let log = plan_log(name);
    assert_decided_before(name, &log, || {
        St::from_params(
            midpoint_params::<St>(&fixed),
            &log,
            &PreferenceSnapshot::default(),
        )
        .unwrap_or_else(|e| panic!("{name}: {e:?}"))
    });
}

macro_rules! decided_before_draws {
    ($($test:ident: $strategy:ty $(, $fixed:tt)?;)*) => {$(
        #[test]
        fn $test() {
            #[allow(unused_mut, unused_assignments)]
            let mut fixed = serde_json::json!({});
            $(fixed = serde_json::json!($fixed);)?
            assert_decided_before_draws::<$strategy>(stringify!($test), fixed);
        }
    )*};
}

decided_before_draws! {
    tpaw: strategy::tpaw::TpawStrategy;
    spawglide: strategy::spaw::SpawStrategy;
    fixed_e75: strategy::FixedAllocE75;
    fixed_e90: strategy::FixedAllocE90;
    fixed_e100: strategy::FixedAllocE100;
    kaplan_b_t55: strategy::KaplanBudgetT55;
    kaplan_b_t100: strategy::KaplanBudgetT100;
    das_dp_with_plan_schedule: strategy::DasDpWithPlanSchedule, {"initial_wealth": 1_000_000.0,
        "tier_threshold_g1": 100_000.0, "tier_threshold_g2": 300_000.0, "tier_threshold_g3": 600_000.0};
    tpaw_allocation_with_plan_schedule: strategy::TpawAllocationWithPlanSchedule;
    fixed_plan_h: strategy::fixed_plan::FixedPlanH, {"stock_fraction": 0.6};
    tpaw_with_di: strategy::TpawWithDisabilityInsurance;
    spaw_with_di: strategy::SpawWithDisabilityInsurance;
    tpaw_flex_sleeve: strategy::TpawWithFlexDefenseSleeve;
    tpaw_flex_sleeve_uncond: strategy::TpawWithUnconditionalFlexSleeve;
    tpaw_with_di_diag_null: strategy::tpaw_with_di_diag::TpawWithDiDiagNull;
    tpaw_with_di_diag_premium: strategy::tpaw_with_di_diag::TpawWithDiDiagPremium;
    fixed_e90_h: strategy::FixedAllocE90H;
    kaplan_h_t55: strategy::KaplanHousingT55;
    tpaw_with_housing: strategy::TpawWithHousing;
}

/// The conditional plan (`strategy::conditional_plan`), on the native
/// accounting the CLI runs it on: its declared forecast and the expected
/// wealth it anchors to, deciding from the observed budget, with and without
/// the forecast it rebuilds from the household's own streams and projected
/// tax. It is not an optimizable strategy (its policy is a prepared forecast,
/// not a point in a search space), so it is built here directly.
#[test]
fn conditional_plan() {
    use strategy::conditional_plan::{
        Assumptions, Forecast, ForecastPolicy,
        native::NativePolicy,
        schedule::{Actor, Schedule},
    };
    let log = plan_log("conditional_plan");
    let horizon = sim::horizon::horizon_from_log(&log);
    let months = horizon.len_months as usize;
    let forecast = ForecastPolicy::new(
        Forecast {
            income: vec![10_000.; months],
            essential: vec![4_000.; months],
            flexible: vec![1_000.; months],
        },
        1_000_000.,
        Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
    )
    .expect("invented forecast");
    let policy = || {
        NativePolicy::new(
            Schedule::new(
                Actor {
                    policy: &forecast,
                    housing: None,
                },
                vec![],
            )
            .expect("one source"),
            horizon.start_at,
        )
        .expect("no housing")
    };
    assert_decided_before("conditional_plan", &log, policy);
    assert_decided_before_taxed("conditional_plan_observed", &log, Tax::Projected, || {
        policy()
            .with_observed_forecast(true)
            .expect("one common cashflow source")
    });
}

/// A chain that opens a month with one of its own draws: the death of a
/// member of the household, dated on its first day.
struct OpensWithDeath<C> {
    chain: C,
    death: (Timestamp, domain::id::HouseholdId, domain::id::MemberId),
}

impl<C: SamplerChain> SamplerChain for OpensWithDeath<C> {
    type PathState = C::PathState;
    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        self.chain.init_path(view, seed)
    }
    fn opening(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let mut opening = self.chain.opening(view, state, t, seed, counter);
        let (at, household, member) = self.death;
        if t == at {
            opening.push(plan::codec::household::encode(
                &plan::HouseholdEvent::MemberDeceased {
                    household,
                    member,
                    wealth_at_death: domain::currency::Currency::zero(),
                },
                domain::id::EventId::from_path_local(seed, u64::MAX),
                t,
                t,
                events::Actor::System(events::SystemActor::InitialPlanIngest),
            ));
        }
        opening
    }
    fn fire(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        self.chain.fire(view, state, t, seed, counter)
    }
}

/// The runner refuses a month that opens with anything but the levels its
/// market opens at: a death known when the month opens would be known to
/// its decision.
#[test]
#[should_panic(expected = "a month opens only with the levels its market opens at")]
fn a_month_cannot_open_with_a_death() {
    let log = plan_log("opens_with_death");
    let turns = test_support::monthly_turns((2026, 5), MONTHS);
    let Change::Death { household, member } = changes(&log)[1] else {
        unreachable!("the second change is a death")
    };
    let chain = OpensWithDeath {
        chain: canonical_v3_chain(CanonicalChainConfig::production(turns[0], None)).unwrap(),
        death: (turns[T], household, member),
    };
    let strategy = strategy::tpaw::TpawStrategy::from_params(
        midpoint_params::<strategy::tpaw::TpawStrategy>(&serde_json::json!({})),
        &log,
        &PreferenceSnapshot::default(),
    )
    .unwrap();
    MCRunner::with_strategy_from_log(chain, strategy, turns, &log)
        .expect("runner from the invented plan")
        .run_path(&log, 3);
}
