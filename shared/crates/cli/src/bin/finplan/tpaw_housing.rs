//! Preview schema and presentation adapters for the shared native housing policy.
use super::*;
use shared_housing::{Choice, Home, Purchase};
pub(super) use shared_housing::{Phase, State};
use strategy::conditional_plan::housing as shared_housing;

fn priority_demands(goals: &[goals::GoalInput], n: usize) -> Vec<shared_housing::PriorityDemand> {
    goals
        .iter()
        .map(|g| {
            let mut monthly = vec![0.; n];
            for (_, demand) in &g.slices {
                for (v, d) in monthly.iter_mut().zip(demand) {
                    *v += d;
                }
            }
            shared_housing::PriorityDemand {
                priority: g.priority,
                monthly,
            }
        })
        .collect()
}

/// Bind the same priced choices to their actual CAD financing contracts. The
/// comparable rent is the existing home-cost valuation of the OWNED spec, not
/// the legacy cash dividend that merely cancels the generic rental debit.
pub(super) fn native_inputs(
    plan: &plan_loader::schema::Plan,
    log: &events::EventLog,
    phases: &[Phase],
    goals: &[goals::GoalInput],
    fx: f64,
    n: usize,
) -> Result<Option<strategy::conditional_plan::native::NativeHousingSpec>> {
    use strategy::{
        conditional_plan::native::{NativeHome, NativeHousingSpec},
        housing::{HousingPhase, HousingSelectionEntry},
    };
    if phases.is_empty() {
        return Ok(None);
    }
    let anchors = home_cost::AnchorTable::embedded()?;
    let mut contracts = BTreeMap::new();
    for phase in phases {
        let input = plan
            .housing_needs
            .iter()
            .find(|p| p.phase == phase.id)
            .context("missing native housing phase")?;
        for (rung, choice) in phase
            .choices
            .iter()
            .enumerate()
            .filter(|(_, c)| c.purchase.is_some())
        {
            let spec = &input
                .flex_tiers
                .get(rung - 1)
                .context("missing native housing rung")?
                .buy_spec;
            let purchase = strategy::housing::build::catalogue_entry(
                log,
                &HousingSelectionEntry {
                    phase: HousingPhase::new(&phase.id),
                    tier: cashflow::event::HousingTier::Floor,
                    rung: u8::try_from(rung)?,
                },
            )
            .map_err(|e| anyhow::anyhow!("native housing contract: {e:?}"))?;
            let priced = choice.purchase.as_ref().unwrap();
            ensure!(
                (purchase.price.to_f64_lossy() * fx - priced.price).abs() < 0.01,
                "native housing price differs from Plan's priced choice"
            );
            let service = anchors.owned_home_rent(
                &spec.neighbourhood,
                spec.property_type
                    .context("owned home requires a property type")?,
                spec.beds,
                home_cost::Percentile::new(spec.niceness_percentile)?,
                plan.housing_whole_house_rent_edge,
            );
            let comparable_rent_cad = match service {
                Ok(value) => Some(value.to_f64_lossy()),
                Err(
                    home_cost::HomeCostError::NoRentAnchor(..)
                    | home_cost::HomeCostError::NoYieldAnchor,
                ) => None,
                Err(error) => return Err(error.into()),
            };
            contracts.insert(
                format!("{}:r{rung}", phase.id),
                NativeHome {
                    purchase,
                    comparable_rent_cad,
                },
            );
        }
    }
    Ok(Some(NativeHousingSpec {
        ownership_assumption: Some(strategy::conditional_plan::native::NativeOwnershipAssumption::EqualSpousalJointPrincipalResidence),
        phases: phases.to_vec(),
        priority_demands: priority_demands(goals, n),
        cad_to_usd_at_pricing: fx,
        contracts,
    }))
}

fn home(spec: &plan_loader::schema::HousingSpec) -> Home {
    Home {
        beds: spec.beds as u32,
        price_percentile: spec.niceness_percentile as u32,
        neighbourhood: spec.neighbourhood.clone(),
        property_type: spec
            .property_type
            .map(|t| t.to_string())
            .unwrap_or_default(),
    }
}

pub(super) fn prepare(
    phases: &[plan_loader::schema::HousingNeedPhase],
    log: &events::EventLog,
    housing: &BTreeMap<String, Vec<f64>>,
    start: YearMonth,
    n: usize,
    fx: f64,
    buy: bool,
) -> Result<Vec<Phase>> {
    let mut result = Vec::new();
    for phase in phases.iter().filter(|p| p.phase != "current") {
        let begin = offset(
            start,
            YearMonth::new(phase.start_year.context("housing start year")?, 1)?,
        )
        .max(0) as usize;
        let end = (offset(start, YearMonth::new(phase.end_year + 1, 1)?) as usize).min(n);
        ensure!(begin < end, "invalid housing phase");
        let floor = housing
            .get(&format!("housing_{}", phase.phase))
            .context("missing housing rent floor")?
            .clone();
        let mut choices = vec![Choice {
            home: home(&phase.spec),
            priority: 0,
            rent: floor.clone(),
            purchase: None,
        }];
        let mut rent = floor;
        for (i, tier) in phase.flex_tiers.iter().enumerate() {
            if let Some(premium) =
                housing.get(&format!("housing_{}_flex_rent_r{}", phase.phase, i + 1))
            {
                for (cost, extra) in rent.iter_mut().zip(premium) {
                    *cost += extra;
                }
            }
            let mut purchase = None;
            if buy && !phase.rent_only {
                for env in log.iter() {
                    if let Ok(CashflowEvent::HousingPurchaseConfigured {
                        phase: id,
                        rung,
                        tier: cashflow::event::HousingTier::Floor,
                        price,
                        carrying_cost_monthly,
                        down_payment_fraction,
                        transaction_cost_fraction,
                        selling_cost_fraction,
                        amortization_months,
                        ..
                    }) = cashflow::codec::decode(env)
                    {
                        if id.to_string() == phase.phase && rung as usize == i + 1 {
                            ensure!(purchase.is_none(), "duplicate housing catalogue entry");
                            purchase = Some(Purchase {
                                price: price.to_f64_lossy() * fx,
                                carrying: carrying_cost_monthly.to_f64_lossy() * fx,
                                down: down_payment_fraction,
                                closing: transaction_cost_fraction,
                                selling: selling_cost_fraction,
                                amortization: amortization_months,
                            });
                        }
                    }
                }
                ensure!(purchase.is_some(), "missing priced purchase rung");
            }
            choices.push(Choice {
                home: home(if purchase.is_some() {
                    &tier.buy_spec
                } else {
                    &tier.rent_spec
                }),
                priority: if purchase.is_some() {
                    tier.priority.max(phase.own_priority.unwrap_or(0))
                } else {
                    tier.priority
                },
                rent: rent.clone(),
                purchase,
            });
        }
        result.push(Phase {
            id: phase.phase.clone(),
            start: begin,
            end,
            choices,
        });
    }
    ensure!(
        result.len() == 2
            && result[0].id == "family"
            && result[1].id == "empty_nest"
            && result[0].end == result[1].start,
        "preview needs consecutive family and empty-nest housing phases"
    );
    Ok(result)
}

pub(super) struct Engine {
    core: shared_housing::Engine,
    initial_policy: Policy,
}
impl std::ops::Deref for Engine {
    type Target = shared_housing::Engine;
    fn deref(&self) -> &Self::Target {
        &self.core
    }
}
impl Engine {
    pub fn new(
        base: &Life,
        wealth: f64,
        gamma: f32,
        stock: f64,
        bond: f64,
        variance: f64,
    ) -> Option<Self> {
        if base.housing_inputs.is_empty() {
            return None;
        }
        let forecast = Forecast {
            income: base.income.clone(),
            essential: base.essential.clone(),
            flexible: base.flexible.clone(),
        };
        let goals = priority_demands(&base.goals, base.income.len());
        let core = shared_housing::Engine::new(
            &forecast,
            base.housing_inputs.clone(),
            &goals,
            wealth,
            Assumptions {
                gamma,
                stock_monthly: stock,
                bond_monthly: bond,
                stock_annual_log_variance: variance,
            },
        )
        .expect("validated preview housing inputs");
        let initial_policy = policy_from_core(core.policy(core.initial).clone(), wealth);
        Some(Self {
            core,
            initial_policy,
        })
    }
    pub fn initial_policy(&self) -> &Policy {
        &self.initial_policy
    }
}
#[cfg(test)]
fn apply(life: &mut Life, phase: &Phase, selected: usize) {
    let mut f = Forecast {
        income: life.income.clone(),
        essential: life.essential.clone(),
        flexible: life.flexible.clone(),
    };
    shared_housing::apply(&mut f, phase, selected);
    life.income = f.income;
    life.essential = f.essential;
    life.flexible = f.flexible;
}

pub(super) fn reports(
    base: &Life,
    left: &[PathSummary],
    right: &[PathSummary],
) -> (Vec<serde_json::Value>, Vec<serde_json::Value>) {
    let mut a = Vec::new();
    let mut b = Vec::new();
    for (i, phase) in base.housing_inputs.iter().enumerate() {
        let mut la = serde_json::json!({"phase":phase.id,"choices":phase.choices.iter().map(|c|serde_json::json!({"home":c.home,"tenure":if c.purchase.is_some(){"own"}else{"rent"}})).collect::<Vec<_>>()});
        let mut rb = la.clone();
        for (metric, target, discrete) in [
            (
                "bedrooms",
                phase.choices.iter().map(|c| c.home.beds).max().unwrap() as f64,
                true,
            ),
            ("price_percentile", 100.0, true),
            (
                "years_in_home",
                (phase.end - phase.start) as f64 / 12.0,
                false,
            ),
        ] {
            let values = |paths: &[PathSummary]| {
                paths
                    .iter()
                    .map(|p| {
                        let s = p.housing.as_ref().unwrap();
                        let c = &phase.choices[s.entry[i]];
                        match metric {
                            "bedrooms" => c.home.beds as f64,
                            "price_percentile" => c.home.price_percentile as f64,
                            _ => s.covered[i] as f64 / 12.0,
                        }
                    })
                    .collect::<Vec<_>>()
            };
            let l = values(left);
            let r = values(right);
            let (lh, rh) = goals::histograms(&l, &r, target, discrete);
            la[metric] =
                serde_json::json!({"expected":l.iter().sum::<f64>()/l.len() as f64,"histogram":lh});
            rb[metric] = serde_json::json!({"expected":r.iter().sum::<f64>()/r.len() as f64,"histogram":rh,"cost_vs_planned":goals::difference(&l,&r)});
        }
        for (out, paths) in [(&mut la, left), (&mut rb, right)] {
            out["purchase_probability"] = serde_json::json!(
                paths
                    .iter()
                    .filter(|p| phase.choices[p.housing.as_ref().unwrap().entry[i]]
                        .purchase
                        .is_some())
                    .count() as f64
                    / paths.len() as f64
            );
            out["home_kept_and_funded_probability"] = serde_json::json!(
                paths
                    .iter()
                    .filter(|p| p.housing.as_ref().unwrap().covered[i] == phase.end - phase.start)
                    .count() as f64
                    / paths.len() as f64
            );
            out["expected_years_owned"] = serde_json::json!(
                paths
                    .iter()
                    .map(|p| p.housing.as_ref().unwrap().owned[i] as f64 / 12.0)
                    .sum::<f64>()
                    / paths.len() as f64
            );
            out["choice_probabilities"] = serde_json::json!(
                (0..phase.choices.len())
                    .map(|j| paths
                        .iter()
                        .filter(|p| p.housing.as_ref().unwrap().entry[i] == j)
                        .count() as f64
                        / paths.len() as f64)
                    .collect::<Vec<_>>()
            );
        }
        a.push(la);
        b.push(rb);
    }
    (a, b)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture() -> Life {
        let mut life = super::super::tests::life("housing", 1000.0);
        let floor = |start: usize, end: usize| {
            (0..120)
                .map(|m| {
                    if (start..end).contains(&m) {
                        100.0
                    } else {
                        0.0
                    }
                })
                .collect::<Vec<_>>()
        };
        let home = Home {
            beds: 3,
            price_percentile: 50,
            neighbourhood: "test".into(),
            property_type: "condo".into(),
        };
        life.housing_inputs = vec![
            Phase {
                id: "family".into(),
                start: 12,
                end: 72,
                choices: vec![
                    Choice {
                        home: home.clone(),
                        priority: 0,
                        rent: floor(12, 72),
                        purchase: None,
                    },
                    Choice {
                        home: Home {
                            price_percentile: 80,
                            ..home.clone()
                        },
                        priority: 2,
                        rent: floor(12, 72),
                        purchase: Some(Purchase {
                            price: 100_000.0,
                            carrying: 50.0,
                            down: 0.2,
                            closing: 0.03,
                            selling: 0.05,
                            amortization: 300,
                        }),
                    },
                ],
            },
            Phase {
                id: "empty_nest".into(),
                start: 72,
                end: 120,
                choices: vec![Choice {
                    home,
                    priority: 0,
                    rent: floor(72, 120),
                    purchase: None,
                }],
            },
        ];
        life
    }
    #[test]
    fn office_preserves_higher_priority_downsize_but_basic_home_does_not_reserve_junior_upgrades() {
        let mut base = fixture();
        let mut office = base.housing_inputs[0].choices[1].clone();
        office.home.beds = 4;
        office.priority = 4;
        base.housing_inputs[0].choices.push(office);
        let mut downsize = base.housing_inputs[1].choices[0].clone();
        downsize.priority = 3;
        for cost in &mut downsize.rent[72..] {
            *cost = 1_000_000.0;
        }
        base.housing_inputs[1].choices.push(downsize);
        let engine = Engine::new(&base, 500_000.0, 0.79, 0.004, 0.001, 0.03).unwrap();
        let selected = engine.choose(0, 0, 12, 500_000.0, true);
        assert_eq!(engine.choice(selected, 0), 1); // nice home, no office
        base.housing_inputs[1].choices[1].priority = 5;
        let engine = Engine::new(&base, 500_000.0, 0.79, 0.004, 0.001, 0.03).unwrap();
        assert_eq!(
            engine.choice(engine.choose(0, 0, 12, 500_000.0, true), 0),
            2
        );
    }
    #[test]
    fn purchase_and_sale_replace_rent_and_conserve_equity() {
        let base = fixture();
        let mut life = base.clone();
        let phase = &base.housing_inputs[0];
        apply(&mut life, phase, 1);
        let buy = phase.choices[1].purchase.as_ref().unwrap();
        let pay = payment(80_000.0, 0.045, 300);
        assert_eq!(life.essential[11], base.essential[11]);
        assert!((life.essential[12] - base.essential[12] - (23_000.0 + 50.0 - 100.0)).abs() < 1e-6);
        assert!((life.essential[13] - base.essential[13] - (50.0 + pay - 100.0)).abs() < 1e-6);
        // The sale pays its accrued payoff directly. Do not report a separate
        // regular mortgage withdrawal and then return the same principal as cash.
        assert!((life.essential[72] - base.essential[72]).abs() < 1e-6);
        assert!((life.income[72] - (buy.equity(60) - pay)).abs() < 1e-6);
        assert_eq!(life.income[73], base.income[73]);
    }
    fn fast_path(engine: &Engine, end: usize, balance: impl Fn(usize) -> f64) -> (State, Vec<f64>) {
        use strategy::conditional_plan::schedule::{Actor, Schedule};
        let schedule = Schedule::new(
            Actor {
                policy: &engine.initial_policy().core,
                housing: Some(engine),
            },
            vec![],
        )
        .unwrap();
        let mut state = schedule.initial();
        let mut movements = Vec::new();
        for m in 0..=end {
            let step = schedule
                .step(&mut state, m, balance(m), 0., 0., true)
                .unwrap();
            movements.push(step.opening_cash_movement);
        }
        (state.housing.unwrap(), movements)
    }
    #[test]
    fn unfunded_purchase_has_no_ownership_or_future_sale() {
        let base = fixture();
        let engine = Engine::new(&base, 500_000., 0.79, 0.004, 0.001, 0.03).unwrap();
        let (state, movements) = fast_path(&engine, 12, |_| 10.);
        assert_eq!(state.entry[0], 0);
        assert_eq!(state.index, 0);
        assert!(movements.iter().all(|v| *v == 0.));
        assert_eq!(engine.life(state.index).income[72], 0.);
    }
    #[test]
    fn distressed_owner_sells_once_and_cancels_the_later_sale() {
        let base = fixture();
        let engine = Engine::new(&base, 500_000., 0.79, 0.004, 0.001, 0.03).unwrap();
        let (state, movements) = fast_path(&engine, 21, |m| if m >= 20 { 0. } else { 500_000. });
        let buy = base.housing_inputs[0].choices[1].purchase.as_ref().unwrap();
        let pay = payment(80_000., 0.045, 300);
        // Seven actual payments, then the eighth month's interest at sale.
        assert!((movements[20] - (buy.equity(8) - pay)).abs() < 1e-6);
        assert_eq!(movements[21], 0.);
        assert_eq!(state.entry[0], 1);
        assert_eq!(state.index, 0);
        assert_eq!(engine.life(state.index).income[72], 0.);
    }
    #[test]
    fn higher_priority_goal_reserve_can_prevent_a_purchase() {
        let mut base = fixture();
        let engine = Engine::new(&base, 500_000.0, 0.79, 0.004, 0.001, 0.03).unwrap();
        assert_eq!(engine.choose(0, 0, 12, 500_000.0, true), 1);
        base.goals.push(goals::GoalInput {
            id: "senior".into(),
            label: "Senior".into(),
            priority: 1,
            unit: scoring::GoalUnit::FractionOfCostFunded,
            target_description: String::new(),
            unsupported: None,
            gift_tier: None,
            slices: vec![(
                None,
                (0..120)
                    .map(|m| if m == 60 { 1_000_000.0 } else { 0.0 })
                    .collect(),
            )],
        });
        let engine = Engine::new(&base, 500_000.0, 0.79, 0.004, 0.001, 0.03).unwrap();
        assert_eq!(engine.choose(0, 0, 12, 500_000.0, true), 0);
    }
}
