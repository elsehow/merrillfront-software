use super::{DECISION, MONTHS, at, opportunities, tape::Tape};
use cashflow::TaxFacet;
use domain::{
    currency::{Currency, USD},
    id::{EventId, HouseholdId, MemberId, RecurringId},
    sex::Sex,
};
use events::EventLog;
use scoring::goal_utility::{Profile, Scorer, funding, housing};
use serde::Serialize;

use sim::{MCRunner, PortfolioState};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Mutex,
};
use strategy::conditional_plan::{
    Assumptions, Forecast,
    housing::{Choice, Home, Phase, Purchase},
    native::{
        HousingSelector, NativeHome, NativeHousingSpec, NativeOwnershipAssumption, NativeSpec,
        PreparedNative,
    },
};
pub const WEALTH: f64 = 160_000.;
pub const INCOME: f64 = 4000.;
pub const ESSENTIAL: f64 = 1000.;
pub const TRAVEL: f64 = 2000.;
pub struct Model {
    pub catalogue: opportunities::Catalogue,
    pub offers: Vec<opportunities::Offer>,
    pub tolerance: f64,
    prepared: PreparedNative,
    log: EventLog,
    opening: PortfolioState,
    scorer: Scorer,
    housing: Vec<housing::Phase>,
    current: opportunities::Offer,
}
#[derive(Debug, PartialEq, Serialize)]
pub struct Month {
    pub month: usize,
    pub bedrooms: u32,
    pub niceness: u32,
    pub owned: bool,
    pub essential_need: f64,
    pub essential_paid: f64,
    pub travel_funded: f64,
    pub housing_cash: f64,
    pub sale_proceeds: f64,
    pub home_value: f64,
    pub debt: f64,
}
#[derive(Debug, PartialEq, Serialize)]
pub struct Outcome {
    pub utility: f64,
    pub essential_failure: bool,
    pub goals: BTreeMap<String, f64>,
    pub travel_planned: f64,
    pub terminal_liquid: f64,
    pub estate_diagnostic_only: f64,
    pub months: Vec<Month>,
}
impl Model {
    pub fn new(profile: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let profile: Profile = serde_json::from_str(profile)?;
        if profile.schema_version != 3 {
            return Err("this evaluator requires v3 separate essentials".into());
        }
        let scorer = profile.compile()?;
        let housing = profile.housing.clone();
        if housing.len() != 1
            || housing[0].phase != "family"
            || housing[0].start_month != 0
            || housing[0].end_month != MONTHS as u32
            || profile.spending != ["travel"]
        {
            return Err(
                "profile must bind the fixture's whole-life family housing and travel goals".into(),
            );
        }
        let tolerance = profile
            .admissibility
            .as_ref()
            .ok_or("missing essentials gate")?
            .max_failure_probability;
        // Tiny exact support permits only zero-risk conditional policies. This
        // avoids spending a lifetime tolerance independently at multiple nodes.
        if tolerance >= 0.5 {
            return Err("fixture requires essential tolerance below 0.5".into());
        }
        let catalogue = opportunities::generate(
            &home_cost::AnchorTable::embedded()?,
            opportunities::NEIGHBOURHOOD,
        );
        if !catalogue.unpriced.is_empty() {
            return Err("catalogue has missing price inputs".into());
        }
        let current = catalogue
            .offers
            .iter()
            .find(|o| !o.owned && o.bedrooms == 4 && o.niceness == 80 && o.property_type == "condo")
            .ok_or("current home missing")?
            .clone();
        let mut offers = catalogue.offers.clone();
        // Native rentals are represented as nonnegative incremental streams.
        // Price sorting is solely an accounting adapter, not a priority order.
        offers.sort_by(|a, b| {
            a.owned
                .cmp(&b.owned)
                .then_with(|| a.cost_mid_cad.total_cmp(&b.cost_mid_cad))
        });
        let choice = |o: &opportunities::Offer| Choice {
            home: Home {
                beds: o.bedrooms,
                price_percentile: o.niceness,
                neighbourhood: catalogue.neighbourhood.clone(),
                property_type: o.property_type.clone(),
            },
            priority: 1,
            rent: vec![o.service_cad; MONTHS],
            purchase: o.owned.then_some(Purchase {
                price: o.cost_mid_cad,
                carrying: o.cost_mid_cad * 0.02 / 12.,
                down: 0.2,
                closing: 0.02,
                selling: 0.05,
                amortization: 240,
            }),
        };
        let contracts = offers
            .iter()
            .enumerate()
            .filter(|(_, o)| o.owned)
            .map(|(rung, o)| {
                (
                    format!("family:r{rung}"),
                    NativeHome {
                        purchase: strategy::housing::HomePurchase {
                            phase: strategy::housing::HousingPhase::new("family"),
                            rung: rung as u8,
                            purchase_month_offset: DECISION as u32,
                            sale_month_offset: None,
                            selling_cost_fraction: 0.05,
                            price: Currency::from_f64(o.cost_mid_cad),
                            down_payment_fraction: 0.2,
                            amortization_months: 240,
                            term_months: 240,
                            rate_convention: strategy::housing::RateConvention::Monthly,
                            rate_spread_annual: 0.,
                            imputed_rent_monthly: Currency::from_f64(o.service_cad),
                            carrying_cost_monthly: Currency::from_f64(o.cost_mid_cad * 0.02 / 12.),
                            transaction_cost_fraction: 0.02,
                            purchase_window: None,
                        },
                        comparable_rent_cad: Some(o.service_cad),
                    },
                )
            })
            .collect();
        let prepared = PreparedNative::new(NativeSpec {
            schema_version: 1,
            accounted_reference: false,
            spending: Default::default(),
            accounting: None,
            market_forecast: None,
            dated_market_forecast: None,
            own_source: None,
            expected_wealth_usd: WEALTH,
            assumptions: Assumptions {
                gamma: profile.rra as f32,
                stock_monthly: 0.,
                bond_monthly: 0.,
                stock_annual_log_variance: 0.03,
            },
            own: Forecast {
                income: vec![INCOME; MONTHS],
                essential: vec![ESSENTIAL + current.cost_mid_cad; MONTHS],
                flexible: vec![TRAVEL; MONTHS],
            },
            shared: vec![],
            housing: Some(NativeHousingSpec {
                phases: vec![
                    Phase {
                        id: "current".into(),
                        start: 0,
                        end: DECISION,
                        choices: vec![choice(&current)],
                    },
                    Phase {
                        id: "family".into(),
                        start: DECISION,
                        end: MONTHS,
                        choices: offers.iter().map(choice).collect(),
                    },
                ],
                priority_demands: vec![],
                cad_to_usd_at_pricing: 1.,
                contracts,
                ownership_assumption: Some(
                    NativeOwnershipAssumption::EqualSpousalJointPrincipalResidence,
                ),
            }),
        })?;
        let mut log = EventLog::in_memory();
        let actor = testkit::ingest_actor();
        let member = MemberId::new();
        let partner = MemberId::new();
        let household = HouseholdId::new();
        testkit::append_founded(&mut log, household, member, at(0), &actor);
        testkit::append_birthed(
            &mut log,
            member,
            testkit::ymd((1971, 1, 1)),
            Sex::Male,
            at(0),
            &actor,
        );
        testkit::append_partner_added(&mut log, household, partner, at(0), &actor);
        testkit::append_birthed(
            &mut log,
            partner,
            testkit::ymd((1971, 1, 1)),
            Sex::Female,
            at(0),
            &actor,
        );
        testkit::append_marriage(&mut log, household, (member, partner), at(0), &actor);
        let mut add = |name: &str, amount: f64, start: usize, end: usize, flexible: bool| {
            let mut facets = testkit::essential_usd_facets();
            if flexible {
                facets.category = cashflow::CategoryFacet::Discretionary;
            }
            // Saved prices are fractional dollars: emit typed events directly.
            let ev = cashflow::CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: name.into(),
                payer: member,
                amount_per_period: Currency::<USD>::from_f64(amount),
                period: cashflow::Period::Monthly,
                start: at(start).date(),
                end: Some(at(end - 1).date()),
                condition: cashflow::Condition::AnyMemberAlive(vec![member, partner]),
                facets,
            };
            log.append(cashflow::codec::encode(
                &ev,
                EventId::new(),
                at(0),
                at(0),
                actor.clone(),
            ))
            .unwrap();
        };
        add("essential", ESSENTIAL, 0, MONTHS, false);
        add("travel", TRAVEL, 0, MONTHS, true);
        add("housing_current", current.cost_mid_cad, 0, DECISION, false);
        add(
            "housing_family",
            offers[0].cost_mid_cad,
            DECISION,
            MONTHS,
            false,
        );
        let mut previous = offers[0].cost_mid_cad;
        for (rung, o) in offers
            .iter()
            .enumerate()
            .skip(1)
            .take_while(|(_, o)| !o.owned)
        {
            add(
                &format!("housing_family_flex_rent_r{rung}"),
                o.cost_mid_cad - previous,
                DECISION,
                MONTHS,
                true,
            );
            previous = o.cost_mid_cad;
        }
        let mut facets = testkit::essential_usd_facets();
        facets.tax = TaxFacet::TaxFree;
        facets.category = cashflow::CategoryFacet::Income;
        let ev = cashflow::CashflowEvent::RecurringIncomeStarted {
            id: RecurringId::new(),
            category: "income".into(),
            member,
            amount_per_period: Currency::<USD>::from_f64(INCOME),
            period: cashflow::Period::Monthly,
            start: at(0).date(),
            end: None,
            facets,
        };
        log.append(cashflow::codec::encode(
            &ev,
            EventId::new(),
            at(0),
            at(0),
            actor,
        ))
        .unwrap();
        Ok(Self {
            catalogue,
            offers,
            tolerance,
            prepared,
            log,
            opening: PortfolioState::new(WEALTH, 0.5),
            scorer,
            housing,
            current,
        })
    }
    pub fn entry_need(&self, o: &opportunities::Offer) -> f64 {
        ESSENTIAL
            + if o.owned {
                o.cost_mid_cad * (0.22 + 0.02 / 12.)
            } else {
                o.cost_mid_cad
            }
    }
    pub fn prefix(&self, returns: &[f64]) -> PortfolioState {
        let select = |_: strategy::conditional_plan::native::HousingDecision<'_>| Ok(Some(0));
        let policy = self
            .prepared
            .policy(at(0))
            .unwrap()
            .with_observed_forecast(false)
            .unwrap()
            .with_housing_selector(&select)
            .unwrap();
        MCRunner::with_strategy_and_portfolio(
            Tape(returns),
            policy,
            (0..returns.len()).map(at).collect(),
            self.opening.clone(),
        )
        .run_path(&self.log, 777)
        .portfolio_state
    }
    pub fn run(
        &self,
        returns: &[f64],
        selector: &HousingSelector<'_>,
    ) -> (Outcome, PortfolioState) {
        self.run_optional(returns, Some(selector))
    }
    pub fn run_optional(
        &self,
        returns: &[f64],
        selector: Option<&HousingSelector<'_>>,
    ) -> (Outcome, PortfolioState) {
        let observed = Mutex::new(None);
        let select = |ctx: strategy::conditional_plan::native::HousingDecision<'_>| {
            if ctx.month == DECISION {
                *observed.lock().unwrap() = Some(ctx.portfolio.clone());
            }
            selector.unwrap()(ctx)
        };
        let mut policy = self
            .prepared
            .policy(at(0))
            .unwrap()
            .with_observed_forecast(false)
            .unwrap();
        if selector.is_some() {
            policy = policy.with_housing_selector(&select).unwrap();
        }
        let runner = MCRunner::with_strategy_and_portfolio(
            Tape(returns),
            policy,
            (0..MONTHS).map(at).collect(),
            self.opening.clone(),
        );
        let result = runner.run_path(&self.log, 777);
        let mut scratch = sim::CompletedPathScratch::new();
        let view = runner.view_for_completed_path(&result, &mut scratch);
        let withdrawals = view.collect_withdrawals_by_month();
        let receipts: Vec<_> = result
            .log
            .iter()
            .filter(|e| e.variant == sim::housing_accounting::VARIANT)
            .map(|e| sim::housing_accounting::decode(e).unwrap())
            .collect();
        assert_eq!(receipts.len(), MONTHS);
        let months: Vec<_> = receipts
            .iter()
            .enumerate()
            .map(|(m, r)| {
                let obs = r.observation.as_ref().unwrap();
                let occupancy = obs.occupancy.as_ref().unwrap();
                let offer = if m < DECISION {
                    &self.current
                } else {
                    &self.offers[occupancy.rung as usize]
                };
                let w = withdrawals[m].as_ref().unwrap();
                Month {
                    month: m,
                    bedrooms: offer.bedrooms,
                    niceness: offer.niceness,
                    owned: occupancy.owned,
                    essential_need: obs.essential_demand_usd,
                    essential_paid: w.essential.to_f64_lossy(),
                    travel_funded: (w.flexible.to_f64_lossy() + w.discretionary.to_f64_lossy())
                        .min(TRAVEL),
                    housing_cash: r.cash_cost_usd,
                    sale_proceeds: r.sale_proceeds_usd,
                    home_value: r.home_value_cad,
                    debt: r.mortgage_balance_cad,
                }
            })
            .collect();
        let periods: Vec<_> = months
            .iter()
            .map(|m| housing::Period {
                month: m.month as u32,
                phase: Some("family".into()),
                home: Some(housing::Home {
                    bedrooms: m.bedrooms,
                    niceness_percentile: m.niceness,
                }),
                funded: m.essential_paid + 0.01 >= m.essential_need * 0.99,
            })
            .collect();
        let h = housing::measure(&self.housing, Some(&periods), MONTHS as u32)
            .unwrap()
            .unwrap();
        let series = vec![funding::Series {
            goal: "travel".into(),
            unit: funding::Unit::RealUsd,
            overlapping_credit: false,
            years: (0..2)
                .map(|y| funding::Year {
                    year: 2026 + y as i32,
                    funded: months[12 * y..12 * (y + 1)]
                        .iter()
                        .map(|m| m.travel_funded)
                        .sum(),
                    planned: 12. * TRAVEL,
                })
                .collect(),
        }];
        let f = funding::measure(
            Some(&series),
            &["travel".into()],
            &BTreeSet::new(),
            &BTreeSet::from(["travel".into()]),
        )
        .unwrap()
        .unwrap();
        let goals = BTreeMap::from([
            (
                "family_housing_quality".into(),
                h["family_housing_quality"].attainment,
            ),
            ("travel".into(), f["travel"].attainment),
        ]);
        let utility = self.scorer.score(&goals, 1.).unwrap().utility;
        (
            Outcome {
                utility,
                essential_failure: months.iter().any(|m| m.essential_paid < m.essential_need),
                goals,
                travel_planned: MONTHS as f64 * TRAVEL,
                terminal_liquid: result.portfolio_state.total_balance(),
                estate_diagnostic_only: result.portfolio_state.net_worth_f64(),
                months,
            },
            observed
                .into_inner()
                .unwrap()
                .unwrap_or_else(|| self.opening.clone()),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn invalid_choice_does_not_advance_native_schedule() {
        let m = Model::new(include_str!("profile.json")).unwrap();
        let schedule = m.prepared.schedule().unwrap();
        let mut state = schedule.initial();
        let initial = state.housing.as_ref().unwrap().index;
        assert!(
            schedule
                .step_accounted_housing_choice(
                    &mut state,
                    0,
                    WEALTH,
                    true,
                    Some(usize::MAX),
                    |e, i| Ok(e.life(i).clone())
                )
                .is_err()
        );
        assert_eq!(state.housing.as_ref().unwrap().index, initial);
        assert!(
            schedule
                .step_accounted_housing_choice(&mut state, 0, WEALTH, true, Some(0), |e, i| Ok(e
                    .life(i)
                    .clone()))
                .is_ok()
        );
    }
}
