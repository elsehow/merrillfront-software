//! Observed housing budgets for the conditional controller. All projected loan
//! cash uses sim's funded book. A future projection is only a decision forecast;
//! only the current quote may be committed against the native account ledger.
use super::{Forecast, PolicyError, housing::Engine, native::NativeHousingSpec};
use domain::time::{Date, Timestamp};
use sim::housing_accounting::{Book, HousingObservation, Month, Occupancy, World};
use std::collections::BTreeMap;

pub struct Context<'a> {
    pub inputs: &'a NativeHousingSpec,
    pub engine: &'a Engine,
    pub opening: &'a Book,
    pub forecast: &'a Forecast,
    pub expenses: &'a BTreeMap<String, Vec<f64>>,
    pub month: usize,
    pub start: Timestamp,
    pub world: World,
    pub prices: Option<&'a sim::currency_accounting::OccurrencePrices>,
}

pub struct Projection {
    pub forecast: Forecast,
    pub current: Month,
}

impl Context<'_> {
    pub fn project(&self, index: usize) -> Result<Projection, PolicyError> {
        let n = self.forecast.income.len();
        if self.month >= n || self.expenses.values().any(|a| a.len() != n) {
            return Err(PolicyError("invalid native housing forecast horizon"));
        }
        let mut forecast = self.forecast.clone();
        // Remove only the discrete controller's rental premiums. Other flex
        // goals, including the current home before its first move, remain.
        for phase in &self.inputs.phases {
            let prefix = format!("housing_{}_flex_rent_r", phase.id);
            for (name, values) in self.expenses.iter().filter(|(s, _)| s.starts_with(&prefix)) {
                if name
                    .strip_prefix(&prefix)
                    .and_then(|s| s.parse::<usize>().ok())
                    .is_none()
                {
                    return Err(PolicyError("invalid native housing premium identity"));
                }
                for (m, value) in values.iter().enumerate().skip(self.month) {
                    if forecast.flexible[m] + 0.01 < *value {
                        return Err(PolicyError(
                            "housing premiums exceed observed flexible budget",
                        ));
                    }
                    forecast.flexible[m] = (forecast.flexible[m] - value).max(0.);
                }
            }
        }
        let mut book = self.opening.clone();
        let mut current = None;
        for m in self.month..n {
            let active = self.engine.choice_at(index, m);
            let mut selected = None;
            let mut occupancy = None;
            if let Some((phase, rung, choice)) = active {
                let floor_name = format!("housing_{}", phase.id);
                let floor = self
                    .expenses
                    .get(&floor_name)
                    .ok_or(PolicyError("missing native housing rent floor"))?[m];
                if forecast.essential[m] + 0.01 < floor {
                    return Err(PolicyError("rent floor exceeds observed essential budget"));
                }
                forecast.essential[m] = (forecast.essential[m] - floor).max(0.);
                if choice.purchase.is_some() {
                    let home = self
                        .inputs
                        .contracts
                        .get(&format!("{}:r{rung}", phase.id))
                        .ok_or(PolicyError("missing native housing contract"))?;
                    let service = home
                        .comparable_rent_cad
                        .ok_or(PolicyError("comparable rent for owned home is unresolved"))?;
                    let offset = self.start.month() as usize - 1 + m;
                    let date = Date::from_ymd(
                        self.start.year() + (offset / 12) as i32,
                        (offset % 12 + 1) as u32,
                        1,
                    )
                    .unwrap();
                    selected = Some(home.purchase.accounting_choice(date, service));
                } else {
                    let mut rent = floor;
                    for tier in 1..=rung {
                        let name = format!("housing_{}_flex_rent_r{tier}", phase.id);
                        rent += self
                            .expenses
                            .get(&name)
                            .ok_or(PolicyError("missing native housing rental premium"))?[m];
                    }
                    forecast.essential[m] += rent;
                }
                occupancy = Some(Occupancy {
                    phase: phase.id.clone(),
                    rung: u8::try_from(rung).map_err(|_| PolicyError("too many housing grades"))?,
                    owned: choice.purchase.is_some(),
                });
            }
            // Future housing returns are not sampled knowledge. Keep the last
            // observed price/FX/rate, while preserving the actual loan renewal
            // contract and all unpaid bills in the projected book.
            let world = World {
                house_return: if m == self.month {
                    self.world.house_return
                } else {
                    0.
                },
                ..self.world
            };
            let quote = if let Some(prices) = self.prices {
                let month = cashflow::YearMonth::from_date(self.start.date()).add_months(m);
                let opening = *prices
                    .get(&month)
                    .ok_or(PolicyError("missing housing occurrence price"))?;
                let closing = *prices
                    .get(&month.add_months(1))
                    .ok_or(PolicyError("missing housing closing price"))?;
                book.prepare_nominal(
                    m,
                    world,
                    selected,
                    sim::housing_accounting::HousingValuation::from_cashflows(opening, closing),
                )
            } else {
                book.prepare(m, world, selected)
            };
            let due = quote.cash_due_usd();
            forecast.essential[m] += due;
            forecast.income[m] += quote.sale_proceeds_usd();
            let quote = quote.with_observation(HousingObservation {
                essential_demand_usd: forecast.essential[m],
                flexible_demand_usd: Some(forecast.flexible[m]),
                occupancy,
            });
            if m == self.month {
                current = Some(quote.clone());
            }
            // Expected full funding is an assumption for the decision forecast,
            // not evidence of actual funding. The real fold settles only cash
            // that survives the native account/tax sequencing step.
            book = quote.settle(due).0;
        }
        Ok(Projection {
            forecast,
            current: current.unwrap(),
        })
    }
}
