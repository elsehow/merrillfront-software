//! The cash calendar includes net deposits. Gross items enter the return,
//! never the cash balance. Tax withheld is an advance against that return.
use super::{
    Ledger, MemberId, Treatment, Wages,
    owners::{Filers, exact},
    rate_of,
};
use books::ledger::{self, Annual, Facts};
use serde::Deserialize;
use tax::engine::account::Retirement;

#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncomeTax {
    /// Payroll contributions and tax already taken from gross wages or
    /// benefits, toward each country. Excludes private deductions and
    /// workplace savings.
    pub withheld: Withheld,
    /// Gross Canadian maternity or parental EI. Already included net in cash.
    #[serde(default)]
    pub parental_ei_cad: f64,
    /// EI-exempt employer supplement. Exclude these dollars from regular wages.
    #[serde(default)]
    pub qualifying_top_up_cad: f64,
    pub cpp_cad: f64,
    pub oas_cad: f64,
    pub social_security_usd: f64,
    /// Fully taxable US governmental pension, before withholding.
    pub governmental_usd: f64,
}

/// What a month's payments had withheld from them, real dollars, toward the
/// US and toward Canada: each of US-dollar and of Canadian-dollar payments.
#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Withheld {
    pub us: Wages,
    pub canada: Wages,
}

impl IncomeTax {
    pub fn valid(&self) -> bool {
        self.withheld.us.valid()
            && self.withheld.canada.valid()
            && [
                self.parental_ei_cad,
                self.qualifying_top_up_cad,
                self.cpp_cad,
                self.oas_cad,
                self.social_security_usd,
                self.governmental_usd,
            ]
            .iter()
            .all(|v| v.is_finite() && *v >= 0.)
    }
}

/// A completed month of the opening calendar year, in chronological order.
/// The opening balance already contains the net deposits. The historical
/// exchange level uses the same units as a simulated monthly observation.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PriorIncome {
    pub level: f64,
    pub wages: [Wages; 2],
    pub income: [IncomeTax; 2],
}

/// What a filer's benefits this tax year come to, as the tax engine reads them.
pub(super) fn retirement(annual: &Annual, person: usize) -> Retirement {
    let [cpp, oas, social_security, governmental] = annual.benefits[person].map(exact);
    Retirement {
        cpp,
        oas,
        social_security,
        governmental,
    }
}

impl Ledger {
    /// Reconcile all income. `governmental` is the owner of every pretax
    /// account, all of which must be fully taxable US governmental plans. The
    /// remaining accounts have no entry. A surviving spouse takes over plan
    /// distributions after the modeled spousal transfer. With `history`,
    /// include gross employment, benefits and advances before a midyear
    /// start: one observation for each elapsed month, including zeros. No
    /// deposits, investment income or trades are inferred from the opening.
    pub(super) fn start_annual(
        &mut self,
        governmental: &[Option<MemberId>],
        history: Option<&[PriorIncome]>,
    ) -> Result<(), String> {
        self.so_far = None;
        let history = match history {
            None => &[],
            Some(history) if history.len() + 1 == self.start.month() as usize => history,
            Some(_) => {
                return Err(
                    "supply each month from January through the month before opening".into(),
                );
            }
        };
        if history.iter().any(|m| {
            let fx = self.usd_per_cad * m.level;
            !fx.is_finite()
                || fx <= 0.
                || !m.wages.iter().all(|w| w.valid())
                || !m.income.iter().all(IncomeTax::valid)
        }) {
            return Err("invalid opening income or exchange level".into());
        }
        let f = &mut self.owners;
        if governmental.len() != self.treatments.len()
            || governmental.iter().zip(&self.treatments).any(|(owner, t)| {
                owner.is_some() != (*t == Treatment::Pretax)
                    || owner.is_some_and(|id| !f.ids.contains(&id))
            })
        {
            return Err(
                "name a filer for every pretax governmental plan and no other account".into(),
            );
        }
        f.plans = governmental
            .iter()
            .map(|id| id.map(|id| f.index(id)))
            .collect();
        for m in history {
            // No simulation turns have run yet. Replay just the tax reports.
            self.record_wages(0, m.level, Some(m.wages));
            self.record_income(m.level, Some(m.income));
        }
        self.estimate = self.assess_open().1;
        Ok(())
    }

    pub(crate) fn record_income(&mut self, level: f64, payments: Option<[IncomeTax; 2]>) {
        self.so_far = None;
        let f = &self.owners;
        let fx = rate_of(self.usd_per_cad * level);
        let payments = payments.expect("missing monthly income facts");
        let mut facts = [Facts::default(); 2];
        for (i, p) in payments.into_iter().enumerate() {
            assert!(
                p.valid()
                    && (f.died.is_none_or(|(id, _)| id != f.ids[i]) || p == IncomeTax::default())
            );
            let nominal = |real: f64| self.nominal(real).max(0) as u64;
            let both = |w: Wages| [w.usd, w.cad].map(nominal);
            facts[i] = Facts {
                withheld: [both(p.withheld.us), both(p.withheld.canada)],
                parental_ei_cad: nominal(p.parental_ei_cad),
                top_up_cad: nominal(p.qualifying_top_up_cad),
                cpp_cad: nominal(p.cpp_cad),
                oas_cad: nominal(p.oas_cad),
                social_security_usd: nominal(p.social_security_usd),
                governmental_usd: nominal(p.governmental_usd),
            };
        }
        let credits = ledger::record_income(&mut self.state.annual, facts, fx)
            .expect("the year's amounts fit");
        for credit in credits {
            self.income_withheld += self.real(credit as i64);
        }
    }
}

impl Filers {
    /// The person each account's pretax withdrawals are the income of, by
    /// account: the account's owner, or the survivor once the owner has died;
    /// none for an account no plan covers.
    pub(super) fn people(&self) -> Vec<Option<usize>> {
        self.plans
            .iter()
            .map(|plan| {
                plan.map(|owner| {
                    if self.died.is_some_and(|(id, _)| id == self.ids[owner]) {
                        1 - owner
                    } else {
                        owner
                    }
                })
            })
            .collect()
    }
}
