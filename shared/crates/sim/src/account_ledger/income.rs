//! The cash calendar includes net deposits. Gross items enter the return,
//! never the cash balance. Tax withheld is an advance against that return.
use super::{
    Ledger, MemberId, Treatment, Wages,
    owners::{Filers, exact},
    rate_of,
};
use crate::portfolio_state::proved::to_cents;
use books::year::{accrue, credit, to_usd};
use serde::Deserialize;
use tax::engine::account::Retirement;

#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncomeTax {
    /// Canadian payroll contributions and tax already taken from gross
    /// wages or benefits. Excludes private deductions and workplace savings.
    pub withheld: Wages,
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

impl IncomeTax {
    pub fn valid(&self) -> bool {
        self.withheld.valid()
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

#[derive(Clone, Debug)]
pub(super) struct Year {
    plans: Vec<Option<usize>>,
    /// Each filer's benefits this tax year, real US cents: CPP, OAS, Social
    /// Security, governmental plan.
    benefits: [[u64; 4]; 2],
    /// Each filer's parental EI and qualifying top-up, real US cents.
    pub(super) leave: [[u64; 2]; 2],
    /// The year's withholding, real US cents.
    pub(super) withheld: u64,
}

impl Year {
    pub(super) fn retirement(&self, person: usize) -> Retirement {
        let [cpp, oas, social_security, governmental] = self.benefits[person].map(exact);
        Retirement {
            cpp,
            oas,
            social_security,
            governmental,
        }
    }

    pub(super) fn reset(&mut self) {
        self.benefits = [[0; 4]; 2];
        self.leave = [[0; 2]; 2];
        self.withheld = 0;
    }
}

impl Ledger {
    /// Reconcile all income. Supply the owner of every pretax account,
    /// all of which must be fully taxable US governmental plans. The
    /// remaining accounts have no entry. A surviving spouse takes over
    /// plan distributions after the modeled spousal transfer.
    pub fn use_annual_tax(&mut self, governmental: &[Option<MemberId>]) -> Result<(), String> {
        self.start_annual(governmental, &[])
    }

    /// Include gross employment, benefits and advances before a midyear
    /// start. Require one observation for each elapsed month, including zeros.
    /// No deposits, investment income or trades are inferred from the opening.
    pub fn use_annual_tax_with_history(
        &mut self,
        governmental: &[Option<MemberId>],
        history: &[PriorIncome],
    ) -> Result<(), String> {
        if history.len() + 1 != self.start.month() as usize {
            return Err("supply each month from January through the month before opening".into());
        }
        self.start_annual(governmental, history)
    }

    fn start_annual(
        &mut self,
        governmental: &[Option<MemberId>],
        history: &[PriorIncome],
    ) -> Result<(), String> {
        if history.iter().any(|m| {
            let fx = self.usd_per_cad * m.level;
            !fx.is_finite()
                || fx <= 0.
                || !m.wages.iter().all(|w| w.valid())
                || !m.income.iter().all(IncomeTax::valid)
        }) {
            return Err("invalid opening income or exchange level".into());
        }
        let f = self
            .owners
            .as_deref_mut()
            .ok_or("annual tax requires named filers")?;
        if f.monthly.is_none()
            || f.income.is_some()
            || f.last_closed.is_some()
            || self.state.who.tax_month != 0
        {
            return Err("select annual tax once at opening after monthly wages".into());
        }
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
        f.income = Some(Year {
            plans: governmental
                .iter()
                .map(|id| id.map(|id| f.index(id)))
                .collect(),
            benefits: [[0; 4]; 2],
            leave: [[0; 2]; 2],
            withheld: 0,
        });
        for m in history {
            // No simulation turns have run yet. Replay just the tax reports.
            self.record_wages(0, m.level, Some(m.wages));
            self.record_income(m.level, Some(m.income));
        }
        Ok(())
    }

    pub(crate) fn record_income(&mut self, level: f64, payments: Option<[IncomeTax; 2]>) {
        let Some(f) = self.owners.as_deref_mut().filter(|f| f.income.is_some()) else {
            assert!(payments.is_none(), "select annual tax at opening");
            return;
        };
        let year = f.income.as_mut().unwrap();
        let fx = rate_of(self.usd_per_cad * level);
        let fits = "the year's amounts fit";
        for (i, p) in payments
            .expect("missing monthly income facts")
            .into_iter()
            .enumerate()
        {
            assert!(
                p.valid()
                    && (f.died.is_none_or(|(id, _)| id != f.ids[i]) || p == IncomeTax::default())
            );
            let credit =
                credit(to_cents(p.withheld.usd), to_cents(p.withheld.cad), fx).expect(fits);
            self.income_withheld += credit as f64 / 100.;
            accrue(&mut year.withheld, credit).expect(fits);
            let leave = [p.parental_ei_cad, p.qualifying_top_up_cad];
            for (total, amount) in year.leave[i].iter_mut().zip(leave) {
                accrue(total, to_usd(to_cents(amount), fx).expect(fits)).expect(fits);
            }
            let benefits = [
                to_usd(to_cents(p.cpp_cad), fx).expect(fits),
                to_usd(to_cents(p.oas_cad), fx).expect(fits),
                to_cents(p.social_security_usd),
                to_cents(p.governmental_usd),
            ];
            for (total, amount) in year.benefits[i].iter_mut().zip(benefits) {
                accrue(total, amount).expect(fits);
            }
        }
    }
}

impl Filers {
    /// Record a pretax withdrawal, in real US cents.
    pub(super) fn record_distribution(&mut self, account: usize, gross: u64, withheld: u64) {
        if let Some(year) = &mut self.income {
            let owner = year.plans[account].unwrap();
            let person = if self.died.is_some_and(|(id, _)| id == self.ids[owner]) {
                1 - owner
            } else {
                owner
            };
            accrue(&mut year.benefits[person][3], gross).expect("the year's amounts fit");
            accrue(&mut year.withheld, withheld).expect("the year's amounts fit");
        }
    }
}
