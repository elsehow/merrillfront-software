//! The cash calendar includes net deposits. Gross items enter the return,
//! never the cash balance. Tax withheld is an advance against that return.
use super::{
    Ledger, MemberId, Treatment, Wages,
    owners::{Filers, decimal},
};
use serde::Deserialize;
use tax::engine::account::Retirement;

#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncomeTax {
    /// Canadian payroll contributions and tax already taken from gross
    /// wages or benefits. Excludes private deductions and workplace savings.
    pub withheld: Wages,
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
                self.cpp_cad,
                self.oas_cad,
                self.social_security_usd,
                self.governmental_usd,
            ]
            .iter()
            .all(|v| v.is_finite() && *v >= 0.)
    }
}

#[derive(Clone, Debug)]
pub(super) struct Year {
    plans: Vec<Option<usize>>,
    benefits: [[f64; 4]; 2],
    pub(super) withheld: f64,
}

impl Year {
    pub(super) fn retirement(&self, person: usize) -> Retirement {
        let [cpp, oas, social_security, governmental] = self.benefits[person].map(decimal);
        Retirement {
            cpp,
            oas,
            social_security,
            governmental,
        }
    }

    pub(super) fn reset(&mut self) {
        self.benefits = [[0.; 4]; 2];
        self.withheld = 0.;
    }
}

impl Ledger {
    /// Reconcile all income. Supply the owner of every pretax account,
    /// all of which must be fully taxable US governmental plans. The
    /// remaining accounts have no entry. A surviving spouse takes over
    /// plan distributions after the modeled spousal transfer.
    pub fn use_annual_tax(&mut self, governmental: &[Option<MemberId>]) -> Result<(), String> {
        let f = self
            .owners
            .as_deref_mut()
            .ok_or("annual tax requires named filers")?;
        if f.monthly.is_none()
            || f.income.is_some()
            || f.last_closed.is_some()
            || self.tax_month != 0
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
            benefits: [[0.; 4]; 2],
            withheld: 0.,
        });
        Ok(())
    }

    pub(crate) fn record_income(&mut self, level: f64, payments: Option<[IncomeTax; 2]>) {
        let Some(f) = self.owners.as_deref_mut().filter(|f| f.income.is_some()) else {
            assert!(payments.is_none(), "select annual tax at opening");
            return;
        };
        let year = f.income.as_mut().unwrap();
        let fx = self.usd_per_cad * level;
        for (i, p) in payments
            .expect("missing monthly income facts")
            .into_iter()
            .enumerate()
        {
            assert!(
                p.valid()
                    && (f.died.is_none_or(|(id, _)| id != f.ids[i]) || p == IncomeTax::default())
            );
            let credit = p.withheld.usd + p.withheld.cad * fx;
            self.income_withheld += credit;
            year.withheld += credit;
            for (total, amount) in year.benefits[i].iter_mut().zip([
                p.cpp_cad * fx,
                p.oas_cad * fx,
                p.social_security_usd,
                p.governmental_usd,
            ]) {
                *total += amount;
            }
        }
    }
}

impl Filers {
    pub(super) fn record_distribution(&mut self, account: usize, gross: f64, withheld: f64) {
        if let Some(year) = &mut self.income {
            let owner = year.plans[account].unwrap();
            let person = if self.died.is_some_and(|(id, _)| id == self.ids[owner]) {
                1 - owner
            } else {
                owner
            };
            year.benefits[person][3] += gross;
            year.withheld += withheld;
        }
    }
}
