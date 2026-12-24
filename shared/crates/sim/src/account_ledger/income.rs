//! The cash calendar includes net deposits. Gross items enter the return,
//! never the cash balance. Tax withheld is an advance against that return.
use super::{Ledger, MemberId, Treatment, Wages};
use books::ledger::Facts;
use serde::Deserialize;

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

impl Ledger {
    /// Name the owner of every pretax account, all of which must be fully
    /// taxable US governmental plans. The remaining accounts have no entry. A
    /// surviving spouse takes over plan distributions after the modeled
    /// spousal transfer.
    pub(super) fn own_plans(&mut self, governmental: &[Option<MemberId>]) -> Result<(), String> {
        let f = &self.owners;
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
        self.terms.plans = governmental
            .iter()
            .map(|id| id.map(|id| f.index(id)))
            .collect();
        Ok(())
    }

    /// The month's income facts of each owner, in nominal cents.
    pub(super) fn facts(&self, payments: Option<[IncomeTax; 2]>) -> [Facts; 2] {
        let payments = payments.expect("missing monthly income facts");
        let mut facts = [Facts::default(); 2];
        for (i, p) in payments.into_iter().enumerate() {
            assert!(
                p.valid() && (self.ledger.state.who.died[i].is_none() || p == IncomeTax::default())
            );
            let both = |w: Wages| [w.usd, w.cad].map(|real| self.cents(real));
            facts[i] = Facts {
                withheld: [both(p.withheld.us), both(p.withheld.canada)],
                parental_ei_cad: self.cents(p.parental_ei_cad),
                top_up_cad: self.cents(p.qualifying_top_up_cad),
                cpp_cad: self.cents(p.cpp_cad),
                oas_cad: self.cents(p.oas_cad),
                social_security_usd: self.cents(p.social_security_usd),
                governmental_usd: self.cents(p.governmental_usd),
            };
        }
        facts
    }
}
