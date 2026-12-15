//! Record gross pay separately from spendable income. Each currency is
//! translated at the start of the month when the person earns it.
use super::{Ledger, owners::Filers};
use domain::time::Date;
use rust_decimal::Decimal;
use serde::Deserialize;

/// Monthly real gross wages. The two fields are separate payments, not
/// translations of the same payment. A month off work has two zeros.
#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Wages {
    pub usd: f64,
    pub cad: f64,
}

impl Wages {
    pub fn valid(self) -> bool {
        [self.usd, self.cad]
            .iter()
            .all(|v| v.is_finite() && *v >= 0.)
    }

    /// Retain the fraction of this month's pay earned after a work interruption.
    pub fn earned(self, fraction: f64) -> Self {
        assert!((0. ..=1.).contains(&fraction));
        Self {
            usd: self.usd * fraction,
            cad: self.cad * fraction,
        }
    }
}

impl Ledger {
    /// Select actual gross pay in filer order before the first turn. Supply
    /// every month, including zeros. The opening annual wages then play no role.
    pub fn use_monthly_wages(&mut self) -> Result<(), String> {
        let f = self
            .owners
            .as_mut()
            .ok_or("monthly wages require named filers")?;
        if f.last_closed.is_some() || self.tax_month != 0 || f.monthly.is_some() {
            return Err("select monthly wages once at opening".into());
        }
        f.monthly = Some([Wages::default(); 2]);
        Ok(())
    }

    pub(crate) fn record_wages(&mut self, month: usize, level: f64, pay: Option<[Wages; 2]>) {
        let Some(f) = self.owners.as_deref_mut().filter(|f| f.monthly.is_some()) else {
            assert!(pay.is_none(), "select monthly wages at opening");
            return;
        };
        let pay = pay.expect("missing wages for this month");
        let fx = self.usd_per_cad * level;
        assert!(fx.is_finite() && fx > 0.);
        assert_eq!(month, f.last_closed.map_or(0, |last| last + 1));
        for (i, (total, wage)) in f.monthly.as_mut().unwrap().iter_mut().zip(pay).enumerate() {
            assert!(wage.valid(), "invalid monthly gross pay");
            assert!(
                f.died.is_none_or(|(id, _)| id != f.ids[i]) || wage == Wages::default(),
                "wages after death"
            );
            total.usd += wage.usd + wage.cad * fx;
            total.cad += wage.cad + wage.usd / fx;
        }
    }
}

impl Filers {
    pub(super) fn tax_wages(
        &self,
        i: usize,
        working: bool,
        died: Option<Date>,
        fx: Decimal,
    ) -> (Decimal, Decimal) {
        use super::owners::decimal;
        if let Some(pay) = self.monthly {
            let w = pay[i];
            return (decimal(w.usd), decimal(w.cad));
        }
        let mut wage = if working { self.wages_usd[i] } else { 0. };
        if let Some(date) = died.filter(|_| self.individual_positions) {
            wage *= f64::from(date.month()) / 12.;
        }
        let usd = decimal(wage);
        (usd, usd / fx)
    }
}
