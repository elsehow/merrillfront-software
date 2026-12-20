//! Record gross pay separately from spendable income. Each currency is
//! translated at the start of the month when the person earns it.
use super::{
    Ledger,
    owners::{Filers, exact},
    rate_of,
};
use crate::portfolio_state::proved::to_cents;
use books::ledger::{self, Pay};
use books::year::{prorate, to_cad};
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
        self.owners
            .as_ref()
            .ok_or("monthly wages require named filers")?;
        if self.state.who.last_closed.is_some()
            || self.state.who.tax_month != 0
            || self.state.pay.on
        {
            return Err("select monthly wages once at opening".into());
        }
        self.state.pay = Pay {
            on: true,
            total: [[0; 2]; 2],
        };
        Ok(())
    }

    pub(crate) fn record_wages(&mut self, month: usize, level: f64, pay: Option<[Wages; 2]>) {
        let Some(f) = self.owners.as_deref().filter(|_| self.state.pay.on) else {
            assert!(pay.is_none(), "select monthly wages at opening");
            return;
        };
        let pay = pay.expect("missing wages for this month");
        let fx = self.usd_per_cad * level;
        assert!(fx.is_finite() && fx > 0.);
        let fx = rate_of(fx);
        assert!(fx > 0);
        assert_eq!(month, self.state.who.last_closed.map_or(0, |last| last + 1));
        let mut cents = [[0; 2]; 2];
        for (i, wage) in pay.into_iter().enumerate() {
            assert!(wage.valid(), "invalid monthly gross pay");
            assert!(
                f.died.is_none_or(|(id, _)| id != f.ids[i]) || wage == Wages::default(),
                "wages after death"
            );
            cents[i] = [to_cents(wage.usd), to_cents(wage.cad)];
        }
        ledger::record_pay(&mut self.state.pay, cents, fx).expect("the year's pay fits");
    }
}

impl Filers {
    /// A filer's US and Canadian wages for the tax return, in exact dollars.
    /// `fx` is the exchange rate over `RATE`.
    pub(super) fn tax_wages(
        &self,
        monthly: &Pay,
        i: usize,
        working: bool,
        died: Option<Date>,
        fx: u64,
    ) -> (Decimal, Decimal) {
        if monthly.on {
            return (exact(monthly.total[i][0]), exact(monthly.total[i][1]));
        }
        let mut wage = if working { self.wages[i] } else { 0 };
        if let Some(date) = died.filter(|_| self.individual_positions) {
            wage = prorate(wage, date.month()).expect("a year's wage fits");
        }
        (
            exact(wage),
            exact(to_cad(wage, fx).expect("a year's wage fits")),
        )
    }
}
