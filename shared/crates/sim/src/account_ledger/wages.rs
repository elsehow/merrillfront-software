//! Record gross pay separately from spendable income. Each currency is
//! translated at the start of the month when the person earns it.
use super::{Ledger, rate_of};
use crate::portfolio_state::proved::to_cents;
use books::ledger::{self, Pay};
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
    /// Take actual gross pay in filer order, every month including zeros.
    pub(super) fn start_monthly_wages(&mut self) {
        self.state.pay = Pay {
            on: true,
            total: [[0; 2]; 2],
        };
    }

    pub(crate) fn record_wages(&mut self, month: usize, level: f64, pay: Option<[Wages; 2]>) {
        let f = &self.owners;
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
