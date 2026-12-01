//! Persistence of actual loan state, without re-amortizing or replaying a
//! scheduled payment as though it had been funded.
use super::*;
use serde::{Deserialize, Serialize};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Contract {
    principal: Currency<CAD>,
    amortization_months: u32,
    term_months: u32,
    convention: RateConvention,
    origination: Date,
}
impl TryFrom<Contract> for Mortgage {
    type Error = &'static str;
    fn try_from(c: Contract) -> Result<Self, Self::Error> {
        if c.amortization_months == 0 || c.term_months == 0 {
            return Err("archived mortgage needs positive amortization and term");
        }
        Ok(Self::new(
            c.principal,
            c.amortization_months,
            c.term_months,
            c.convention,
            c.origination,
        ))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Housing {
    value: f64,
    owned: bool,
    contract: Mortgage,
    balance: f64,
    monthly_rate: f64,
    payment: f64,
    elapsed: u32,
}
impl Housing {
    pub(crate) fn capture(ledger: &HousingLedger) -> Self {
        let loan = &ledger.mortgage;
        Self {
            value: ledger.value,
            owned: ledger.owned,
            contract: loan.contract.clone(),
            balance: loan.balance,
            monthly_rate: loan.monthly_rate,
            payment: loan.payment,
            elapsed: loan.elapsed,
        }
    }

    pub(crate) fn restore(
        &self,
        contract: &Mortgage,
        elapsed: usize,
    ) -> Result<HousingLedger, &'static str> {
        if self.contract != *contract
            || self.elapsed as usize != elapsed
            || self.contract.principal.amount() < Decimal::ZERO
            || [self.value, self.balance, self.payment]
                .iter()
                .any(|v| !v.is_finite() || *v < 0.)
            || !self.monthly_rate.is_finite()
            || self.monthly_rate <= -1.
            || (!self.owned && self.value != 0.)
        {
            return Err("invalid archived housing loan state");
        }
        let mortgage = MortgageLedger {
            contract: self.contract.clone(),
            balance: self.balance,
            monthly_rate: self.monthly_rate,
            payment: self.payment,
            elapsed: self.elapsed,
        };
        if !mortgage.payment_due().is_finite() {
            return Err("archived loan payoff overflows");
        }
        Ok(HousingLedger {
            value: self.value,
            owned: self.owned,
            mortgage,
        })
    }
}
