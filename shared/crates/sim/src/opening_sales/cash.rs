//! Opening funding identity and conservation, separate from securities lots.
use cashflow::accounting::AccountingValuation;
use domain::{
    currency::{Currency, USD},
    id::{AccountId, EventId, MemberId},
    time::Timestamp,
};
use events::{Actor, EventEnvelope};
use serde::{Deserialize, Serialize};

pub(crate) const VARIANT: &str = "OpeningExecution::CashFunding";

/// Cash belongs to the declared physical brokerage account but is represented
/// as a distinct native currency account. This records funding, not a new cash
/// endowment. A candidate's commission is part of the trades it is paid on, so
/// it is inside `sale_proceeds` and `purchases`; `fees` stays zero for the
/// opening-trade candidates executed now.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FundingReceipt {
    pub investment_account: AccountId,
    pub cash_account: AccountId,
    pub owner: MemberId,
    pub opening: Currency<USD>,
    pub sale_proceeds: Currency<USD>,
    pub purchases: Currency<USD>,
    pub fees: Currency<USD>,
    pub closing: Currency<USD>,
    pub minimum_reserve: Currency<USD>,
    pub valuation: AccountingValuation,
}
impl FundingReceipt {
    pub fn validate(&self) -> Result<(), &'static str> {
        use rust_decimal::Decimal;
        if self.investment_account == self.cash_account
            || self.valuation.usd_price_level() != Decimal::ONE
            || [
                self.opening,
                self.sale_proceeds,
                self.purchases,
                self.fees,
                self.closing,
                self.minimum_reserve,
            ]
            .iter()
            .any(|a| a.amount() < Decimal::ZERO)
        {
            return Err("invalid opening cash funding identity or units");
        }
        let closing = self
            .opening
            .amount()
            .checked_add(self.sale_proceeds.amount())
            .and_then(|a| a.checked_sub(self.purchases.amount()))
            .and_then(|a| a.checked_sub(self.fees.amount()))
            .ok_or("opening cash funding overflow")?;
        if closing != self.closing.amount() || self.closing < self.minimum_reserve {
            return Err("opening cash funding does not conserve the required reserve");
        }
        Ok(())
    }
    pub fn encode(&self, id: EventId, at: Timestamp, actor: Actor) -> EventEnvelope {
        events::encode_payload(self, VARIANT.into(), 1, id, at, at, actor)
    }
    pub fn decode(env: &EventEnvelope) -> Result<Self, events::CodecError> {
        events::decode_payload(env, VARIANT, 1)
    }
}
