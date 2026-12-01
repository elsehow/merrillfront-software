//! Source linkage for broker cash kept separately from its securities account.
//! A balance report is not historical currency-cost or settlement evidence.
use domain::{
    currency::{CAD, Currency, USD},
    id::{AccountId, EventId, MemberId},
    time::{Date, Timestamp},
};
use events::{Actor, EventEnvelope, EventLog};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

pub const VARIANT: &str = "BrokerCash::Opening";

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Opening {
    pub investment_account: AccountId,
    pub cash_account: AccountId,
    pub owner: MemberId,
    pub positions_sha256: String,
    pub reported_at: Date,
    pub opening_at: Date,
    pub units: Currency<USD>,
    #[serde(default)]
    pub cad: Option<CadOpening>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CadOpening {
    pub account: AccountId,
    pub units: Currency<CAD>,
}
impl Opening {
    pub fn encode(&self, id: EventId, actor: Actor) -> EventEnvelope {
        let at = Timestamp::from_date(self.opening_at);
        events::encode_payload(self, VARIANT.into(), 2, id, at, at, actor)
    }
    pub fn decode(env: &EventEnvelope) -> Result<Self, events::CodecError> {
        if env.schema_version == 1 {
            let prior: UsdOpening = events::decode_payload(env, VARIANT, 1)?;
            Ok(Self {
                investment_account: prior.investment_account,
                cash_account: prior.cash_account,
                owner: prior.owner,
                positions_sha256: prior.positions_sha256,
                reported_at: prior.reported_at,
                opening_at: prior.opening_at,
                units: prior.units,
                cad: None,
            })
        } else {
            events::decode_payload(env, VARIANT, 2)
        }
    }
}

/// Persisted USD-only receipt. Binary events require an explicit version;
/// serde defaults alone cannot extend their positional encoding.
#[derive(Serialize, Deserialize)]
struct UsdOpening {
    investment_account: AccountId,
    cash_account: AccountId,
    owner: MemberId,
    positions_sha256: String,
    reported_at: Date,
    opening_at: Date,
    units: Currency<USD>,
}

/// Validate source identities without claiming that the report includes every
/// transaction since its date, or supplies the owner's currency tax cost.
pub fn openings(log: &EventLog) -> Result<Vec<Opening>, &'static str> {
    let mut investments = BTreeSet::new();
    let mut cash = BTreeSet::new();
    let mut result = Vec::new();
    for env in log.iter().filter(|e| e.variant == VARIANT) {
        let entry = Opening::decode(env).map_err(|_| "invalid broker cash source receipt")?;
        if entry.investment_account == entry.cash_account
            || !investments.insert(entry.investment_account)
            || !cash.insert(entry.cash_account)
            || entry.reported_at > entry.opening_at
            || entry.opening_at != env.occurred_at.date()
            || entry.units.amount() < rust_decimal::Decimal::ZERO
            || entry.positions_sha256.len() != 64
            || !entry
                .positions_sha256
                .bytes()
                .all(|c| c.is_ascii_hexdigit())
        {
            return Err("invalid or duplicate broker cash source binding");
        }
        if let Some(cad) = &entry.cad {
            if cad.account == entry.investment_account
                || !cash.insert(cad.account)
                || cad.units.amount() <= rust_decimal::Decimal::ZERO
            {
                return Err("invalid or duplicate CAD broker cash source binding");
            }
        }
        result.push(entry);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn usd_v1_and_mixed_v2_receipts_round_trip() {
        let day = Date::from_ymd(2026, 10, 2).unwrap();
        let at = Timestamp::from_date(day);
        let actor = || Actor::System(events::SystemActor::InitialPlanIngest);
        let prior = UsdOpening {
            investment_account: AccountId::new(),
            cash_account: AccountId::new(),
            owner: MemberId::new(),
            positions_sha256: "a".repeat(64),
            reported_at: day,
            opening_at: day,
            units: Currency::from_f64(2000.),
        };
        let env =
            events::encode_payload(&prior, VARIANT.into(), 1, EventId::new(), at, at, actor());
        let mut current = Opening::decode(&env).unwrap();
        assert_eq!(current.units, prior.units);
        assert_eq!(current.cash_account, prior.cash_account);
        assert!(current.cad.is_none());
        assert_eq!(
            Opening::decode(&current.encode(EventId::new(), actor())).unwrap(),
            current
        );
        current.cad = Some(CadOpening {
            account: AccountId::new(),
            units: Currency::from_f64(100.),
        });
        assert_eq!(
            Opening::decode(&current.encode(EventId::new(), actor())).unwrap(),
            current
        );
    }
}
