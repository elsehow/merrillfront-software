//! `build_account_event` / `build_trade_event` — test ergonomics helpers,
//! mirror `plan::build_event`.
//!
//! Production code calls `codec::account::encode` / `codec::trade::encode`
//! directly. `recorded_at` defaults to `occurred_at`; bi-temporal-divergence
//! tests use the codec `encode` fns directly.

use crate::codec;
use crate::events::{AccountEvent, TradeEvent};
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

pub fn build_account_event(
    event: &AccountEvent,
    id: EventId,
    occurred_at: Timestamp,
    actor: Actor,
) -> EventEnvelope {
    codec::account::encode(event, id, occurred_at, occurred_at, actor)
}

pub fn build_trade_event(
    event: &TradeEvent,
    id: EventId,
    occurred_at: Timestamp,
    actor: Actor,
) -> EventEnvelope {
    codec::trade::encode(event, id, occurred_at, occurred_at, actor)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::events::{AccountEvent, TradeEvent};
    use domain::account_type::AccountType;
    use domain::currency::Currency;
    use domain::id::{AccountId, LotId, MemberId};
    use domain::quantity::Quantity;
    use domain::symbol::Symbol;
    use domain::tax_attribution::TaxAttribution;
    use domain::time::Date;
    use events::SystemActor;
    use rust_decimal::Decimal;
    use std::collections::BTreeSet;

    #[test]
    fn build_account_event_sets_recorded_to_occurred() {
        let occ = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let env = build_account_event(
            &AccountEvent::Opened {
                id: AccountId::new(),
                legal_owners: BTreeSet::from([MemberId::new()]),
                tax_attribution: TaxAttribution::SoleOwner(MemberId::new()),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
                currency: domain::currency::CurrencyFacet::Usd,
            },
            EventId::new(),
            occ,
            Actor::System(SystemActor::InitialPlanIngest),
        );
        assert_eq!(env.recorded_at, occ);
        assert_eq!(env.occurred_at, occ);
    }

    #[test]
    fn build_trade_event_sets_recorded_to_occurred() {
        let occ = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let env = build_trade_event(
            &TradeEvent::Buy {
                account: AccountId::new(),
                symbol: Symbol::new("VTI"),
                lot_id: LotId::new(),
                quantity: Quantity::new(Decimal::new(100, 0)),
                unit_cost: Currency::new(Decimal::new(25000, 2)),
                ca_cost: Currency::new(Decimal::new(3_424_658, 2)),
            },
            EventId::new(),
            occ,
            Actor::System(SystemActor::InitialPlanIngest),
        );
        assert_eq!(env.recorded_at, occ);
        assert_eq!(env.occurred_at, occ);
    }
}
