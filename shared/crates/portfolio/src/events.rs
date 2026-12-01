//! Event variants for the account + trade event families.
//!
//! - `AccountEvent` — account-level structural events (open, close,
//!   contribute, withdraw, transfer).
//! - `TradeEvent` — buy/sell at the lot level (added in next task).
//!
//! No payload `at` fields where the calendar day is recoverable from the
//! envelope's `occurred_at.date()`; per `docs/conventions/time-types.md`.
//! Domain-meaningful dates (`opened_at`) stay on payloads.

use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, CurrencyFacet, USD};
use domain::id::{AccountId, BrokerageId, LotId, MemberId};
use domain::quantity::{Quantity, Share};
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Date;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Account-level structural events.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum AccountEvent {
    Opened {
        id: AccountId,
        legal_owners: BTreeSet<MemberId>,
        tax_attribution: TaxAttribution,
        account_type: AccountType,
        brokerage: Option<BrokerageId>,
        opened_at: Date,
        /// Settlement/holding currency of this account (ADR 0068). `Usd` (the
        /// numéraire) by default; `#[serde(default)]` so pre-existing serialized
        /// `Opened` events deserialize unchanged. A `Cad` account's market value
        /// is converted to the USD numéraire at read time (see
        /// `PortfolioState::total_balance`). The US lot basis stays
        /// `Currency<USD>` regardless (ADR 0036/0068 §1).
        #[serde(default)]
        currency: CurrencyFacet,
    },
    Closed {
        id: AccountId,
        closed_at: Date,
    },
    Contributed {
        id: AccountId,
        amount: Currency<USD>,
        source: Option<AccountId>,
    },
    Withdrew {
        id: AccountId,
        amount: Currency<USD>,
        target: Option<AccountId>,
    },
    Transferred {
        from: AccountId,
        to: AccountId,
        amount: Currency<USD>,
    },
    /// Legal ownership transfer (e.g. spousal rollover on death, ITA 70(6)):
    /// the account's owner(s) and tax attribution change; lots and cost basis
    /// carry over UNCHANGED (rollover at ACB — no deemed disposition here).
    Retitled {
        account: AccountId,
        to_owners: BTreeSet<MemberId>,
        to_attribution: TaxAttribution,
    },
}

/// Portfolio-level (whole-household) events that aren't scoped to a single
/// account. Currently just the net-worth snapshot recorded by the runner at
/// configured `snapshot_months` (ADR 0061): the per-turn market-return
/// compounding lives only in transient `PortfolioState`, so net worth at a
/// past month is not reconstructable from the contribution/withdrawal/trade
/// log. `BalanceObserved` event-sources it.
///
/// Emitted ONLY at explicitly-configured snapshot months — default-empty
/// config emits nothing, so existing logs/goldens are byte-identical.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PortfolioEvent {
    /// The household portfolio total balance observed at this envelope's
    /// `occurred_at` month. `total` is the post-fold `total_balance()` for
    /// the turn.
    BalanceObserved { total: Currency<USD> },
}

/// Lot-level trade events. `lot_id` is canonical: every Buy creates a new lot
/// (caller chooses the LotId); every Sell references the lot it sold from.
/// Per arch doc § Identity vs state.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TradeEvent {
    Buy {
        account: AccountId,
        symbol: Symbol,
        lot_id: LotId,
        quantity: Quantity<Share>,
        unit_cost: Currency<USD>,
    },
    Sell {
        account: AccountId,
        lot_id: LotId,
        quantity: Quantity<Share>,
        unit_proceeds: Currency<USD>,
    },
    /// Opening valuation and independently recorded/estimated tax costs.
    /// Administrative snapshot: no cash movement and no quantity change.
    OpeningLotBasis {
        account: AccountId,
        lot_id: LotId,
        us_per_unit: Currency<USD>,
        ca_per_unit: Currency<CAD>,
        market_unit_price: Currency<USD>,
        provenance: OpeningBasisProvenance,
    },
    /// Sourced actual acquisition date, separate from an adjusted tax holding
    /// period and from the snapshot timestamp. None explicitly means unknown.
    /// Appended variant: existing binary event discriminants/shapes stay fixed.
    OpeningLotAcquisition {
        account: AccountId,
        lot_id: LotId,
        purchased_at: Option<Date>,
    },
    /// Link a snapshot lot to a reported position, without treating the
    /// snapshot Buy as a historical execution. Appended for binary stability.
    OpeningLotSource {
        account: AccountId,
        lot_id: LotId,
        source: ReportedLotSource,
    },
}

/// Reported references only: no assertion of original purchased quantity,
/// unused replacement capacity, or household transaction-history coverage.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportedLotSource {
    pub positions_sha256: String,
    /// Zero-based security-position row in the source, before zero-value rows
    /// are excluded from the simulated book.
    pub position_row: usize,
    pub originating_transaction_id: Option<String>,
    pub originating_order_id: Option<String>,
}

impl ReportedLotSource {
    pub(crate) fn is_valid(&self) -> bool {
        self.positions_sha256.len() == 64
            && self.positions_sha256.bytes().all(|c| c.is_ascii_hexdigit())
            && [&self.originating_transaction_id, &self.originating_order_id]
                .into_iter()
                .all(|id| id.as_ref().is_none_or(|id| !id.trim().is_empty()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    fn date() -> Date {
        Date::from_ymd(2026, 1, 1).unwrap()
    }

    #[test]
    fn opened_serde_roundtrip() {
        let ev = AccountEvent::Opened {
            id: AccountId::new(),
            legal_owners: BTreeSet::from([MemberId::new()]),
            tax_attribution: TaxAttribution::SoleOwner(MemberId::new()),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: date(),
            currency: CurrencyFacet::Usd,
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: AccountEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn contributed_serde_roundtrip() {
        let ev = AccountEvent::Contributed {
            id: AccountId::new(),
            amount: Currency::new(Decimal::new(1000, 0)),
            source: None,
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: AccountEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn transferred_serde_roundtrip() {
        let ev = AccountEvent::Transferred {
            from: AccountId::new(),
            to: AccountId::new(),
            amount: Currency::new(Decimal::new(500, 0)),
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: AccountEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn retitled_serde_roundtrip() {
        let bob = MemberId::new();
        let ev = AccountEvent::Retitled {
            account: AccountId::new(),
            to_owners: BTreeSet::from([bob]),
            to_attribution: TaxAttribution::SoleOwner(bob),
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: AccountEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn balance_observed_serde_roundtrip() {
        let ev = PortfolioEvent::BalanceObserved {
            total: Currency::new(Decimal::new(12_345_678, 2)),
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: PortfolioEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn buy_serde_roundtrip() {
        let ev = TradeEvent::Buy {
            account: AccountId::new(),
            symbol: Symbol::new("VTI"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::new(100, 0)),
            unit_cost: Currency::new(Decimal::new(25000, 2)),
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: TradeEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn sell_serde_roundtrip() {
        let ev = TradeEvent::Sell {
            account: AccountId::new(),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::new(50, 0)),
            unit_proceeds: Currency::new(Decimal::new(30000, 2)),
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: TradeEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn opening_purchase_date_roundtrips() {
        let ev = TradeEvent::OpeningLotAcquisition {
            account: AccountId::new(),
            lot_id: LotId::new(),
            purchased_at: Some(date()),
        };
        let value = serde_json::to_value(&ev).unwrap();
        assert_eq!(
            serde_json::from_value::<TradeEvent>(value.clone()).unwrap(),
            ev
        );
    }
}

/// Source and assumption record for an opening cost/valuation snapshot.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub struct OpeningBasisProvenance(pub String);
