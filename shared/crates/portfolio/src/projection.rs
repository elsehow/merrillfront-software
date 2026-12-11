//! Projections from event log to portfolio state.
//!
//! - `AccountProjection` → `BTreeMap<AccountId, Account>` (account
//!   structural state only — opened, closed, owners, tax attribution).
//! - `HoldingsProjection` → `Holdings` (per-account balance + lots; added
//!   in next task).
//!
//! Cross-family decoding per `crates/plan/src/projection.rs` doc: each
//! projection's `apply` ignores envelopes whose variant doesn't match its
//! family.

use crate::codec;
use crate::error::ProjectionError;
use crate::events::{AccountEvent, TradeEvent};
use crate::state::{Account, AccountHoldings, Holdings, Lot, LotBasis};
use domain::currency::Currency;
use domain::id::AccountId;
use events::{EventEnvelope, Projection};
use rust_decimal::Decimal;
use std::collections::BTreeMap;

/// Fail loud on an event the ledger cannot mean. The Lean specification in
/// `shared/spec` refuses the same things; `tests/spec_ledger_agreement.rs`
/// compares the two.
fn require(holds: bool, otherwise: impl FnOnce() -> String) -> Result<(), ProjectionError> {
    if holds {
        Ok(())
    } else {
        Err(ProjectionError::MissingPrerequisite(otherwise()))
    }
}

/// Folds the event log into per-account structural state.
pub struct AccountProjection;

impl Projection for AccountProjection {
    type State = BTreeMap<AccountId, Account>;
    type Error = ProjectionError;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        if !env.variant.starts_with("AccountEvent::") {
            return Ok(());
        }
        let event = codec::account::decode(env).map_err(ProjectionError::Codec)?;
        match event {
            AccountEvent::Opened {
                id,
                legal_owners,
                tax_attribution,
                account_type,
                brokerage,
                opened_at,
                currency,
            } => {
                if state.contains_key(&id) {
                    return Err(ProjectionError::MissingPrerequisite(format!(
                        "Opened applied twice for account {id:?}"
                    )));
                }
                state.insert(
                    id,
                    Account {
                        id,
                        legal_owners,
                        tax_attribution,
                        account_type,
                        brokerage,
                        opened_at,
                        closed_at: None,
                        currency,
                    },
                );
            }
            // `closed_at` is carried explicitly on the payload (mirrors
            // `PersonEvent::Birthed.dob` — domain-meaningful date kept on
            // the payload rather than recovered from `env.occurred_at`).
            AccountEvent::Closed { id, closed_at } => {
                let acct = state.get_mut(&id).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Closed before Opened for account {id:?}"
                    ))
                })?;
                acct.closed_at = Some(closed_at);
            }
            // Legal ownership transfer (spousal rollover, ITA 70(6)): owners +
            // tax attribution change; lots/basis are holdings state, untouched
            // here.
            AccountEvent::Retitled {
                account,
                to_owners,
                to_attribution,
            } => {
                let acct = state.get_mut(&account).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Retitled before Opened for account {account:?}"
                    ))
                })?;
                acct.legal_owners = to_owners;
                acct.tax_attribution = to_attribution;
            }
            // Balance-affecting events do not change account *structure*.
            // The Holdings projection (next task) handles them.
            AccountEvent::Contributed { .. }
            | AccountEvent::Withdrew { .. }
            | AccountEvent::Transferred { .. } => {}
        }
        Ok(())
    }
}

/// Folds the event log into per-account balance + lots.
///
/// Consumes both `AccountEvent::*` (for balance contributions/withdrawals/
/// transfers) and `TradeEvent::*` (for lots from Buy/Sell). Cross-family
/// decode pattern per `crates/plan/src/projection.rs`.
pub struct HoldingsProjection;

impl Projection for HoldingsProjection {
    type State = Holdings;
    type Error = ProjectionError;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        if env.variant.starts_with("AccountEvent::") {
            self.apply_account_event(state, env)
        } else if env.variant.starts_with("TradeEvent::") {
            self.apply_trade_event(state, env)
        } else {
            Ok(())
        }
    }
}

impl HoldingsProjection {
    fn apply_account_event(
        &self,
        state: &mut Holdings,
        env: &EventEnvelope,
    ) -> Result<(), ProjectionError> {
        let event = codec::account::decode(env).map_err(ProjectionError::Codec)?;
        match event {
            AccountEvent::Opened { id, .. } => {
                state
                    .per_account
                    .entry(id)
                    .or_insert_with(|| AccountHoldings {
                        balance: Currency::zero(),
                        lots: Vec::new(),
                    });
            }
            AccountEvent::Closed { .. } => {
                // Closing an account doesn't remove its history. The
                // projection state retains the AccountHoldings entry.
            }
            AccountEvent::Retitled { .. } => {
                // Spousal rollover (ITA 70(6)) changes legal ownership +
                // tax attribution only; lots and cost basis carry over at ACB
                // (no deemed disposition), so holdings are unchanged.
            }
            AccountEvent::Contributed { id, amount, .. } => {
                require(amount.amount() >= Decimal::ZERO, || {
                    format!("Contributed negative amount {amount:?} for {id:?}")
                })?;
                let h = state.per_account.get_mut(&id).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Contributed before Opened for {id:?}"
                    ))
                })?;
                h.balance = h.balance + amount;
            }
            AccountEvent::Withdrew { id, amount, .. } => {
                // A negative withdrawal would add cash past the check below.
                require(amount.amount() >= Decimal::ZERO, || {
                    format!("Withdrew negative amount {amount:?} for {id:?}")
                })?;
                let h = state.per_account.get_mut(&id).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Withdrew before Opened for {id:?}"
                    ))
                })?;
                // Fail loud rather than mint a negative balance: an upstream
                // sequencing bug would otherwise be absorbed silently.
                if amount > h.balance {
                    return Err(ProjectionError::MissingPrerequisite(format!(
                        "Withdrew {amount:?} exceeds balance {:?} for {id:?}",
                        h.balance
                    )));
                }
                h.balance = h.balance - amount;
            }
            AccountEvent::Transferred { from, to, amount } => {
                require(amount.amount() >= Decimal::ZERO, || {
                    format!("Transferred negative amount {amount:?} from {from:?}")
                })?;
                let src = state.per_account.get_mut(&from).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Transferred.from before Opened for {from:?}"
                    ))
                })?;
                // Fail loud rather than overdraw the source account.
                if amount > src.balance {
                    return Err(ProjectionError::MissingPrerequisite(format!(
                        "Transferred {amount:?} exceeds balance {:?} for {from:?}",
                        src.balance
                    )));
                }
                src.balance = src.balance - amount;
                let dst = state.per_account.get_mut(&to).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Transferred.to before Opened for {to:?}"
                    ))
                })?;
                dst.balance = dst.balance + amount;
            }
        }
        Ok(())
    }

    fn apply_trade_event(
        &self,
        state: &mut Holdings,
        env: &EventEnvelope,
    ) -> Result<(), ProjectionError> {
        let event = codec::trade::decode(env).map_err(ProjectionError::Codec)?;
        let at = env.occurred_at.date();
        match event {
            TradeEvent::Buy {
                account,
                symbol,
                lot_id,
                quantity,
                unit_cost,
            } => {
                let h = state.per_account.get_mut(&account).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Buy before Opened for {account:?}"
                    ))
                })?;
                require(quantity.amount() > Decimal::ZERO, || {
                    format!("Buy of {quantity:?} is not a purchase of any shares")
                })?;
                require(unit_cost.amount() >= Decimal::ZERO, || {
                    format!("Buy at negative unit cost {unit_cost:?}")
                })?;
                // Fail loud rather than mint a negative balance.
                let cost = unit_cost * quantity;
                require(cost <= h.balance, || {
                    format!(
                        "Buy costing {cost:?} exceeds balance {:?} for {account:?}",
                        h.balance
                    )
                })?;
                h.lots.push(Lot {
                    id: lot_id,
                    symbol,
                    quantity,
                    // Unannotated historical buys use reference FX; an explicit
                    // opening snapshot supplies independent native costs.
                    basis: LotBasis::from_usd_reference(unit_cost),
                    market_unit_price: unit_cost,
                    acquired_at: at,
                    // Opening Buy events also encode synthetic snapshots.
                    // Require explicit source metadata before treating their
                    // timestamps as actual transaction-history evidence.
                    purchased_at: None,
                });
                // Buys consume cash basis; balance decremented by quantity*unit_cost.
                h.balance = h.balance - cost;
            }
            TradeEvent::OpeningLotBasis {
                account,
                lot_id,
                us_per_unit,
                ca_per_unit,
                market_unit_price,
                provenance,
            } => {
                if us_per_unit.amount().is_sign_negative()
                    || ca_per_unit.amount().is_sign_negative()
                    || market_unit_price.amount() <= Decimal::ZERO
                    || provenance.0.trim().is_empty()
                {
                    return Err(ProjectionError::MissingPrerequisite(
                        "invalid opening basis/valuation snapshot".into(),
                    ));
                }
                let lot = state
                    .per_account
                    .get_mut(&account)
                    .and_then(|holding| holding.lots.iter_mut().find(|lot| lot.id == lot_id))
                    .ok_or_else(|| {
                        ProjectionError::MissingPrerequisite(
                            "opening basis references an unknown lot".into(),
                        )
                    })?;
                lot.basis = LotBasis {
                    us_per_unit,
                    ca_per_unit,
                };
                lot.market_unit_price = market_unit_price;
            }
            TradeEvent::OpeningLotAcquisition {
                account,
                lot_id,
                purchased_at,
            } => {
                let lot = state
                    .per_account
                    .get_mut(&account)
                    .and_then(|holding| holding.lots.iter_mut().find(|lot| lot.id == lot_id))
                    .ok_or_else(|| {
                        ProjectionError::MissingPrerequisite(
                            "opening acquisition references an unknown lot".into(),
                        )
                    })?;
                lot.purchased_at = purchased_at;
            }
            TradeEvent::OpeningLotSource {
                account,
                lot_id,
                source,
            } => {
                if !source.is_valid()
                    || !state
                        .per_account
                        .get(&account)
                        .is_some_and(|holding| holding.lots.iter().any(|lot| lot.id == lot_id))
                {
                    return Err(ProjectionError::MissingPrerequisite(
                        "invalid opening source or unknown referenced lot".into(),
                    ));
                }
                // Administrative annotation; quantities, dates and basis stay
                // in Holdings. Identity is projected separately below.
            }
            TradeEvent::Sell {
                account,
                lot_id,
                quantity,
                unit_proceeds,
            } => {
                require(quantity.amount() > Decimal::ZERO, || {
                    format!("Sell of {quantity:?} is not a sale of any shares")
                })?;
                require(unit_proceeds.amount() >= Decimal::ZERO, || {
                    format!("Sell at negative unit proceeds {unit_proceeds:?}")
                })?;
                let h = state.per_account.get_mut(&account).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Sell before Opened for {account:?}"
                    ))
                })?;
                let lot = h.lots.iter_mut().find(|l| l.id == lot_id).ok_or_else(|| {
                    ProjectionError::MissingPrerequisite(format!(
                        "Sell references unknown lot {lot_id:?}"
                    ))
                })?;
                // Fail loud rather than mint cash against negative inventory.
                if quantity > lot.quantity {
                    return Err(ProjectionError::MissingPrerequisite(format!(
                        "Sell {quantity:?} exceeds lot {lot_id:?} quantity {:?}",
                        lot.quantity
                    )));
                }
                lot.quantity = lot.quantity - quantity;
                // Sells add cash proceeds.
                h.balance = h.balance + (unit_proceeds * quantity);
                // Empty lots stay in the vec (preserves Lot history for the
                // tax engine). The tax engine's cost-basis projection
                // collapses them per-jurisdiction.
            }
        }
        Ok(())
    }
}

/// Sourced position identity, separate from mutable financial holdings. A
/// reconstructed/partially sold lot can retain the same original source row.
pub struct OpeningLotSourcesProjection;

impl Projection for OpeningLotSourcesProjection {
    type State = BTreeMap<(AccountId, domain::id::LotId), crate::events::ReportedLotSource>;
    type Error = ProjectionError;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        if !env.variant.starts_with("TradeEvent::") {
            return Ok(());
        }
        if let TradeEvent::OpeningLotSource {
            account,
            lot_id,
            source,
        } = codec::trade::decode(env).map_err(ProjectionError::Codec)?
        {
            if !source.is_valid()
                || state
                    .get(&(account, lot_id))
                    .is_some_and(|old| old != &source)
            {
                return Err(ProjectionError::MissingPrerequisite(
                    "invalid or conflicting opening source".into(),
                ));
            }
            state.insert((account, lot_id), source);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    // Inline projection unit tests; full worked-example lives in
    // tests/worked_example_account.rs and tests/worked_example_holdings.rs.
    use super::*;
    use crate::codec;
    use domain::account_type::AccountType;
    use domain::currency::USD;
    use domain::id::{EventId, LotId, MemberId};
    use domain::quantity::Quantity;
    use domain::symbol::Symbol;
    use domain::tax_attribution::TaxAttribution;
    use domain::time::{Date, Timestamp};
    use events::{Actor, SystemActor};
    use rust_decimal::Decimal;
    use std::collections::BTreeSet;

    fn ts() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    #[test]
    fn reported_source_roundtrips_without_changing_financial_holdings() {
        let account = AccountId::new();
        let buy = buy_lot_env(account, "VTI", 10, 90);
        let TradeEvent::Buy { lot_id, .. } = codec::trade::decode(&buy).unwrap() else {
            unreachable!()
        };
        let source = crate::events::ReportedLotSource {
            positions_sha256: "a".repeat(64),
            position_row: 2,
            originating_transaction_id: Some("transaction".into()),
            originating_order_id: None,
        };
        let event = TradeEvent::OpeningLotSource {
            account,
            lot_id,
            source: source.clone(),
        };
        let env = trade_env(&event);
        assert_eq!(codec::trade::decode(&env).unwrap(), event);
        let mut holdings = Holdings::default();
        assert!(HoldingsProjection.apply(&mut holdings, &env).is_err());
        HoldingsProjection
            .apply(
                &mut holdings,
                &open_account_env(account, MemberId::new(), AccountType::Taxable),
            )
            .unwrap();
        HoldingsProjection
            .apply(&mut holdings, &contribute_env(account, 900))
            .unwrap();
        HoldingsProjection.apply(&mut holdings, &buy).unwrap();
        let before = holdings.clone();
        HoldingsProjection.apply(&mut holdings, &env).unwrap();
        assert_eq!(holdings, before);
        let mut sources = BTreeMap::new();
        OpeningLotSourcesProjection
            .apply(&mut sources, &env)
            .unwrap();
        assert_eq!(sources[&(account, lot_id)], source);
        OpeningLotSourcesProjection
            .apply(&mut sources, &env)
            .unwrap();
        let conflicting = TradeEvent::OpeningLotSource {
            account,
            lot_id,
            source: crate::events::ReportedLotSource {
                position_row: 3,
                ..source.clone()
            },
        };
        assert!(
            OpeningLotSourcesProjection
                .apply(&mut sources, &trade_env(&conflicting))
                .is_err()
        );
        assert_eq!(sources[&(account, lot_id)], source);
        let invalid = TradeEvent::OpeningLotSource {
            account,
            lot_id,
            source: crate::events::ReportedLotSource {
                positions_sha256: "not-a-hash".into(),
                ..source
            },
        };
        assert!(
            HoldingsProjection
                .apply(&mut holdings, &trade_env(&invalid))
                .is_err()
        );
    }

    fn account_env(ev: &AccountEvent) -> EventEnvelope {
        codec::account::encode(ev, EventId::new(), ts(), ts(), actor())
    }

    fn trade_env(ev: &TradeEvent) -> EventEnvelope {
        codec::trade::encode(ev, EventId::new(), ts(), ts(), actor())
    }

    fn open_account_env(id: AccountId, owner: MemberId, ty: AccountType) -> EventEnvelope {
        account_env(&AccountEvent::Opened {
            id,
            legal_owners: BTreeSet::from([owner]),
            tax_attribution: TaxAttribution::SoleOwner(owner),
            account_type: ty,
            brokerage: None,
            opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
            currency: domain::currency::CurrencyFacet::Usd,
        })
    }

    fn buy_lot_env(account: AccountId, symbol: &str, qty: i64, basis: i64) -> EventEnvelope {
        trade_env(&TradeEvent::Buy {
            account,
            symbol: Symbol::new(symbol),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::new(qty, 0)),
            unit_cost: Currency::<USD>::new(Decimal::new(basis, 0)),
        })
    }

    fn retitled_env(
        account: AccountId,
        to_owners: BTreeSet<MemberId>,
        to_attribution: TaxAttribution,
    ) -> EventEnvelope {
        account_env(&AccountEvent::Retitled {
            account,
            to_owners,
            to_attribution,
        })
    }

    fn buy_lot_id_env(
        account: AccountId,
        lot_id: LotId,
        symbol: &str,
        qty: i64,
        basis: i64,
    ) -> EventEnvelope {
        trade_env(&TradeEvent::Buy {
            account,
            symbol: Symbol::new(symbol),
            lot_id,
            quantity: Quantity::new(Decimal::new(qty, 0)),
            unit_cost: Currency::<USD>::new(Decimal::new(basis, 0)),
        })
    }

    fn sell_lot_env(account: AccountId, lot_id: LotId, qty: i64, proceeds: i64) -> EventEnvelope {
        trade_env(&TradeEvent::Sell {
            account,
            lot_id,
            quantity: Quantity::new(Decimal::new(qty, 0)),
            unit_proceeds: Currency::<USD>::new(Decimal::new(proceeds, 0)),
        })
    }

    fn withdraw_env(id: AccountId, amount: i64) -> EventEnvelope {
        account_env(&AccountEvent::Withdrew {
            id,
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            target: None,
        })
    }

    fn contribute_env(id: AccountId, amount: i64) -> EventEnvelope {
        account_env(&AccountEvent::Contributed {
            id,
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            source: None,
        })
    }

    #[test]
    fn sell_quantity_exceeding_lot_fails_loud() {
        let a = AccountId::new();
        let owner = MemberId::new();
        let lot = LotId::new();

        let mut holdings = Holdings::default();
        let proj = HoldingsProjection;
        proj.apply(
            &mut holdings,
            &open_account_env(a, owner, AccountType::Taxable),
        )
        .expect("Opened folds");
        proj.apply(&mut holdings, &contribute_env(a, 20_000))
            .expect("Contributed folds");
        proj.apply(&mut holdings, &buy_lot_id_env(a, lot, "VTI", 100, 200))
            .expect("Buy folds");

        // Oversell: 150 > 100 held. Must reject, not mint cash against
        // negative inventory.
        let err = proj
            .apply(&mut holdings, &sell_lot_env(a, lot, 150, 250))
            .expect_err("oversell rejected");
        assert!(
            matches!(err, ProjectionError::MissingPrerequisite(_)),
            "expected MissingPrerequisite, got {err:?}"
        );

        // State unchanged: lot still holds 100, no proceeds minted.
        let h = holdings.per_account.get(&a).expect("holdings exist");
        assert_eq!(h.lots[0].quantity, Quantity::new(Decimal::new(100, 0)));
    }

    #[test]
    fn withdraw_exceeding_balance_fails_loud() {
        let a = AccountId::new();
        let owner = MemberId::new();

        let mut holdings = Holdings::default();
        let proj = HoldingsProjection;
        proj.apply(
            &mut holdings,
            &open_account_env(a, owner, AccountType::Taxable),
        )
        .expect("Opened folds");
        proj.apply(&mut holdings, &contribute_env(a, 1_000))
            .expect("Contributed folds");

        // Overdraw: 1_500 > 1_000 balance. Must reject, not go negative.
        let err = proj
            .apply(&mut holdings, &withdraw_env(a, 1_500))
            .expect_err("overdraw rejected");
        assert!(
            matches!(err, ProjectionError::MissingPrerequisite(_)),
            "expected MissingPrerequisite, got {err:?}"
        );

        // Balance unchanged.
        let h = holdings.per_account.get(&a).expect("holdings exist");
        assert_eq!(h.balance, Currency::<USD>::new(Decimal::new(1_000, 0)));
    }

    #[test]
    fn retitled_changes_owner_and_attribution_lots_unchanged() {
        let a = AccountId::new();
        let alice = MemberId::new();
        let bob = MemberId::new();

        // Account structural state: owners + attribution change.
        let mut accounts: BTreeMap<AccountId, Account> = BTreeMap::new();
        let proj = AccountProjection;
        proj.apply(
            &mut accounts,
            &open_account_env(a, alice, AccountType::Taxable),
        )
        .expect("Opened folds");
        proj.apply(
            &mut accounts,
            &retitled_env(a, BTreeSet::from([bob]), TaxAttribution::SoleOwner(bob)),
        )
        .expect("Retitled folds");

        let acct = accounts.get(&a).expect("account exists");
        assert_eq!(acct.tax_attribution, TaxAttribution::SoleOwner(bob));
        assert_eq!(acct.legal_owners, BTreeSet::from([bob]));

        // Holdings: lots + basis carry over unchanged (rollover at ACB).
        let mut holdings = Holdings::default();
        let hproj = HoldingsProjection;
        hproj
            .apply(
                &mut holdings,
                &open_account_env(a, alice, AccountType::Taxable),
            )
            .expect("Opened folds into holdings");
        hproj
            .apply(&mut holdings, &contribute_env(a, 20_000))
            .expect("Contributed folds");
        hproj
            .apply(&mut holdings, &buy_lot_env(a, "VTI", 100, 200))
            .expect("Buy folds");
        hproj
            .apply(
                &mut holdings,
                &retitled_env(a, BTreeSet::from([bob]), TaxAttribution::SoleOwner(bob)),
            )
            .expect("Retitled folds into holdings (no-op)");

        let h = holdings.per_account.get(&a).expect("holdings exist");
        assert_eq!(h.lots.len(), 1);
        // ADR 0096: rollover at ACB leaves both jurisdictions at the bought
        // basis (no step-up at this projection level).
        assert_eq!(
            h.lots[0].basis,
            LotBasis::from_usd_reference(Currency::<USD>::new(Decimal::new(200, 0)))
        );
        assert_eq!(h.lots[0].quantity, Quantity::new(Decimal::new(100, 0)));
    }
}
