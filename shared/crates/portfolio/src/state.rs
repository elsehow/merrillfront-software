//! Projection state types — `Account`, `Lot`, `Holdings`, `AccountHoldings`.
//!
//! These are *projection outputs* — what you get back after replaying the
//! event log through `AccountProjection` / `HoldingsProjection`. Plain data;
//! no convenience constructors or in-place mutators. Mirrors the
//! `crates/plan/src/state.rs` pattern.

use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, CurrencyFacet, USD};
use domain::id::{AccountId, BrokerageId, LotId, MemberId};
use domain::quantity::{Quantity, Share};
use domain::symbol::Symbol;
use domain::tax_attribution::TaxAttribution;
use domain::time::Date;
use std::collections::{BTreeMap, BTreeSet};

/// Per-account projection state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Account {
    pub id: AccountId,
    pub legal_owners: BTreeSet<MemberId>,
    pub tax_attribution: TaxAttribution,
    pub account_type: AccountType,
    pub brokerage: Option<BrokerageId>,
    pub opened_at: Date,
    pub closed_at: Option<Date>,
    /// Holding currency of this account (ADR 0068), projected from
    /// `AccountEvent::Opened`. `Usd` (the numéraire) by default. A `Cad` account
    /// is converted to USD at read time; the US lot basis stays `Currency<USD>`.
    pub currency: CurrencyFacet,
}

/// Per-jurisdiction cost basis per unit (ADR 0096), as the simulator's f64
/// lots (`sim::RuntimeLot`) hold it (ADR 0006). A projected [`Lot`] holds
/// each jurisdiction's total instead. Fixed at exactly two jurisdictions
/// (US + CA); adding a third jurisdiction requires an explicit design, not a
/// silent map key (no `BTreeMap<Jurisdiction, M>`, no `Option` for a
/// hypothetical single-jurisdiction caller).
///
/// Both fields are per-unit, in each jurisdiction's NATIVE currency.
/// CA acquisition cost remains fixed in CAD as USD/CAD moves.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LotBasis<M> {
    /// US specific-ID basis per unit (IRC §1012; steps up to FMV under
    /// IRC §1014 at inheritance).
    pub us_per_unit: M,
    /// CA ACB-contribution per unit (ITA §47(1) identical-property cost;
    /// rolls over UNCHANGED to a surviving spouse under ITA §70(6)).
    pub ca_per_unit: M,
}

impl<M: Copy> LotBasis<M> {
    /// Equal numeric costs for abstract fixtures. Native-currency purchases
    /// must translate at acquisition FX.
    pub fn uniform(per_unit: M) -> Self {
        Self {
            us_per_unit: per_unit,
            ca_per_unit: per_unit,
        }
    }
}

/// A single tax lot inside an account.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lot {
    pub id: LotId,
    pub symbol: Symbol,
    pub quantity: Quantity<Share>,
    /// The US basis of the shares held, in all (IRC §1012; steps up to FMV
    /// under IRC §1014 at inheritance).
    pub us_basis: Currency<USD>,
    /// The Canadian cost of the shares held, in all, in CAD (ITA §47(1)
    /// identical-property cost; rolls over unchanged to a surviving spouse
    /// under ITA §70(6)). Fixed in CAD as USD/CAD moves.
    pub ca_cost: Currency<CAD>,
    /// Valuation quote used only to seed market exposure; independent of tax cost.
    pub market_unit_price: Currency<USD>,
    /// Tax holding-period start; not evidence of an actual replacement purchase.
    pub acquired_at: Date,
    /// Sourced actual purchase date. `acquired_at` is the tax holding-period
    /// start and may differ after an adjustment or transfer.
    pub purchased_at: Option<Date>,
}

impl Lot {
    /// The US basis of one share, for a reader that works per share: the
    /// total over the shares, in `f64`. Zero once the lot is all sold.
    pub fn us_per_share(&self) -> f64 {
        per_share(self.us_basis.to_f64_lossy(), self)
    }

    /// The Canadian cost of one share, in the same way.
    pub fn ca_per_share(&self) -> f64 {
        per_share(self.ca_cost.to_f64_lossy(), self)
    }
}

fn per_share(total: f64, lot: &Lot) -> f64 {
    use rust_decimal::prelude::ToPrimitive;
    match lot.quantity.amount().to_f64() {
        Some(shares) if shares > 0.0 => total / shares,
        _ => 0.0,
    }
}

/// Per-account holdings: cash, and lots of shares.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccountHoldings {
    /// Only cash. Lots held at the opening were not paid for out of it.
    pub cash: Currency<USD>,
    pub lots: Vec<Lot>,
}

impl AccountHoldings {
    /// What the account is worth: its cash plus its lots at their quotes, in
    /// the account's own currency.
    pub fn value(&self) -> Currency<USD> {
        self.lots.iter().fold(self.cash, |total, lot| {
            total + lot.market_unit_price * lot.quantity
        })
    }
}

/// Full portfolio holdings: per-account map.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Holdings {
    pub per_account: BTreeMap<AccountId, AccountHoldings>,
}
