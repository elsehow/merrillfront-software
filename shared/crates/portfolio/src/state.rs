//! Projection state types — `Account`, `Lot`, `Holdings`, `AccountHoldings`.
//!
//! These are *projection outputs* — what you get back after replaying the
//! event log through `AccountProjection` / `HoldingsProjection`. Plain data;
//! no convenience constructors or in-place mutators. Mirrors the
//! `crates/plan/src/state.rs` pattern.

use domain::account_type::AccountType;
use domain::currency::{CAD, Currency, CurrencyFacet, ExchangeRate, USD};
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

/// Per-jurisdiction cost basis on a single lot (ADR 0096). Generic over the
/// monetary representation so the f64 hot-loop mirror (`sim::RuntimeLot`)
/// reuses the same shape (ADR 0006). Fixed at exactly two jurisdictions
/// (US + CA); adding a third jurisdiction requires an explicit design, not a
/// silent map key (no `BTreeMap<Jurisdiction, M>`, no `Option` for a
/// hypothetical single-jurisdiction caller).
///
/// Both fields are per-unit, in each jurisdiction's NATIVE currency.
/// CA acquisition cost remains fixed in CAD as USD/CAD moves. Runtime lots
/// use f64 for both fields; projected lots keep currency tags in their types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LotBasis<M, N = M> {
    /// US specific-ID basis per unit (IRC §1012; steps up to FMV under
    /// IRC §1014 at inheritance).
    pub us_per_unit: M,
    /// CA ACB-contribution per unit (ITA §47(1) identical-property cost;
    /// rolls over UNCHANGED to a surviving spouse under ITA §70(6)).
    pub ca_per_unit: N,
}

impl<M: Copy> LotBasis<M> {
    /// Equal numeric costs for abstract fixtures. Native-currency purchases
    /// must translate at acquisition FX; use `from_usd_at_fx` for typed lots.
    pub fn uniform(per_unit: M) -> Self {
        Self {
            us_per_unit: per_unit,
            ca_per_unit: per_unit,
        }
    }
}

impl LotBasis<Currency<USD>, Currency<CAD>> {
    /// USD acquisition translated at its own acquisition-date rate.
    pub fn from_usd_at_fx(us_per_unit: Currency<USD>, rate: ExchangeRate<CAD, USD>) -> Self {
        Self {
            us_per_unit,
            ca_per_unit: Currency::<CAD>::new(us_per_unit.amount() / rate.rate()),
        }
    }

    /// Legacy unannotated buys use the planning reference until an explicit
    /// opening-basis event supplies sourced/estimated native amounts.
    pub fn from_usd_reference(us_per_unit: Currency<USD>) -> Self {
        Self {
            us_per_unit,
            ca_per_unit: Currency::<CAD>::new(
                us_per_unit.amount() / domain::currency::REFERENCE_CAD_USD,
            ),
        }
    }
}

/// A single tax lot inside an account.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lot {
    pub id: LotId,
    pub symbol: Symbol,
    pub quantity: Quantity<Share>,
    pub basis: LotBasis<Currency<USD>, Currency<CAD>>,
    /// Valuation quote used only to seed market exposure; independent of tax cost.
    pub market_unit_price: Currency<USD>,
    /// Tax holding-period start; not evidence of an actual replacement purchase.
    pub acquired_at: Date,
    /// Sourced actual purchase date. `acquired_at` is the tax holding-period
    /// start and may differ after an adjustment or transfer.
    pub purchased_at: Option<Date>,
}

/// Per-account holdings (cash balance + lots).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccountHoldings {
    pub balance: Currency<USD>,
    pub lots: Vec<Lot>,
}

/// Full portfolio holdings: per-account map.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Holdings {
    pub per_account: BTreeMap<AccountId, AccountHoldings>,
}
