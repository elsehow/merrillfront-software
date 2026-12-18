//! Pure realization helper — turns a taxable-account withdrawal into the
//! `TradeEvent::Sell`s + realized-gain income lines that flow into the tax
//! engine (merrillfront-meh).
//!
//! ## Synthetic per-sleeve price (PINNED — see ADR 0041, ADR 0043)
//!
//! The sim carries no price / market-value series: a `Sleeve.value` *is* the
//! sleeve's market value. To realize lots on a withdrawal we synthesize a
//! common price scale `p = value / Σ(q · price_weight)`. Ordinary withdrawals
//! sell a uniform fraction `f = amount / value`; explicit lot instructions
//! supply their own quantities. Both use `p · price_weight` and the same gain
//! calculation. A security return changes price, not shares or total cost.
//! Selection belongs to the caller. The current realization reads each lot's
//! independent USD/CAD basis; this is not a validated household CA pooling or
//! replacement-loss eligibility implementation. Those publication gates stay
//! separate from the mechanics of pricing a specific lot instruction.
//!
//! ## Holding-period split
//!
//! The shared tax classifier determines LTCG versus STCG. Realized
//! gain is partitioned into an LTCG sum and an STCG sum across lots and
//! emitted as up to two US `IncomeObserved` lines, plus an independent CAD gain.
//!
//! ## Math in f64 (ADR 0006)
//!
//! All the pro-rata arithmetic happens in `f64`; the runner converts the
//! results to `Currency<USD>` / `Quantity<Share>` (Decimal) at the
//! event-emission boundary. This module returns raw `f64` proceeds /
//! quantities / gains plus the `TaxFacet` so the boundary conversion stays in
//! one place (the runner).
//! Pooled accounting can additionally supply the exact custody debit. The
//! runner preserves that quantity in the trade ledger instead of converting
//! the displayed f64 quantity again.

use crate::portfolio_state::Sleeve;
use cashflow::TaxFacet;
use domain::id::LotId;
use domain::time::Date;

/// The US step-up used by both the event and scheduled books. A partial
/// inheritance blends basis and keeps the lot's original holding period.
pub(crate) struct Inheritance {
    share: f64,
    inherited_start: Date,
}

impl Inheritance {
    pub(crate) fn new(share: f64, inherited_at: Date) -> Self {
        use chrono::{Datelike, NaiveDate};
        let inherited_start = tax::us::cap_gains::inherited_holding_start(
            NaiveDate::from_ymd_opt(
                inherited_at.year(),
                inherited_at.month(),
                inherited_at.day(),
            )
            .unwrap(),
        )
        .expect("supported inheritance calendar");
        let inherited_start = Date::from_ymd(
            inherited_start.year(),
            inherited_start.month(),
            inherited_start.day(),
        )
        .unwrap();
        Self {
            share,
            inherited_start,
        }
    }

    pub(crate) fn adjusted(&self, basis: f64, value: f64) -> f64 {
        if self.share >= 1. {
            value
        } else {
            basis + self.share * (value - basis)
        }
    }

    pub(crate) fn apply(&self, basis: &mut f64, acquired: &mut Date, value: f64) {
        *basis = self.adjusted(*basis, value);
        if self.share >= 1. {
            *acquired = (*acquired).min(self.inherited_start);
        }
    }
}

use rust_decimal::prelude::ToPrimitive;

pub(crate) mod legacy;

/// One `TradeEvent::Sell` to emit. Pricing/tax observations use f64; the runner
/// preserves an exact accounted quantity when supplied and otherwise uses the
/// usual f64 → Decimal event boundary.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SellLine {
    pub lot_id: LotId,
    /// Shares sold from this lot (`f · q_i`).
    pub quantity: f64,
    /// Exact custody debit when supplied by the bound accounting book. A
    /// near-full f64 sale can equal the opening quantity while this still
    /// preserves the intended remainder. Absent for legacy receipts.
    #[serde(default)]
    pub exact_quantity: Option<domain::quantity::Quantity<domain::quantity::Share>>,
    /// Exact sale operation in the dated Canadian cost book. Absent for
    /// observed retirement custody, legacy receipts or sales before the accounting checkpoint. This is
    /// local to that book/path, never inferred from a lot and date.
    #[serde(default)]
    pub acb_transaction: Option<u64>,
    /// This lot's unit proceeds, including its security-specific price weight.
    pub unit_proceeds: f64,
    /// Source facts and native gains before tax-bucket netting. A losing lot
    /// must remain visible even when another sale cancels its aggregate loss.
    /// These are realized gains before any replacement-loss adjustment, not
    /// a determination of deductibility or verified tax-property identity.
    pub tax: SoldLotTax,
}

impl SellLine {
    /// Quantity for the native trade ledger. Keep exact accounted custody
    /// where available; otherwise preserve the existing f64 emission boundary.
    pub fn native_quantity(&self) -> domain::quantity::Quantity<domain::quantity::Share> {
        use rust_decimal::{Decimal, prelude::FromPrimitive};
        self.exact_quantity.unwrap_or_else(|| {
            domain::quantity::Quantity::new(
                Decimal::from_f64(self.quantity).unwrap_or(Decimal::ZERO),
            )
        })
    }
}

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SoldLotTax {
    pub symbol: domain::symbol::Symbol,
    /// Adjusted start of the US holding period, distinct from the purchase.
    pub acquired_at: Date,
    /// Actual acquisition date, when known; never inferred from holding age.
    pub purchased_at: Option<Date>,
    /// Ordinary holding-period category. Use `us_income` for tax posting:
    /// a short-held fund loss can contain a long-term portion under §852(b)(4).
    pub us_facet: TaxFacet,
    /// Gains in the same USD/CAD units as the realization's income lines.
    pub us_gain: f64,
    pub ca_gain: f64,
    /// Nonnegative portion of a short-term loss reclassified as long-term,
    /// in the SAME USD units as us_gain. Does not change proceeds, custody,
    /// total loss, replacement capacity or the holding period carried forward.
    #[serde(default)]
    pub us_short_term_loss_as_long_term: f64,
}

impl SoldLotTax {
    pub fn valid_us_character(&self) -> bool {
        self.us_gain.is_finite()
            && matches!(
                self.us_facet,
                TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS
            )
            && self.us_short_term_loss_as_long_term.is_finite()
            && self.us_short_term_loss_as_long_term >= 0.
            && (self.us_short_term_loss_as_long_term == 0.
                || (self.us_facet == TaxFacet::RealizedSTCGUS
                    && self.us_gain < 0.
                    && self.us_short_term_loss_as_long_term <= -self.us_gain))
    }

    /// One posting split for realizations and replacement-loss reversals.
    /// IRC §852(b)(4)(A); amounts must already be established from lot facts.
    pub fn us_income(&self) -> [IncomeLine; 2] {
        assert!(
            self.valid_us_character(),
            "invalid US realization character"
        );
        let long = if self.us_facet == TaxFacet::RealizedLTCGUS {
            self.us_gain
        } else {
            -self.us_short_term_loss_as_long_term
        };
        [
            IncomeLine {
                facet: TaxFacet::RealizedLTCGUS,
                amount: long,
            },
            IncomeLine {
                facet: TaxFacet::RealizedSTCGUS,
                amount: self.us_gain - long,
            },
        ]
    }

    /// The existing matcher supplies the denied loss on a matched share slice.
    /// All shares within this sale have the same per-unit character; retain
    /// that fraction even when the journal has advanced its price level.
    /// IRC §1091(a), §852(b)(4)(A). No second match or extra basis adjustment.
    pub(crate) fn us_loss_reversal(&self, denied: f64) -> [IncomeLine; 2] {
        assert!(
            self.valid_us_character()
                && denied.is_finite()
                && denied >= 0.
                && (denied == 0. || self.us_gain < 0.)
        );
        let long_fraction = if self.us_facet == TaxFacet::RealizedLTCGUS {
            1.
        } else if self.us_gain < 0. {
            self.us_short_term_loss_as_long_term / -self.us_gain
        } else {
            0.
        };
        let long = denied * long_fraction;
        [
            IncomeLine {
                facet: TaxFacet::RealizedLTCGUS,
                amount: long,
            },
            IncomeLine {
                facet: TaxFacet::RealizedSTCGUS,
                amount: denied - long,
            },
        ]
    }
}

/// One realized-gain income line to emit as `IncomeObserved`. The runner
/// uses the generic amount wrapper and stamps its native CurrencyFacet.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct IncomeLine {
    pub facet: TaxFacet,
    /// Native USD or CAD gain, identified by `gain_currency(facet)`; may be negative.
    pub amount: f64,
}

/// Native denomination carried by a realized-gain line.
pub fn gain_currency(facet: TaxFacet) -> cashflow::CurrencyFacet {
    if matches!(
        facet,
        TaxFacet::RealizedGainCA | TaxFacet::CurrencyCapitalGainCA
    ) {
        cashflow::CurrencyFacet::Cad
    } else {
        cashflow::CurrencyFacet::Usd
    }
}

/// A per-lot quantity decrement to apply to live state after realization.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct LotDecrement {
    pub lot_id: LotId,
    /// Shares to subtract from the live `RuntimeLot.quantity`.
    pub shares: f64,
}

/// Output of [`realize_taxable_withdrawal`].
#[derive(Debug, Clone, PartialEq, Default, serde::Serialize, serde::Deserialize)]
pub struct Realization {
    pub sells: Vec<SellLine>,
    pub income: Vec<IncomeLine>,
    pub decrements: Vec<LotDecrement>,
}

impl Realization {
    fn empty() -> Self {
        Self::default()
    }
}

/// A withdrawal priced before any value/quantity debit. The fold applies the
/// two sleeve debits and lot decrements together; the runner later emits this
/// receipt, without repricing or draining again.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct AccountWithdrawal {
    pub valuation: cashflow::accounting::AccountingValuation,
    pub account_type: domain::AccountType,
    pub amount: f64,
    pub equity_debit: f64,
    pub bond_debit: f64,
    pub equity: Realization,
    pub bond: Realization,
    pub charitable_fmv: f64,
    /// Source-priced in-kind transfers, before the cash sale. These quantities
    /// already appear in equity.decrements; do not drain them a second time.
    /// They are NOT SellLines and cannot seed a replacement-loss journal.
    pub gifts: Vec<GiftLine>,
}

/// Immutable gift facts from the same quote that priced the withdrawal.
/// The aggregate AccountWithdrawal::charitable_fmv remains authoritative for
/// dollar accounting (a full transfer may differ by rounding from a share sum).
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct GiftLine {
    pub lot_id: LotId,
    pub symbol: domain::symbol::Symbol,
    pub quantity: f64,
    pub unit_fmv: f64,
}

/// [`plan_account_withdrawal`], each sale's lots chosen by `chooser`: the
/// path's proved books, where it keeps them.
pub(crate) fn plan_account_withdrawal_chosen(
    account: &crate::portfolio_state::RuntimeAccount,
    requested: f64,
    priority: crate::withdrawal_sourcing::SleevePriority,
    at: Date,
    valuation: cashflow::accounting::AccountingValuation,
    charitable_inkind: f64,
    chooser: &crate::portfolio_state::proved::Chooser<'_>,
) -> AccountWithdrawal {
    plan_account_withdrawal_using(
        account,
        requested,
        priority,
        at,
        valuation,
        charitable_inkind,
        &mut IndependentWithdrawal(chooser),
    )
    .expect("independent withdrawal accounting is infallible")
}

/// One sourcing/gift policy, with the cost ledger supplied by the accounting
/// convention. Implementations stage their state until the whole withdrawal
/// succeeds. This keeps pooled accounting from copying the withdrawal policy.
pub(super) trait WithdrawalAccounting {
    /// The shares of each lot of `sleeve` a gift in kind worth `fmv` gives,
    /// and the value given: the lots of the highest gain a dollar first
    /// ([`transfer_inkind_highest_gain`]).
    fn gift(&mut self, sleeve: &Sleeve, fmv: f64) -> (Vec<LotDecrement>, f64) {
        transfer_inkind_highest_gain(sleeve, fmv)
    }
    fn after_gifts(
        &mut self,
        source: &Sleeve,
        fmv: f64,
        decrements: &[LotDecrement],
        gifts: &[GiftLine],
    ) -> Result<Sleeve, &'static str>;
    fn realize(
        &mut self,
        account: &crate::portfolio_state::RuntimeAccount,
        source: &Sleeve,
        amount: f64,
        at: Date,
        valuation: cashflow::accounting::AccountingValuation,
    ) -> Result<Realization, &'static str>;
}

struct IndependentWithdrawal<'a, 'b>(&'a crate::portfolio_state::proved::Chooser<'b>);
impl WithdrawalAccounting for IndependentWithdrawal<'_, '_> {
    /// As the path's proved books choose the lots, where it keeps them
    /// ([`crate::portfolio_state::proved::Chooser::gifted`]).
    fn gift(&mut self, sleeve: &Sleeve, fmv: f64) -> (Vec<LotDecrement>, f64) {
        self.0
            .gifted(sleeve, fmv)
            .unwrap_or_else(|| transfer_inkind_highest_gain(sleeve, fmv))
    }
    fn after_gifts(
        &mut self,
        source: &Sleeve,
        fmv: f64,
        decrements: &[LotDecrement],
        _: &[GiftLine],
    ) -> Result<Sleeve, &'static str> {
        Ok(sleeve_after_inkind(source, fmv, decrements))
    }
    fn realize(
        &mut self,
        account: &crate::portfolio_state::RuntimeAccount,
        source: &Sleeve,
        amount: f64,
        at: Date,
        valuation: cashflow::accounting::AccountingValuation,
    ) -> Result<Realization, &'static str> {
        Ok(account.realize_withdrawal_at_fx(
            source,
            amount,
            at,
            valuation.cad_to_usd().to_f64().unwrap(),
            self.0,
        ))
    }
}

pub(super) fn plan_account_withdrawal_using(
    account: &crate::portfolio_state::RuntimeAccount,
    requested: f64,
    priority: crate::withdrawal_sourcing::SleevePriority,
    at: Date,
    valuation: cashflow::accounting::AccountingValuation,
    charitable_inkind: f64,
    accounting: &mut impl WithdrawalAccounting,
) -> Result<AccountWithdrawal, &'static str> {
    use crate::withdrawal_sourcing::SleevePriority;
    use domain::AccountType;
    let amount = requested.max(0.0).min(account.balance().max(0.0));
    let (mut gift_decrements, charitable_fmv) = if matches!(
        account.account_type,
        AccountType::Taxable | AccountType::CaNonRegistered
    ) {
        accounting.gift(&account.equity, charitable_inkind.min(amount))
    } else {
        (Vec::new(), 0.0)
    };
    let gifts = if gift_decrements.is_empty() {
        Vec::new()
    } else {
        let price = account.equity.common_quote();
        let source: std::collections::BTreeMap<_, _> = account
            .equity
            .lots
            .iter()
            .map(|lot| (lot.id, lot))
            .collect();
        gift_decrements
            .iter()
            .map(|gift| {
                let lot = source[&gift.lot_id];
                GiftLine {
                    lot_id: lot.id,
                    symbol: lot.symbol.clone(),
                    quantity: gift.shares,
                    unit_fmv: price * lot.price_weight,
                }
            })
            .collect()
    };
    let equity_post_gift =
        accounting.after_gifts(&account.equity, charitable_fmv, &gift_decrements, &gifts)?;
    let cash = (amount - charitable_fmv).max(0.0);
    let balance = equity_post_gift.value() + account.bond.value();
    let (eq_cash, bd_cash) = if amount > 0.0 && amount == account.balance() {
        // A full withdrawal sells the exact post-gift holdings. Recomputing
        // either sleeve through pro-rata arithmetic can leave dollar/share
        // residue, or overstate a sleeve's proceeds, by one ULP.
        (equity_post_gift.value(), account.bond.value())
    } else {
        let eq_cash = match priority {
            SleevePriority::ProRata if balance > 0.0 => cash * equity_post_gift.value() / balance,
            SleevePriority::ProRata => 0.0,
            SleevePriority::BondFirst => (cash - account.bond.value()).max(0.0),
            SleevePriority::EquityFirst => cash.min(equity_post_gift.value()),
        };
        (eq_cash, (cash - eq_cash).max(0.0))
    };
    let mut equity = accounting.realize(account, &equity_post_gift, eq_cash, at, valuation)?;
    let equity_debit = if eq_cash >= equity_post_gift.value() {
        // The gift plus sale exhausts equity, even if bonds remain. Debit its
        // original value and quantities exactly; (value - gift) + gift and
        // sequential share subtraction need not round back to the originals.
        equity.decrements = account
            .equity
            .lots
            .iter()
            .filter(|lot| lot.quantity > 0.0)
            .map(|lot| LotDecrement {
                lot_id: lot.id,
                shares: lot.quantity,
            })
            .collect();
        account.equity.value()
    } else {
        // The sale was priced after the gift. Apply its quantity debit in
        // that same order so a partial holding keeps the planned remainder.
        gift_decrements.extend(equity.decrements);
        equity.decrements = gift_decrements;
        eq_cash + charitable_fmv
    };
    let bond = accounting.realize(account, &account.bond, bd_cash, at, valuation)?;
    Ok(AccountWithdrawal {
        valuation,
        account_type: account.account_type,
        amount,
        equity_debit,
        bond_debit: bd_cash,
        equity,
        bond,
        charitable_fmv,
        gifts,
    })
}

/// Realize with independent USD and CAD bases at the sale's CAD→USD rate.
/// CAD observations are already native amounts and cannot be retranslated by
/// a later year's settlement rate.
pub fn realize_taxable_withdrawal_at_fx(
    sleeve: &Sleeve,
    amount: f64,
    sale_date: Date,
    cad_to_usd: f64,
) -> Realization {
    let fraction = withdrawn_fraction(amount, sleeve.value());
    realize_quantities(sleeve, sale_date, cad_to_usd, |lot| fraction * lot.quantity)
        .expect("supported withdrawal fund history")
}

/// The uniform fraction of every lot that an ordinary withdrawal sells.
fn withdrawn_fraction(amount: f64, value: f64) -> f64 {
    if amount > 0.0 && value > 0.0 {
        (amount / value).clamp(0.0, 1.0)
    } else {
        0.0
    }
}

/// Price an explicit lot instruction through the same gain/holding-period
/// accounting as ordinary withdrawals. Selection belongs to the caller; this
/// function neither ranks lots nor substitutes a proportional liquidation.
///
/// Requests are validated together before producing a receipt. The book is
/// immutable, and output follows book order regardless of request order.
pub fn realize_selected_lots_at_fx(
    sleeve: &Sleeve,
    selected: &[LotDecrement],
    sale_date: Date,
    cad_to_usd: f64,
) -> Result<Realization, &'static str> {
    use std::collections::BTreeMap;
    if !cad_to_usd.is_finite() || cad_to_usd <= 0. {
        return Err("invalid realization FX");
    }
    if selected.is_empty() {
        return Ok(Realization::empty());
    }
    let units = sleeve.pricing_units();
    if !sleeve.value().is_finite() || sleeve.value() <= 0. || !units.is_finite() || units <= 0. {
        return Err("selected sales require a priced sleeve");
    }
    let lots: BTreeMap<_, _> = sleeve.lots.iter().map(|lot| (lot.id, lot)).collect();
    if lots.len() != sleeve.lots.len() {
        return Err("duplicate lot identity in sale book");
    }
    let mut quantities = BTreeMap::new();
    for request in selected {
        let lot = lots
            .get(&request.lot_id)
            .ok_or("selected sale lot is absent")?;
        if !request.shares.is_finite()
            || request.shares <= 0.
            || !lot.quantity.is_finite()
            || request.shares > lot.quantity
            || !lot.price_weight.is_finite()
            || lot.price_weight <= 0.
            || !lot.basis.us_per_unit.is_finite()
            || !lot.basis.ca_per_unit.is_finite()
            || quantities.insert(request.lot_id, request.shares).is_some()
        {
            return Err("invalid or duplicate selected lot quantity");
        }
    }
    let receipt = realize_quantities(sleeve, sale_date, cad_to_usd, |lot| {
        quantities.get(&lot.id).copied().unwrap_or(0.)
    })?;
    if receipt.sells.iter().any(|sale| {
        !sale.unit_proceeds.is_finite()
            || !sale.tax.us_gain.is_finite()
            || !sale.tax.ca_gain.is_finite()
    }) || receipt.income.iter().any(|line| !line.amount.is_finite())
    {
        return Err("selected sale arithmetic exceeds supported range");
    }
    Ok(receipt)
}

/// The sale of the shares `sold` names of each lot of `sleeve`, as a chooser
/// chose them ([`crate::portfolio_state::proved::Chooser`]).
pub(crate) fn realize_chosen(
    sleeve: &Sleeve,
    sold: &std::collections::BTreeMap<LotId, f64>,
    sale_date: Date,
    cad_to_usd: f64,
) -> Realization {
    realize_quantities(sleeve, sale_date, cad_to_usd, |lot| {
        sold.get(&lot.id).copied().unwrap_or(0.)
    })
    .expect("supported chosen sale fund history")
}

fn realize_quantities(
    sleeve: &Sleeve,
    sale_date: Date,
    cad_to_usd: f64,
    shares_to_sell: impl Fn(&crate::portfolio_state::RuntimeLot) -> f64,
) -> Result<Realization, &'static str> {
    assert!(
        cad_to_usd.is_finite() && cad_to_usd > 0.0,
        "invalid realization FX"
    );
    let value = sleeve.value();
    if value <= 0.0 || sleeve.lots.is_empty() {
        return Ok(Realization::empty());
    }
    let total_shares = sleeve.pricing_units();
    if total_shares <= 0.0 {
        // Boundary: a positive value with no shares to realize against
        // (lots fully drained by prior withdrawals, then value regrown by
        // income re-credit / market growth). We silently realize $0 — an
        // untaxed drawdown. `value > 0.0` is guaranteed here (the
        // `value <= 0.0` guard above already returned). This occurs on
        // multi-account paths (e.g. canonical 14-account household) when
        // tax settlement ExogenousDebits drain lots faster than market
        // growth replenishes shares; see ADR 0041 §1.
        return Ok(Realization::empty());
    }
    let price = sleeve.common_quote();

    let mut out = Realization::empty();
    let mut ltcg_gain = 0.0;
    let mut stcg_gain = 0.0;
    let mut ca_gain = 0.0;
    for lot in sleeve.lots.iter() {
        let price = price * lot.price_weight;
        let shares_sold = shares_to_sell(lot);
        if shares_sold <= 0.0 {
            continue;
        }
        let (us_gain, ca_gain_sold) = lot_gains(
            shares_sold,
            price,
            cad_to_usd,
            lot.basis.us_per_unit,
            lot.basis.ca_per_unit,
        );
        let long_term = is_long_term(lot.acquired_at, sale_date);
        let fund_loss = if !long_term {
            lot.fund_history
                .as_ref()
                .map(|history| {
                    history.short_loss_as_long(lot.purchased_at, sale_date, shares_sold, us_gain)
                })
                .transpose()?
                .unwrap_or(0.)
        } else {
            0.
        };
        let sale = SellLine {
            lot_id: lot.id,
            quantity: shares_sold,
            exact_quantity: None,
            acb_transaction: None,
            unit_proceeds: price,
            tax: SoldLotTax {
                symbol: lot.symbol.clone(),
                acquired_at: lot.acquired_at,
                purchased_at: lot.purchased_at,
                us_short_term_loss_as_long_term: fund_loss,
                us_facet: if long_term {
                    TaxFacet::RealizedLTCGUS
                } else {
                    TaxFacet::RealizedSTCGUS
                },
                us_gain,
                ca_gain: ca_gain_sold,
            },
        };
        out.decrements.push(LotDecrement {
            lot_id: lot.id,
            shares: shares_sold,
        });
        // US specific-ID realization reads the US basis (IRC §1012/§1014):
        // after a §1014 step-up at the first death this is the stepped-up FMV,
        // so survivor-phase US gains shrink (ADR 0096 / iem9). CA realization /
        // deemed disposition reads `ca_per_unit` at its own sites.
        ca_gain += sale.tax.ca_gain;
        let [long, short] = sale.tax.us_income();
        ltcg_gain += long.amount;
        stcg_gain += short.amount;
        out.sells.push(sale);
    }

    // Skip a zero-gain bucket; a nonzero (including negative) gain emits a
    // line so the tax engine can net losses.
    if ltcg_gain != 0.0 {
        out.income.push(IncomeLine {
            facet: TaxFacet::RealizedLTCGUS,
            amount: ltcg_gain,
        });
    }
    if stcg_gain != 0.0 {
        out.income.push(IncomeLine {
            facet: TaxFacet::RealizedSTCGUS,
            amount: stcg_gain,
        });
    }
    if ca_gain != 0.0 {
        out.income.push(IncomeLine {
            facet: TaxFacet::RealizedGainCA,
            amount: ca_gain,
        });
    }
    Ok(out)
}

/// The US and Canadian gain on `shares_sold` of one lot at the common price.
/// Every realization path prices a lot through this one expression.
#[inline]
fn lot_gains(
    shares_sold: f64,
    price: f64,
    cad_to_usd: f64,
    us_per_unit: f64,
    ca_per_unit: f64,
) -> (f64, f64) {
    (
        shares_sold * (price - us_per_unit),
        shares_sold * (price / cad_to_usd - ca_per_unit),
    )
}

/// Gift `fmv` USD of the most-appreciated lots from `sleeve` **in kind** — a
/// charitable transfer of appreciated securities, NOT a sale: no proceeds, no
/// realized gain (IRC §170 no-gain on a gift of capital-gain property; ITA
/// §38(a.1) 0% inclusion on a gift of listed securities). ADR 0094.
///
/// Lots are selected **highest-embedded-gain-per-share first** (the real donor
/// motive — gift the most-appreciated shares — and the conservative choice for
/// the avoided-gain-vs-deduction tradeoff). Returns the per-lot decrements to
/// drain and the actual FMV gifted (capped at the sleeve value, valued at the
/// same synthetic per-sleeve price `value / Q` the sale path uses, so the
/// in-kind slice and the cash-sale remainder stay value-consistent).
///
/// Emits NO `SellLine` / `IncomeLine` — the gain is never recognized. The
/// `value`/`amount <= 0` / empty-lots / zero-share guards mirror
/// [`realize_taxable_withdrawal`].
pub fn transfer_inkind_highest_gain(sleeve: &Sleeve, fmv: f64) -> (Vec<LotDecrement>, f64) {
    let value = sleeve.value();
    if fmv <= 0.0 || value <= 0.0 || sleeve.lots.is_empty() {
        return (Vec::new(), 0.0);
    }
    let total_shares = sleeve.pricing_units();
    if total_shares <= 0.0 {
        return (Vec::new(), 0.0);
    }
    // A complete in-kind transfer removes the recorded value and every live
    // share together. Converting value -> shares -> value can round down by
    // one ULP, leaving a positive sleeve with no ledger for future returns.
    // Do not apply the partial-transfer share cutoff to a full liquidation:
    // even tiny synthetic quantities may represent substantial dollar value.
    if fmv >= value {
        let decrements = sleeve
            .lots
            .iter()
            .filter(|lot| lot.quantity > 0.0)
            .map(|lot| LotDecrement {
                lot_id: lot.id,
                shares: lot.quantity,
            })
            .collect();
        return (decrements, value);
    }
    let price = sleeve.common_quote();
    // Can't gift more than the whole sleeve.
    let mut units_to_gift = (fmv.min(value)) / price;

    // Indices sorted by embedded gain per share, descending.
    let mut order: Vec<usize> = (0..sleeve.lots.len()).collect();
    order.sort_by(|&a, &b| {
        // Gift the most-appreciated shares first. The avoided gain on an
        // in-kind donation of capital-gain property is the US embedded gain
        // (IRC §170, the donor's primary motive), so rank by `us_per_unit`
        // (ADR 0096). Equal-init keeps this byte-identical pre-step-up.
        // Rank avoided gain per dollar of gift. Comparing dollar gains per
        // physical share would prefer an arbitrary stock-split convention.
        let ga = price - sleeve.lots[a].basis.us_per_unit / sleeve.lots[a].price_weight;
        let gb = price - sleeve.lots[b].basis.us_per_unit / sleeve.lots[b].price_weight;
        gb.partial_cmp(&ga).unwrap_or(std::cmp::Ordering::Equal)
    });

    let mut decrements = Vec::new();
    let mut gifted_units = 0.0;
    let mut fully_transferred_lots = 0;
    for &i in &order {
        if units_to_gift <= 1e-12 {
            break;
        }
        let weight = sleeve.lots[i].price_weight;
        if weight <= 0.0 {
            continue;
        }
        let take = sleeve.lots[i].quantity.min(units_to_gift / weight);
        if take <= 0.0 {
            continue;
        }
        if take == sleeve.lots[i].quantity {
            fully_transferred_lots += 1;
        }
        decrements.push(LotDecrement {
            lot_id: sleeve.lots[i].id,
            shares: take,
        });
        gifted_units += take * weight;
        units_to_gift -= take * weight;
    }
    // A partial request can also round to all remaining shares. Reconcile
    // that representational boundary to the complete sleeve value, rather
    // than retaining dollar dust that subsequent credits could regrow.
    let fully_transferred =
        fully_transferred_lots == sleeve.lots.iter().filter(|lot| lot.quantity > 0.0).count();
    (
        decrements,
        if fully_transferred {
            value
        } else {
            gifted_units * price
        },
    )
}

/// A copy of `sleeve` with `decrements` already drained and `value` reduced by
/// `removed_fmv` — the basis for realizing the cash-sale remainder *after* an
/// in-kind gift, so the pro-rata sale prices against the post-gift sleeve and
/// the combined decrements sum to the full withdrawal's worth (conservation).
pub fn sleeve_after_inkind(
    sleeve: &Sleeve,
    removed_fmv: f64,
    decrements: &[LotDecrement],
) -> Sleeve {
    let quotes = sleeve.disposal_quotes();
    let mut lots = sleeve.lots.clone();
    for d in decrements {
        if let Some(l) = lots.iter_mut().find(|l| l.id == d.lot_id) {
            l.quantity = (l.quantity - d.shares).max(0.0);
        }
    }
    let mut remaining = Sleeve::new((sleeve.value() - removed_fmv).max(0.0), lots);
    remaining.unheld_quotes = sleeve.unheld_quotes.clone();
    remaining.quote_anchor = sleeve.quote_anchor;
    remaining.retain_exited_quotes(quotes);
    remaining
}

/// Realization and lot compaction both use the tax crate's holding-period
/// rule. The anniversary itself remains short-term; long-term character starts
/// the following day. Keep calendar and leap-year handling in that one rule.
pub(crate) fn is_long_term(acquired_at: Date, sale_date: Date) -> bool {
    // The last short-term day falls in the year after acquisition, so only a
    // sale in that year needs the calendar (`the_year_gap_settles_most_holding_periods`).
    match sale_date.year() - acquired_at.year() {
        gap if gap >= 2 => return true,
        gap if gap <= 0 => return false,
        _ => {}
    }
    let native_date = |date: Date| {
        chrono::NaiveDate::from_ymd_opt(date.year(), date.month(), date.day())
            .expect("domain Date is a validated calendar date")
    };
    tax::us::cap_gains::classify_holding_period(native_date(acquired_at), native_date(sale_date))
        == tax::us::cap_gains::GainCharacter::LongTerm
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::{RuntimeLot, Sleeve};
    use domain::asset_class::AssetClass;
    use domain::id::LotId;
    use domain::symbol::Symbol;

    use test_support::ymd;

    /// The year-gap shortcut in `is_long_term` must agree with the shared
    /// classifier on every pair of days, leap days included.
    #[test]
    fn the_year_gap_settles_most_holding_periods() {
        let days: Vec<chrono::NaiveDate> = chrono::NaiveDate::from_ymd_opt(2027, 1, 1)
            .unwrap()
            .iter_days()
            .take(366 * 4)
            .collect();
        let date = |d: &chrono::NaiveDate| {
            use chrono::Datelike;
            ymd(d.year(), d.month(), d.day())
        };
        for acquired in days.iter().step_by(3).chain(days.iter().filter(|d| {
            use chrono::Datelike;
            d.month() <= 3
        })) {
            for sold in &days {
                assert_eq!(
                    is_long_term(date(acquired), date(sold)),
                    tax::us::cap_gains::classify_holding_period(*acquired, *sold)
                        == tax::us::cap_gains::GainCharacter::LongTerm,
                    "{acquired} to {sold}"
                );
            }
        }
    }

    fn lot(qty: f64, basis: f64, acquired: Date) -> RuntimeLot {
        RuntimeLot {
            fund_history: None,
            price_weight: 1.0,
            id: LotId::new(),
            symbol: Symbol::new("STOCKS"),
            quantity: qty,
            basis: crate::portfolio_state::acquired_basis(basis, 0.73),
            acquired_at: acquired,
            purchased_at: None,
            asset_class: AssetClass::Equity,
        }
    }

    /// Build a single [`Sleeve`] with `value` and `lots`. Realization now
    /// operates per sleeve (ADR 0043 Phase 3), so the tests construct the
    /// sleeve directly instead of a whole `RuntimeAccount`.
    fn sleeve(value: f64, lots: Vec<RuntimeLot>) -> Sleeve {
        Sleeve::new(value, lots)
    }

    #[test]
    fn selected_lots_preserve_exact_instructions_quotes_and_tax_facts() {
        let mut old = lot(10., 110., ymd(2020, 1, 1));
        old.basis.ca_per_unit = 150.;
        old.purchased_at = Some(ymd(2020, 1, 1));
        let mut young = lot(10., 150., ymd(2026, 1, 1));
        young.price_weight = 2.;
        young.basis.ca_per_unit = 250.;
        let other = lot(50., 5., ymd(2020, 1, 1));
        let s = sleeve(8000., vec![old.clone(), young.clone(), other]);
        let before = s.clone();
        let instructions = [
            LotDecrement {
                lot_id: young.id,
                shares: 4.,
            },
            LotDecrement {
                lot_id: old.id,
                shares: 3.,
            },
        ];
        let result = realize_selected_lots_at_fx(&s, &instructions, ymd(2026, 6, 1), 0.5).unwrap();
        assert_eq!(s.lots, before.lots);
        assert_eq!(s.value(), before.value());
        assert_eq!(result.sells.len(), 2);
        assert_eq!(
            result.decrements,
            vec![instructions[1].clone(), instructions[0].clone()]
        );
        assert_eq!(result.sells[0].unit_proceeds, 100.);
        assert_eq!(result.sells[1].unit_proceeds, 200.);
        assert_eq!(result.sells[0].tax.purchased_at, old.purchased_at);
        assert_eq!(result.sells[0].tax.us_gain, -30.);
        assert_eq!(result.sells[1].tax.us_gain, 200.);
        assert_eq!(result.sells[0].tax.us_facet, TaxFacet::RealizedLTCGUS);
        assert_eq!(result.sells[1].tax.us_facet, TaxFacet::RealizedSTCGUS);
        assert_eq!(
            result
                .income
                .iter()
                .find(|l| l.facet == TaxFacet::RealizedGainCA)
                .unwrap()
                .amount,
            750.
        );
        let reversed = [instructions[1].clone(), instructions[0].clone()];
        assert_eq!(
            result,
            realize_selected_lots_at_fx(&s, &reversed, ymd(2026, 6, 1), 0.5).unwrap()
        );
    }

    #[test]
    fn explicit_proportional_instructions_use_identical_realization_accounting() {
        let s = sleeve(
            2000.,
            vec![
                lot(10., 110., ymd(2020, 1, 1)),
                lot(10., 80., ymd(2026, 1, 1)),
            ],
        );
        let at = ymd(2026, 6, 1);
        for fraction in [0.125, 0.5, 1.] {
            let instructions: Vec<_> = s
                .lots
                .iter()
                .map(|lot| LotDecrement {
                    lot_id: lot.id,
                    shares: lot.quantity * fraction,
                })
                .collect();
            assert_eq!(
                realize_selected_lots_at_fx(&s, &instructions, at, 0.73).unwrap(),
                realize_taxable_withdrawal_at_fx(&s, s.value() * fraction, at, 0.73)
            );
        }
    }

    #[test]
    fn invalid_selected_instructions_cannot_produce_a_partial_receipt() {
        let s = sleeve(1000., vec![lot(10., 110., ymd(2020, 1, 1))]);
        let at = ymd(2026, 6, 1);
        let valid = LotDecrement {
            lot_id: s.lots[0].id,
            shares: 1.,
        };
        for shares in [0., -1., 11., f64::NAN, f64::INFINITY] {
            let bad = LotDecrement {
                shares,
                ..valid.clone()
            };
            assert!(realize_selected_lots_at_fx(&s, std::slice::from_ref(&bad), at, 0.73).is_err());
            assert!(realize_selected_lots_at_fx(&s, &[valid.clone(), bad], at, 0.73).is_err());
        }
        let absent = LotDecrement {
            lot_id: LotId::new(),
            ..valid.clone()
        };
        assert!(realize_selected_lots_at_fx(&s, &[valid.clone(), absent], at, 0.73).is_err());
        assert!(
            realize_selected_lots_at_fx(&s, &[valid.clone(), valid.clone()], at, 0.73).is_err()
        );
        for fx in [0., -1., f64::NAN, f64::INFINITY] {
            assert!(realize_selected_lots_at_fx(&s, std::slice::from_ref(&valid), at, fx).is_err());
        }
        assert_eq!(s.lots[0].quantity, 10.);
        assert_eq!(s.value(), 1000.);
    }

    #[test]
    fn weighted_prices_preserve_sale_quantities_and_native_gains() {
        let mut a = lot(100., 120., ymd(2020, 1, 1));
        a.price_weight = 100.;
        a.basis.ca_per_unit = 130.;
        let mut b = lot(1., 500., ymd(2026, 1, 1));
        b.price_weight = 1000.;
        b.basis.ca_per_unit = 600.;
        let s = sleeve(11_000., vec![a, b]);
        let sale = realize_taxable_withdrawal_at_fx(&s, 1100., ymd(2026, 6, 1), 1.);
        assert_eq!(
            (sale.sells[0].quantity, sale.sells[0].unit_proceeds),
            (10., 100.)
        );
        assert_eq!(
            (sale.sells[1].quantity, sale.sells[1].unit_proceeds),
            (0.1, 1000.)
        );
        for (facet, expected) in [
            (TaxFacet::RealizedLTCGUS, -200.),
            (TaxFacet::RealizedSTCGUS, 50.),
            (TaxFacet::RealizedGainCA, -260.),
        ] {
            assert!(
                (sale
                    .income
                    .iter()
                    .find(|l| l.facet == facet)
                    .unwrap()
                    .amount
                    - expected)
                    .abs()
                    < 1e-9
            );
        }
    }

    #[test]
    fn individual_losses_survive_zero_net_income_and_source_lot_removal() {
        let mut loss = lot(100., 102., ymd(2020, 1, 1));
        loss.symbol = Symbol::new("A");
        loss.purchased_at = Some(ymd(2026, 5, 20));
        loss.basis.ca_per_unit = 202.;
        let mut gain = lot(100., 98., ymd(2020, 1, 1));
        gain.symbol = Symbol::new("B");
        gain.basis.ca_per_unit = 198.;
        let mut s = sleeve(20_000., vec![loss, gain]);
        let receipt = realize_taxable_withdrawal_at_fx(&s, s.value(), ymd(2026, 6, 1), 0.5);
        assert!(receipt.income.is_empty());
        // The source ledger may be drained/coalesced before a later purchase.
        s.lots.clear();
        let sold = &receipt.sells[0];
        assert_eq!(sold.quantity, 100.);
        assert_eq!(sold.unit_proceeds, 100.);
        assert_eq!(sold.tax.symbol.as_str(), "A");
        assert_eq!(sold.tax.us_gain, -200.);
        assert_eq!(sold.tax.ca_gain, -200.);
        assert_eq!(sold.tax.us_facet, TaxFacet::RealizedLTCGUS);
        assert_eq!(sold.tax.acquired_at, ymd(2020, 1, 1));
        assert_eq!(sold.tax.purchased_at, Some(ymd(2026, 5, 20)));
        let winner = &receipt.sells[1];
        assert_eq!(winner.tax.symbol.as_str(), "B");
        assert_eq!(winner.tax.us_gain, 200.);
        assert_eq!(winner.tax.ca_gain, 200.);
        assert_eq!(winner.tax.purchased_at, None);
    }

    #[test]
    fn partial_sale_facts_reconcile_each_native_tax_bucket() {
        let mut old = lot(100., 102., ymd(2020, 1, 1));
        old.basis.ca_per_unit = 190.;
        let mut anniversary = lot(100., 98., ymd(2025, 6, 1));
        anniversary.basis.ca_per_unit = 210.;
        let s = sleeve(20_000., vec![old, anniversary]);
        let receipt = realize_taxable_withdrawal_at_fx(&s, 2000., ymd(2026, 6, 1), 0.5);
        assert_eq!(receipt.sells[0].quantity, 10.);
        assert_eq!(receipt.sells[0].tax.us_gain, -20.);
        assert_eq!(receipt.sells[0].tax.ca_gain, 100.);
        assert_eq!(receipt.sells[1].quantity, 10.);
        assert_eq!(receipt.sells[1].tax.us_facet, TaxFacet::RealizedSTCGUS);
        assert_eq!(receipt.sells[1].tax.us_gain, 20.);
        assert_eq!(receipt.sells[1].tax.ca_gain, -100.);
        for facet in [
            TaxFacet::RealizedLTCGUS,
            TaxFacet::RealizedSTCGUS,
            TaxFacet::RealizedGainCA,
        ] {
            let detailed: f64 = receipt
                .sells
                .iter()
                .map(|sale| {
                    if facet == TaxFacet::RealizedGainCA {
                        sale.tax.ca_gain
                    } else if facet == sale.tax.us_facet {
                        sale.tax.us_gain
                    } else {
                        0.
                    }
                })
                .sum();
            let netted: f64 = receipt
                .income
                .iter()
                .filter(|line| line.facet == facet)
                .map(|line| line.amount)
                .sum();
            assert_eq!(detailed, netted);
        }
    }

    #[test]
    fn gift_selection_and_remaining_gain_ignore_share_split_convention() {
        let mut a = lot(100., 20., ymd(2020, 1, 1));
        a.price_weight = 100.; // 80% embedded gain; preferred for a gift.
        let mut b = lot(10., 800., ymd(2020, 1, 1));
        b.price_weight = 1000.; // Only 20%, despite more gain per share.
        let original = sleeve(20_000., vec![a, b]);
        let mut split = original.clone();
        let a = &mut split.lots[0];
        a.quantity *= 10.;
        a.price_weight /= 10.;
        a.basis.us_per_unit /= 10.;
        a.basis.ca_per_unit /= 10.;
        for (s, quantity) in [(&original, 50.), (&split, 500.)] {
            let (decrements, fmv) = transfer_inkind_highest_gain(s, 5000.);
            assert_eq!(fmv, 5000.);
            assert_eq!(decrements.len(), 1);
            assert_eq!(decrements[0].lot_id, original.lots[0].id);
            assert_eq!(decrements[0].shares, quantity);
            let remaining = sleeve_after_inkind(s, fmv, &decrements);
            let sale = realize_taxable_withdrawal_at_fx(
                &remaining,
                remaining.value(),
                ymd(2026, 6, 1),
                0.73,
            );
            let us = sale
                .income
                .iter()
                .find(|l| l.facet == TaxFacet::RealizedLTCGUS)
                .unwrap()
                .amount;
            assert!((us - 6000.).abs() < 1e-8); // $4k from A, $2k from B.
            let ca = sale
                .income
                .iter()
                .find(|l| l.facet == TaxFacet::RealizedGainCA)
                .unwrap()
                .amount;
            assert!((ca - 6000. / 0.73).abs() < 1e-8);
        }
    }

    #[test]
    fn same_sale_has_us_loss_and_cad_gain_and_later_fx_changes_only_cad_proceeds() {
        let mut holding = lot(100.0, 120.0, ymd(2017, 1, 3));
        holding.basis.ca_per_unit = 130.0;
        let s = sleeve(10_000.0, vec![holding]);
        let gain = |fx, facet| {
            realize_taxable_withdrawal_at_fx(&s, 5_000.0, ymd(2026, 9, 4), fx)
                .income
                .iter()
                .filter(|i| i.facet == facet)
                .map(|i| i.amount)
                .sum::<f64>()
        };
        assert_eq!(gain(0.5, TaxFacet::RealizedLTCGUS), -1000.0);
        assert_eq!(gain(0.5, TaxFacet::RealizedGainCA), 3500.0);
        assert_eq!(gain(1.0, TaxFacet::RealizedLTCGUS), -1000.0);
        assert_eq!(gain(1.0, TaxFacet::RealizedGainCA), -1500.0);
    }

    #[test]
    fn newly_acquired_cost_has_no_gain_at_purchase_fx() {
        let mut holding = lot(100.0, 100.0, ymd(2026, 9, 4));
        holding.basis = crate::portfolio_state::acquired_basis(100.0, 0.5);
        let s = sleeve(10_000.0, vec![holding]);
        assert!(
            realize_taxable_withdrawal_at_fx(&s, 5000.0, ymd(2026, 9, 4), 0.5)
                .income
                .is_empty()
        );
        let r = realize_taxable_withdrawal_at_fx(&s, 5000.0, ymd(2026, 9, 5), 1.0);
        assert_eq!(
            r.income,
            vec![IncomeLine {
                facet: TaxFacet::RealizedGainCA,
                amount: -5000.0
            }]
        );
    }

    #[test]
    fn leap_holding_period_boundaries_use_shared_tax_rule() {
        for (acquired, anniversary, first_long_term) in [
            (ymd(2024, 2, 29), ymd(2025, 2, 28), ymd(2025, 3, 1)),
            (ymd(2023, 3, 1), ymd(2024, 3, 1), ymd(2024, 3, 2)),
            (ymd(2031, 2, 28), ymd(2032, 2, 28), ymd(2032, 2, 29)),
        ] {
            assert!(!is_long_term(acquired, anniversary));
            assert!(is_long_term(acquired, first_long_term));
        }
    }

    // --- panic-safety: degenerate withdrawal input (2ox) ---------------------

    // --- ADR 0094 in-kind charitable gift -----------------------------------

    #[test]
    fn inkind_gift_selects_highest_gain_lots_and_realizes_no_income() {
        // Sleeve value $60k, two 100-sh lots at synthetic price $300/sh:
        //   lot A basis $100 (gain $200/sh), lot B basis $250 (gain $50/sh).
        // Gift $9,000 in-kind → 30 sh, all from the higher-gain lot A.
        let a = lot(100.0, 100.0, ymd(2020, 1, 1));
        let b = lot(100.0, 250.0, ymd(2020, 1, 1));
        let a_id = a.id;
        let s = sleeve(60_000.0, vec![a, b]);
        let (decs, fmv) = transfer_inkind_highest_gain(&s, 9_000.0);
        assert!((fmv - 9_000.0).abs() < 1e-6, "fmv={fmv}");
        assert_eq!(decs.len(), 1, "gift only the highest-gain lot: {decs:?}");
        assert_eq!(decs[0].lot_id, a_id);
        assert!((decs[0].shares - 30.0).abs() < 1e-9, "{decs:?}");
        // The helper emits NO income — a gift recognizes no gain (the return
        // type carries only decrements, by construction).
    }

    #[test]
    fn inkind_gift_capped_at_sleeve_value() {
        let s = sleeve(60_000.0, vec![lot(100.0, 100.0, ymd(2020, 1, 1))]);
        let (decs, fmv) = transfer_inkind_highest_gain(&s, 99_999.0);
        assert!((fmv - 60_000.0).abs() < 1e-6, "fmv capped at value: {fmv}");
        assert!((decs[0].shares - 100.0).abs() < 1e-9);
    }

    #[test]
    fn no_inkind_when_fmv_zero() {
        let s = sleeve(60_000.0, vec![lot(100.0, 100.0, ymd(2020, 1, 1))]);
        let (decs, fmv) = transfer_inkind_highest_gain(&s, 0.0);
        assert!(decs.is_empty());
        assert_eq!(fmv, 0.0);
    }

    use proptest::prelude::*;

    proptest! {}
}
