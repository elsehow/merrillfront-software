//! `PortfolioState` — per-path live state maintained by `MCRunner` between
//! turns. Read through `view.portfolio()` by strategies; written by the
//! runner after each turn via `Strategy::fold_portfolio`.
//!
//! Per [ADR 0004 § Live state](../../../docs/architecture/decisions/0004-view-layer.md):
//! this is the live-state escape hatch from the otherwise lazy-projection
//! View layer. PortfolioState is held by value (not behind `OnceCell`)
//! because it mutates per turn; lazy projections handle quantities that
//! are stable within a turn.
//!
//! ## Multi-account migration window (v2.0.0)
//!
//! Per merrillfront-3tw, this type is being widened from a 2-scalar
//! (`balance` + `stock_fraction`) shape into a per-account, lot-aware
//! map of [`RuntimeAccount`]s keyed by [`AccountId`]. Production
//! construction at sim-start is via [`PortfolioState::from_holdings`],
//! projecting from the canonical [`portfolio::Holdings`] snapshot.
//!
//! Until strategies migrate to the per-account API (Tasks 15-17 in the
//! v2.0.0 epic), `self.balance` and `self.stock_fraction` are retained as
//! **public, cached** fields that mirror the aggregate-across-accounts
//! view. They are kept in sync with [`Self::accounts`] by every mutator
//! defined on this type ([`Self::new`], [`Self::from_holdings`]), and by
//! the runner's `fold_portfolio` plumbing (strategies overwrite the cache
//! fields directly in their `fold_portfolio` impls today).
//!
//! ### Invariant
//!
//! At all times after construction:
//!
//! * `self.balance == sum(account.balance for account in self.accounts)`
//! * `self.stock_fraction == wealth_weighted_stock_fraction(self.accounts)`,
//!   defined as `sum(account.balance * account.stock_fraction) / sum(account.balance)`,
//!   or `0.0` if `self.balance <= 0.0` (avoids NaN).
//!
//! These caches are redundant once strategies use per-account accessors;
//! they exist only to keep the workspace green during the migration window.
//!
//! Runtime form uses f64 + f32 + f64 lot quantities per ADR 0006 (hot-path
//! carve-out; Decimal-roundtripped at View boundaries).

use crate::withdrawal_sourcing::SleevePriority;
use domain::account_type::AccountType;
use domain::asset_class::AssetClass;
use domain::currency::{CAD, Currency, CurrencyFacet, ExchangeRate, USD, convert};
use domain::id::{AccountId, LotId};
use domain::symbol::Symbol;
use domain::time::Date;
use portfolio::{Account, AccountHoldings, Holdings, LotBasis};
use rust_decimal::prelude::ToPrimitive;
use std::collections::BTreeMap;

mod accounting_flow;
pub mod archive;
mod bound;
pub mod cad_cash;
pub mod cash;
pub mod consumption;
mod currency_cash;
mod fund_history;
pub mod funding;
mod hedge_bucket;
pub mod investment_income;
mod ownership;
pub mod purchases;
mod quotes;
mod sleeve;
pub(crate) use quotes::PricingUnits;
pub use sleeve::Sleeve;
mod premiums;
pub(crate) mod proved;
pub use proved::{LotCensus, ProvedStats};
mod tax_arrears;
pub(crate) mod wash_sale;
pub use hedge_bucket::EssentialFirstDraw;
pub use wash_sale::MatchedShares as ReplacementSegment;
use wash_sale::ReplacementJournal;
pub use wash_sale::UsReplacementTreatment;
pub use wash_sale::inheritance::{InheritedLossWindow, SPOUSAL_DEATH_LOSS_CONVENTION};
pub use wash_sale::spousal::{
    MATCHING_CONTRACT as US_REPLACEMENT_MATCHING_CONTRACT, SPOUSE_IRA_ASSUMPTION,
    Status as UsReplacementStatus,
};
pub use wash_sale::unknown_history::{
    CanadianFinalizationBlocker, CanadianFinalizationMode, CanadianFinalizationStatus,
    CanadianPropertyBlocker,
};

pub(crate) fn acquired_basis(price_usd: f64, cad_to_usd: f64) -> LotBasis<f64> {
    LotBasis {
        us_per_unit: price_usd,
        ca_per_unit: price_usd / cad_to_usd,
    }
}

/// Whether an account's synthetic units keep a constant price: a cash
/// account's and a life-insurance cash value's do not grow with the market.
fn constant_priced(account_type: AccountType) -> bool {
    matches!(
        account_type,
        AccountType::InsuranceCashValue | AccountType::Cash
    )
}

/// The symbol of the synthetic units an account of `account_type` holds in
/// its sleeve of `class`. Units that keep a constant price are a security of
/// their own ([`domain::asset_class::CASH_STOCKS`], `CASH_BONDS`), not the
/// market's units, whose price grows: one security, one price.
fn synthetic_symbol(class: AssetClass, account_type: AccountType) -> Symbol {
    let constant = constant_priced(account_type);
    Symbol::new(match (class, constant) {
        (AssetClass::Bond, false) => "SYNTH_BONDS",
        (_, false) => "SYNTH_STOCKS",
        (AssetClass::Bond, true) => domain::asset_class::CASH_BONDS,
        (_, true) => domain::asset_class::CASH_STOCKS,
    })
}

fn reference_cad_usd() -> f64 {
    domain::currency::REFERENCE_CAD_USD
        .to_f64()
        .expect("reference FX is finite")
}

/// Per-path portfolio state: cached aggregate scalars plus the per-account
/// breakdown projected from [`Holdings`].
///
/// See module docs for the cache invariant. `accounts` is private to enforce
/// that mutations go through constructors / `fold_portfolio` which keep
/// the cache in sync.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct PortfolioState {
    /// Cached total balance across all accounts. Kept in sync with
    /// [`Self::accounts`] by [`Self::new`] / [`Self::from_holdings`] and
    /// by the runner-driven `fold_portfolio` flow. Strategies read this
    /// as the "total household wealth" scalar.
    ///
    /// Migration-window cache; redundant once strategies use per-account
    /// accessors (v2.0.0 Tasks 15-17). Public field for source-compatible
    /// migration from the prior scalar shape.
    pub balance: f64,
    /// Cached wealth-weighted total-portfolio stock fraction (0..1).
    /// Same migration-window rationale as [`Self::balance`]. f32 to match
    /// upstream TPAW's emission shape.
    pub stock_fraction: f32,
    /// Multi-account live state. Built either via
    /// [`Self::from_holdings`] (canonical sim-start path) or via the
    /// single-account [`Self::new`] constructor (migration shim that wraps
    /// the scalar args in one auto-created `AccountId`).
    accounts: BTreeMap<AccountId, RuntimeAccount>,
    /// Realized CAD→USD path rate used to value `CurrencyFacet::Cad` accounts
    /// in the USD numéraire (ADR 0068 §2). `None` ⇒ parity (1 CAD = 1 USD) —
    /// the pre-ADR behavior, so an all-`Usd` portfolio (every golden) sums
    /// byte-identically regardless of this field. Mirrors
    /// [`cashflow::CashflowView`]'s `cad_to_usd: Option<ExchangeRate<CAD, USD>>`:
    /// when `Some`, it is the path-realized CAD→USD multiplier derived from
    /// `SYNTH_CADUSD` (`cad_to_usd_rate_from_level`, i.e. `1 / cad_usd_level`).
    /// The aggregate cache ([`Self::balance`]) is recomputed in this numéraire,
    /// so [`Self::total_balance`] reads it back already converted. The runner
    /// supplies the per-turn rate via [`Self::set_cad_to_usd`] when a CAD
    /// account exists (the FX-hedge bucket / CAD annuity consumers); USD-only
    /// households never set it.
    cad_to_usd: Option<ExchangeRate<CAD, USD>>,
    tax_fx_pinned: bool,
    /// Distribution receipts created at growth, before rebalancing can change
    /// the paying account's holdings. Drained once by either native runner.
    investment_income: Vec<investment_income::InvestmentIncomeReceipt>,
    /// Whole funds and credited contracts already include their own complete
    /// return. Exclude generic dividends/residuals and preserve their internal
    /// allocation on withdrawal. Installed before the native cashflow fold.
    independent_market_accounts: std::collections::BTreeSet<AccountId>,
    basis_price_level: crate::inflation::AccountingPriceLevel,
    /// Which sleeve funds this turn's net draw (tk mj9r9k). Runner-supplied
    /// per turn via [`Self::set_sleeve_priority`], exactly like
    /// [`Self::cad_to_usd`] above: sourcing is a property of the SIM's
    /// withdrawal mechanics, not of the strategy, so it rides the live state
    /// the runner already owns rather than the per-turn `AccountFold` every
    /// strategy constructs.
    ///
    /// [`SleevePriority::ProRata`] (the `Default`) is the pre-Estrada model —
    /// both sleeves scale by the same factor — so every golden and Layer-1
    /// parity fixture stays byte-identical while this is unset.
    sleeve_priority: SleevePriority,
    /// Typed receipt of the most recent [`Self::fold_accounts`] call (t1zb):
    /// the attributed withdrawal dollars that landed on NO account because
    /// their `AccountId` was unknown to this state — e.g. the FX-hedge
    /// bucket's covered-essential slice, attributed by the overlay but
    /// DETACHED before the base fold runs. `0.0` on the single-account
    /// (scalar-absorb) and empty-attribution paths, where every attributed
    /// dollar is absorbed in aggregate. The hedge overlay reads this to size
    /// its credit-back EXACTLY: a slice the fold never debited must never be
    /// refunded (pre-t1zb the silent skip + full credit MINTED the covered
    /// essential every covered turn on multi-account households).
    ///
    /// Per-turn scratch — overwritten by every `fold_accounts` call, never
    /// accumulated.
    unapplied_attribution: f64,
    /// Prepared consumption sales. Some(empty) distinguishes a fold that needed
    /// no asset sale from legacy/mock strategies that never fold accounts.
    /// Cleared at turn start, consumed once by the post-fold tax emitter. Multiple
    /// folds (cashflow then growth) retain the same turn's receipts.
    consumption_withdrawals: Option<Vec<(AccountId, crate::realization::AccountWithdrawal)>>,
    charitable_inkind_remaining: f64,
    /// The scalar single-account fold temporarily includes expenses assigned
    /// to a detached cash sleeve. Its overlay refunds these value-only debits;
    /// they are not sales or new acquisition basis.
    consumption_refund: Option<(AccountId, f64, f64)>,
    /// Runner-owned cash buffer sleeve (ADR 0087, tk 2hywhh). `None` ⇒ no buffer
    /// is held: income reconciles straight into equity/bond exactly as before
    /// (the byte-identical `N=0` identity). `Some` ⇒ [`Self::accounts`] holds a
    /// `Cash` account (`account_id`), either a legacy overlay or bound currency
    /// custody preserving its owner and historical cost, that income
    /// credits up to `target` before reconciling the remainder into the
    /// investment sleeves, and that the annual tax settlement drains cash-first
    /// instead of selling appreciated lots (rtc6sq channel B). Installed by
    /// [`Self::install_cash_buffer`] or [`Self::install_bound_cash_buffer`].
    cash_buffer: Option<CashBufferState>,
    /// Per-lot losses and consumed acquisition quantities. Still gated pending
    /// complete household history, property identity and tax-basis treatment.
    replacement_journal: ReplacementJournal,
    usd_cash_book: Option<tax::ca::currency::usd_cash::Book>,
    cad_cash_book: Option<cad_cash::InvestmentCash>,
    /// The owned-home net-worth position (ADR 0074 Decision 3, inc3 Step B).
    /// `None` ⇒ the household owns no home ⇒ [`Self::net_worth_f64`] equals
    /// [`Self::balance_f64`] and every golden is byte-identical. Set each turn by
    /// the housing overlay (Step C); deliberately OUTSIDE [`Self::accounts`] so a
    /// (large, illiquid) home never enters the investable aggregate TPAW spends
    /// against. See [`HousingPosition`].
    housing: Option<HousingPosition>,
    pub(crate) housing_receipt: Option<crate::housing_accounting::HousingReceipt>,
    pub(crate) housing_book: Option<crate::housing_accounting::Book>,
    funding_policy: funding::FundingPolicy,
    /// Assessed but unpaid nominal USD obligations. Assessment/loss banks settle
    /// once; actual payments reduce this ledger, including in later years.
    tax_arrears: Vec<tax_arrears::NominalTaxArrear>,
    /// What this turn's insurance premiums left unpaid, in USD, because the
    /// accounts that may pay them held too little (see `premiums`). Reset at
    /// each turn's payment stage; the policies read it the next turn.
    unpaid_premiums: f64,
    /// What this turn's spending left unpaid, in USD, because the accounts
    /// asked to pay it held too little once the month's pay was spent (see
    /// `consumption`), in whole cents. Reset when the turn's consumption fold
    /// begins; the runner logs it after the fold, and scoring reads the
    /// spending as paid.
    unpaid_spending: f64,
    /// The proved books, when a runner asks for them, and the census of the
    /// path's lots: measurement only (`proved`). Nothing reads them back.
    proved: proved::Beside,
}

/// Cash reserve policy and refill destination. Native household coverage counts
/// existing eligible currency accounts without moving their custody. The legacy
/// policy uses only its designated sleeve. `None` means no reserve policy.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct CashBufferState {
    /// The refill destination in [`PortfolioState::accounts`].
    pub account_id: AccountId,
    /// Buffer target in USD numéraire (resolved by the caller from `N months ×
    /// monthly essential spend`, the blunt static form of ADR 0087).
    pub target: f64,
    /// Target and refill currency, always USD on the native route. Existing
    /// CAD cash can satisfy household coverage at the current shared FX.
    pub currency: CurrencyFacet,
    #[serde(default)]
    pub coverage: CashReserveCoverage,
}

/// Which existing balances satisfy a reserve; this never transfers custody.
#[derive(Debug, Default, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CashReserveCoverage {
    #[default]
    DesignatedAccount,
    EligibleHouseholdCash,
}

/// The owned-home net-worth position (ADR 0074 Decision 3, v4 inc3 Step B) — the
/// system's first SIGNED position. A real-property asset and the mortgage that
/// finances it, carried OUTSIDE the investable equity/bond accounts: the home is
/// not spendable wealth (you cannot draw rent or a withdrawal from it), so it
/// must NOT inflate [`PortfolioState::balance`] / [`PortfolioState::balance_f64`]
/// — the aggregate TPAW plans spending and allocation against — yet it IS part of
/// the estate, so it DOES enter [`PortfolioState::net_worth_f64`] (terminal
/// wealth / bequest / the net-worth snapshot). `None` everywhere the household
/// owns no home ⇒ `net_worth_f64 == balance_f64`, byte-identical to the pre-inc3
/// engine.
///
/// Both magnitudes are CAD (a Vancouver home + a CAD mortgage); the net-worth
/// read converts `home − mortgage` to the USD numéraire at the path-realized
/// `cad_to_usd` rate, exactly as a `Cad` account's balance is valued. The values
/// are SET each turn by the housing overlay (Step C: it reads `SYNTH_HOUSE_CAPGAIN`
/// for the home and the `Mortgage` amortization schedule for the balance, then
/// pushes the projected pair) — this struct is a dumb store, so the loan
/// semantics stay in one place (the overlay) and no crate cycle is introduced.
#[derive(Debug, Clone, Copy, PartialEq, Default, serde::Serialize, serde::Deserialize)]
pub struct HousingPosition {
    /// Current market value of the owned home, in CAD (≥ 0).
    pub home_value_cad: f64,
    /// Outstanding mortgage principal owed, in CAD (≥ 0 magnitude). Net home
    /// equity is `home_value_cad − mortgage_balance_cad`, which goes NEGATIVE when
    /// the home is underwater — the signed contribution the audit exists for.
    pub mortgage_balance_cad: f64,
}

impl HousingPosition {
    /// Net home equity in CAD: `home_value − mortgage_balance` (signed — negative
    /// when underwater).
    pub fn equity_cad(&self) -> f64 {
        self.home_value_cad - self.mortgage_balance_cad
    }

    /// Net home equity converted to the USD numéraire at the realized CAD→USD
    /// `rate` (mirrors [`RuntimeAccount::balance_in_numeraire`]). `None` ⇒ parity
    /// (1 CAD = 1 USD), the pre-ADR-0068 behaviour. Sign-preserving: an underwater
    /// home contributes a negative numéraire value.
    pub fn equity_in_numeraire(&self, rate: Option<ExchangeRate<CAD, USD>>) -> f64 {
        match rate {
            Some(rate) => {
                let cad = Currency::<CAD>::from_f64(self.equity_cad());
                convert(cad, rate).to_f64_lossy()
            }
            None => self.equity_cad(),
        }
    }
}

impl Sleeve {
    /// Weighted units backing this sleeve's current common price scale.
    /// Security-specific returns change price weights, never share counts.
    pub fn pricing_units(&self) -> f64 {
        // Replacement accounting can split one holding into many differently
        // sized lots. Compensated summation keeps the common quote from moving
        // merely because those same units are fragmented or reordered. The
        // custody ledger and its withdrawal tolerance remain unchanged.
        self.lots
            .iter()
            .fold(quotes::PricingUnits::default(), |sum, lot| {
                sum.adding(lot.quantity * lot.price_weight)
            })
            .total()
    }

    /// Credit `amount` tax-free dollars into this sleeve, minting one fresh
    /// zero-embedded-gain lot at the sleeve's CURRENT synthetic price so the
    /// existing lots — and their unrealized gain — survive (c5dw2x /
    /// ADR 0075; pre-fix the whole sleeve was reseeded basis==value, a full
    /// basis step-up on every credit).
    ///
    /// - Live sleeve (`value > 0`, shares > 0): mint `quantity = amount /
    ///   price` at `basis_per_unit = price` — the post-credit synthetic
    ///   price is unchanged and the new dollars carry zero gain.
    /// - Empty sleeve: reuse the property's retained quote; only a previously
    ///   unseen synthetic property starts at the `synth_sleeves` price.
    /// - Drained-lots edge (`value > 0`, no shares — ADR 0041 §1): credit
    ///   the value only; the sleeve stays in its priceless untaxed-drawdown
    ///   regime rather than minting at an undefined price.
    fn credit_minting_lot(
        &mut self,
        amount: f64,
        at: Date,
        ac: AssetClass,
        sym: &str,
        cad_to_usd: f64,
    ) {
        if amount <= 0.0 {
            return;
        }
        let shares = self.pricing_units();
        let source_quote = (self.value() <= 0. || shares > 0.).then(|| {
            let (price, weight) = self.purchase_quote(sym);
            price / weight
        });
        if self.value() > 0.0 && shares > 0.0 {
            let (price, weight) = self.purchase_quote(sym);
            self.lots.push(RuntimeLot {
                fund_history: Some(tax::us::fund_loss::CashCapitalHistory::new(at)),
                price_weight: weight,
                id: LotId::new(),
                symbol: Symbol::new(sym),
                quantity: amount / price,
                basis: acquired_basis(price, cad_to_usd),
                acquired_at: at,
                purchased_at: Some(at),
                asset_class: ac,
            });
            self.set_value(self.value() + amount);
            self.unheld_quotes.remove(&Symbol::new(sym));
        } else if self.value() <= 0.0 {
            let (price, weight) = self.purchase_quote(sym);
            self.set_value(self.value().max(0.0) + amount);
            self.lots.push(RuntimeLot {
                fund_history: Some(tax::us::fund_loss::CashCapitalHistory::new(at)),
                price_weight: weight,
                id: LotId::new(),
                symbol: Symbol::new(sym),
                quantity: self.value() / price,
                basis: acquired_basis(price, cad_to_usd),
                acquired_at: at,
                purchased_at: Some(at),
                asset_class: ac,
            });
            self.unheld_quotes.remove(&Symbol::new(sym));
        } else {
            // value > 0 with no shares: ADR 0041 §1 untaxed-drawdown regime.
            self.set_value(self.value() + amount);
        }
        if let Some(price) = source_quote {
            self.reconcile_source_quote(price)
                .expect("purchase preserves its source quote");
        }
    }

    /// Test-only scalar averaging reference from the original lot model.
    /// Its linear gain identities do not establish replacement-loss matching
    /// equivalence. Production uses RuntimeAccount's adjacent exact cohorts.
    #[cfg(test)]
    fn coalesce_long_term(&mut self, today: Date) {
        self.coalesce_long_term_recording(today, None);
    }

    #[cfg(test)]
    fn coalesce_long_term_recording(&mut self, today: Date, receipts: Option<&mut Vec<LotMerge>>) {
        // Recently acquired replacement shares may already classify as long
        // term. Preserve their identities/capacity until the window closes.
        let mergeable = |lot: &RuntimeLot| {
            crate::realization::is_long_term(lot.acquired_at, today)
                && !lot.purchased_at.is_some_and(|at| {
                    tax::replacement_window::Window::STATUTORY.contains_delta(at.days_until(&today))
                })
        };
        // 1. Drop zero-quantity husks (read-invariant — design §3.1/§5).
        self.lots.retain(|l| l.quantity > 0.0);

        // 2. Fold the long-term candidates: Σq, Σq·b, max(acquired_at), the
        //    first candidate's index. All retained lots have quantity > 0.
        let mut n_candidates = 0usize;
        let mut first: usize = 0;
        let mut q_sum = 0.0f64;
        let mut qb_sum_us = 0.0f64;
        let mut qb_sum_ca = 0.0f64;
        let mut qp_sum = 0.0f64;
        let mut youngest: Option<Date> = None;
        let (mut same_us_basis, mut same_ca_basis, mut same_quote) = (true, true, true);
        for (i, lot) in self.lots.iter().enumerate() {
            if !mergeable(lot) {
                continue;
            }
            if n_candidates == 0 {
                first = i;
            }
            let initial = &self.lots[first];
            same_us_basis &= lot.basis.us_per_unit.to_bits() == initial.basis.us_per_unit.to_bits();
            same_ca_basis &= lot.basis.ca_per_unit.to_bits() == initial.basis.ca_per_unit.to_bits();
            same_quote &= lot.price_weight.to_bits() == initial.price_weight.to_bits();
            n_candidates += 1;
            q_sum += lot.quantity;
            // Coalescing is a same-lot merge, not a realization, so it must
            // preserve BOTH jurisdictions' embedded gain. Accumulate per
            // jurisdiction; an equal-init lot keeps us == ca through the merge
            // (ADR 0096 byte-identity).
            qb_sum_us += lot.quantity * lot.basis.us_per_unit;
            qb_sum_ca += lot.quantity * lot.basis.ca_per_unit;
            qp_sum += lot.quantity * lot.price_weight;
            youngest = Some(match youngest {
                Some(d) if d >= lot.acquired_at => d,
                _ => lot.acquired_at,
            });
        }
        if n_candidates < 2 {
            return;
        }

        if let Some(receipts) = receipts {
            receipts.push(LotMerge {
                sources: self
                    .lots
                    .iter()
                    .filter(|lot| mergeable(lot))
                    .map(|lot| lot.id)
                    .collect(),
                destination: self.lots[first].id,
            });
        }

        // 3. Write the accumulator into the first candidate's slot (keeping
        //    its id/symbol/asset_class), then retain-out the other candidates.
        //    `q_sum > 0` (every candidate has quantity > 0 after step 1).
        {
            let acc = &mut self.lots[first];
            acc.quantity = q_sum;
            // The production caller groups exact-equivalent unit fields.
            // Re-averaging them can introduce a rounding step, turning an
            // unchanged cost/quote into a later artificial gain or loss.
            // Keep those fields verbatim; the aggregate helper still supports
            // weighted reads for its heterogeneous equivalence tests.
            if !same_quote {
                acc.price_weight = qp_sum / q_sum;
            }
            if !same_us_basis {
                acc.basis.us_per_unit = qb_sum_us / q_sum;
            }
            if !same_ca_basis {
                acc.basis.ca_per_unit = qb_sum_ca / q_sum;
            }
            acc.acquired_at = youngest.expect("n_candidates >= 2");
        }
        // The accumulator itself still classifies long-term at `today`
        // (its anniversary has passed), so keep it by index, not by date.
        let mut i = 0usize;
        self.lots.retain(|lot| {
            let keep = i == first || !mergeable(lot);
            i += 1;
            keep
        });
    }
}

/// Identities changed by the shared compaction policy, without a sale or buy.
pub(crate) struct LotMerge {
    pub sources: Vec<domain::id::LotId>,
    pub destination: domain::id::LotId,
}

/// Per-account runtime state: per-sleeve market values + lot ledgers and the
/// account's tax-treatment category. Equity fraction is emergent
/// (`equity.value / balance`) per ADR 0043; it is no longer stored.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct RuntimeAccount {
    pub(crate) lot_selection: crate::lot_selection::LotSelection,
    pub(super) purchase_policy: Option<std::sync::Arc<purchases::PurchasePolicy>>,
    pub(super) cash_growth: cash::CashGrowth,
    /// Equity sleeve (value + backing lots).
    pub equity: Sleeve,
    /// Bond sleeve (value + backing lots).
    pub bond: Sleeve,
    /// Holding currency of this account (ADR 0068 §1), projected from
    /// `portfolio::Account::currency` (← `AccountEvent::Opened`). `Usd` (the
    /// numéraire) for every migration-shim / test constructor and every account
    /// today. A `Cad` account's [`Self::balance`] is its market value in CAD;
    /// [`Self::balance_in_numeraire`] converts it to USD at the realized rate.
    pub currency: CurrencyFacet,
    /// Tax-treatment category of this account, projected from
    /// `portfolio::Account::account_type` (via `AccountProjection`). Drives
    /// the per-account-type realization dispatch in
    /// [`crate::realization`] when a withdrawal is materialized
    /// (merrillfront-meh). Defaults to [`AccountType::Taxable`] for
    /// migration-shim / test constructors that don't carry account
    /// structure.
    pub account_type: AccountType,
    /// OVERLAY-MANAGED marker (mr9h): `true` only for accounts a strategy
    /// overlay creates and owns (today: the FX-hedge CAD/USD cash bucket,
    /// [`Self::hedge_cash`]). Generic funding/deposit pickers (annuity, life,
    /// DI premiums; life proceeds) must EXCLUDE these — an overlay's
    /// earmarked sleeve is not household funding, and a USD-magnitude debit
    /// against a native-CAD balance is a unit error. The overlay addresses
    /// its own account by id and is unaffected.
    pub overlay_managed: bool,
}

/// Per-lot runtime state: identity, instrument, quantity, basis, and
/// acquisition date. Mirrors `portfolio::state::Lot` but with f64 quantity
/// and basis for the MC hot loop (ADR 0006).
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct RuntimeLot {
    /// Cash capital distributions received by this share. Absent on imported
    /// lots until coverage is supplied; never infer zero from a missing ledger.
    #[serde(default)]
    pub fund_history: Option<tax::us::fund_loss::CashCapitalHistory>,
    pub id: LotId,
    pub symbol: Symbol,
    pub quantity: f64,
    /// Per-share price relative to the sleeve's common market scale. Actual
    /// unit proceeds = `sleeve.value / sleeve.pricing_units() * price_weight`.
    /// Returns change this weight, not quantity or total cost. Opening books
    /// may use explicitly normalized shares; this field does not certify that
    /// their units equal brokerage shares or match units in another account.
    pub price_weight: f64,
    /// Per-jurisdiction cost basis (ADR 0096). `us_per_unit == ca_per_unit`
    /// until a §1014 step-up (iem9) or FX/PFIC write diverges them.
    pub basis: LotBasis<f64>,
    /// Tax holding-period start used by the shared gain classifier.
    pub acquired_at: Date,
    /// Actual purchase date, when known; never substitute the tax holding date.
    pub purchased_at: Option<Date>,
    /// Asset class of this lot's sleeve (ADR 0043). Classified at the
    /// seeding boundary from the lot's symbol; defaults to Equity.
    pub asset_class: AssetClass,
}

/// What a death does to one account's lots in each country's books: the
/// decedent's part of each lot that Canada deems sold (`canada`) and that the
/// US steps up (`us`), as each country counts it, from 0 to 1. Zero where the
/// country shelters the account, carries the share over, or counts none of it
/// as the decedent's.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct DeathRebase {
    pub account: AccountId,
    pub canada: f64,
    pub us: f64,
}

/// Inputs to [`PortfolioState::fold_accounts`] — one turn's per-account
/// portfolio update, computed by a strategy's `fold_portfolio` impl.
///
/// A strategy still computes its monolithic aggregate ending balance the
/// way it always has (e.g. TPAW's `single_month_with_rate_recovery`); it
/// then hands the pieces here so `fold_accounts` can write the per-account
/// breakdown and recompute the aggregate cache *from the parts*.
#[derive(Debug, Clone)]
pub struct AccountFold<'a> {
    /// Acquisition date for this turn's saved income.
    pub at: Date,
    /// The strategy's monolithic aggregate ending balance for the turn.
    ///
    /// In the single-account case (every golden fixture) the sole account
    /// absorbs this verbatim, so the recomputed aggregate cache is
    /// byte-identical to the legacy scalar path. Ignored in the
    /// multi-account case, where the aggregate is the sum of the
    /// independently-evolved per-account balances.
    pub aggregate_ending_balance: f64,
    /// Global (total-portfolio) stock fraction from the strategy's
    /// Allocation action. Applied to every account that does not have an
    /// entry in `per_account_stock_fraction`.
    pub stock_fraction: f32,
    /// Per-account stock fraction overrides from `AllocationDecision::per_account`
    /// (merrillfront-eo6). When non-empty, accounts whose `AccountId` appears
    /// here use the mapped fraction; all other accounts fall back to
    /// `stock_fraction`. Empty map → uniform global fraction (migration default).
    pub per_account_stock_fraction: &'a BTreeMap<AccountId, f32>,
    /// Monthly return of the stock-like leg (SYNTH_STOCKS, or STOCKS for
    /// Deguest's PSP).
    pub returns_a: f64,
    /// Monthly return of the bond-like leg (SYNTH_BONDS, or SYNTH_TIPS for
    /// Deguest's GHP).
    pub returns_b: f64,
    /// Total withdrawal across all buckets this turn. Used to split across
    /// accounts only when `attribution` is empty.
    pub withdrawal_total: f64,
    /// Per-account withdrawal attribution from the `WithdrawalDecision`.
    /// Empty → split `withdrawal_total` proportional to post-return
    /// balance (the default-routing fallback; see merrillfront's Task B
    /// for the principled per-account-tax-character fix).
    pub attribution: &'a BTreeMap<AccountId, Currency<USD>>,
    /// Income available this turn. Consumption is netted before new investment;
    /// callers that already pass net flows must set only one side positive.
    pub income: f64,
}

/// Phase-1 output of a pre-fold premium `Sell` (n4fo / ADR 0062 §1) — the pure
/// realization plan produced by [`PortfolioState::pre_fold_sale_plan`] and
/// consumed by the runner: emit the [`Self::realization`] via
/// `emit_taxable_realization` (Sells + LTCG/STCG income + lot-drain), then call
/// [`PortfolioState::apply_pre_fold_sale_debit`] with [`Self::account`],
/// [`Self::asset_class`], and [`Self::proceeds`] to reduce the sleeve value.
#[derive(Debug, Clone, PartialEq)]
pub struct PreFoldSale {
    /// Account the premium was funded from.
    pub account: AccountId,
    /// Which sleeve the sale drew from (classified from the trade symbol).
    pub asset_class: AssetClass,
    /// Dollar proceeds at the synthetic per-sleeve price — the value debit.
    pub proceeds: f64,
    /// Per-lot sells + LTCG/STCG income + decrements (the taxable realization).
    pub realization: crate::realization::Realization,
}

impl PortfolioState {
    /// Give this path proved books of its own, holding its lots as they open,
    /// each account with the owners the replacement journal binds (`proved`).
    /// `realize`: a sale's gains become the books'; otherwise the books only
    /// watch.
    pub fn open_proved_books(&mut self, realize: bool) {
        let level = self.basis_price_level();
        self.proved.open(
            &mut self.accounts,
            &self.replacement_journal,
            realize,
            level,
        );
    }

    pub fn proved_books_open(&self) -> bool {
        self.proved.is_open()
    }

    /// Whether this state was opened from custody on the proved books
    /// (`opening_sales::CustodyBooks::Proved`): they are its cost book, so a
    /// runner opens them, realizing, unless it says otherwise.
    pub fn opened_from_custody(&self) -> bool {
        self.proved.custody.is_some()
    }

    /// Mark this state as opened from custody, each security held or bought
    /// the property `properties` declares it, or its own if none
    /// ([`Self::opened_from_custody`]).
    pub(crate) fn keep_custody_books(&mut self, properties: BTreeMap<Symbol, String>) {
        self.proved.custody = Some(std::sync::Arc::new(properties));
    }

    /// Bring the proved books up to the lots, if this path keeps them, and
    /// give each lot Canada pools its owners' pools' cost per share.
    pub(crate) fn sync_proved_books(&mut self, cause: proved::Cause) {
        // A fold's purchases wait for its sales to be reported; where they
        // were not (the last death's month), they reach the books first.
        self.match_on_proved_books();
        let journal = &self.replacement_journal;
        let owners = journal.account_owners();
        let split_from = |account, lot| journal.split_from(account, lot);
        let level = self.basis_price_level.value();
        let accounts = &mut self.accounts;
        self.proved.with(|books| {
            books.level = level;
            books.sync(accounts, owners, &split_from, cause)
        });
    }

    /// `died`'s death on the proved books, if this path keeps them, each
    /// country's rule as `rulings` names it for each account, the shares
    /// passing to whom `takers` names ([`proved::ProvedBooks::die`]): the
    /// deemed sales' gains, if the books realize.
    pub(crate) fn die_on_proved_books(
        &mut self,
        died: domain::id::MemberId,
        rulings: &BTreeMap<AccountId, [Option<proved::Ruling>; 2]>,
        takers: &BTreeMap<AccountId, proved::Taken>,
        at: Date,
    ) -> Option<Vec<proved::DeemedGain>> {
        let level = self.basis_price_level.value();
        let rate = self.tax_cad_to_usd();
        let accounts = &self.accounts;
        self.proved
            .with(|books| {
                books.level = level;
                let gains = books.die(died, rulings, takers, accounts, rate, at);
                books.realize.then_some(gains)
            })
            .flatten()
    }

    /// Sell `realization`'s lots on the proved books, if this path keeps
    /// them, and give its lines the gains the books report. `drained`:
    /// whether the lots have already given up the sold shares. `valuation`:
    /// the prices the sale was made at, its lines' dollars being in its price
    /// level's units (a spending sale's receipt is emitted after the month's
    /// growth has re-expressed the lots, at the sale point's level).
    pub(crate) fn sell_on_proved_books(
        &self,
        id: AccountId,
        realization: &mut crate::realization::Realization,
        drained: bool,
        at: Date,
        valuation: cashflow::accounting::AccountingValuation,
    ) {
        if self.proved.is_open() {
            let rate = self.tax_cad_to_usd();
            let owners = self.replacement_journal.account_owners().get(&id);
            let level = rust_decimal::prelude::ToPrimitive::to_f64(&valuation.usd_price_level())
                .expect("a price level is a number");
            self.proved.with(|books| {
                books.level = level;
                books.sell(
                    id,
                    self.accounts.get(&id),
                    owners,
                    realization,
                    drained,
                    rate,
                    at,
                )
            });
        }
    }

    /// Who chooses the lots a sale from account `id` takes: the proved
    /// books, if this path keeps them ([`proved::Chooser`]).
    pub(crate) fn lot_chooser(&self, id: AccountId) -> proved::Chooser<'_> {
        match self.accounts.get(&id) {
            Some(account) => proved::Chooser::of(
                &self.proved,
                id,
                (account.account_type, account.overlay_managed),
                self.replacement_journal.account_owners().get(&id),
                self.basis_price_level(),
            ),
            None => proved::Chooser::none(),
        }
    }

    /// Give each gift in kind out of an account on the proved books, if this
    /// path keeps them: its shares leave with their cost, realizing nothing
    /// ([`proved::ProvedBooks::give`]).
    pub(crate) fn give_on_proved_books(
        &self,
        id: AccountId,
        gifts: &[crate::realization::GiftLine],
    ) {
        if gifts.is_empty() {
            return;
        }
        let gifts: Vec<(domain::id::LotId, f64)> = gifts
            .iter()
            .map(|gift| (gift.lot_id, gift.quantity))
            .collect();
        self.proved.with(|books| books.give(id, &gifts));
    }

    /// Split each replacement lot the matches since the last call split, on
    /// the proved books if this path keeps them, and defer into each part
    /// the loss it replaced, as the match was made.
    pub(crate) fn match_on_proved_books(&mut self) {
        let level = self.basis_price_level();
        self.proved
            .take_matches(&mut self.replacement_journal, &self.accounts, level, true);
    }

    /// What the proved books did, if this path kept them.
    pub fn proved_stats(&self) -> Option<ProvedStats> {
        self.proved.with(|books| books.stats())
    }

    /// The most lots this path held at a turn's end.
    pub fn lot_census(&self) -> LotCensus {
        self.proved.census
    }

    pub(crate) fn note_lot_census(&mut self) {
        self.proved.note(&self.accounts);
    }
}

impl PortfolioState {
    /// One liquidation convention for the declared opening book. The supported
    /// highest-US-basis rule applies to USD taxable accounts; sheltered/cash
    /// wrappers keep their existing quantities. Validate before changing any.
    pub fn install_lot_selection(
        &mut self,
        policy: crate::lot_selection::LotSelection,
    ) -> Result<(), &'static str> {
        let taxable = |a: &RuntimeAccount| {
            matches!(
                a.account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            )
        };
        if !policy.is_proportional()
            && self
                .accounts
                .values()
                .any(|a| taxable(a) && a.currency != CurrencyFacet::Usd)
        {
            return Err("highest-US-basis liquidation requires USD taxable accounts");
        }
        for a in self.accounts.values_mut().filter(|a| taxable(a)) {
            a.lot_selection = policy;
        }
        Ok(())
    }
    /// Migration-window single-account constructor. Mirrors the prior
    /// scalar `PortfolioState::new(balance, stock_fraction)` API: wraps
    /// the scalars in one auto-created [`AccountId`] entry and seeds the
    /// aggregate cache fields accordingly.
    ///
    /// Production sim-start goes through [`Self::from_holdings`] instead;
    /// this constructor exists for test fixtures and migration-era call
    /// sites that have not yet been moved to the per-account API
    /// (v2.0.0 Tasks 15-17).
    pub fn new(balance: f64, stock_fraction: f32) -> Self {
        let mut accounts = BTreeMap::new();
        // Migration-shim constructor: no account structure to draw from, so
        // default to Taxable. Production sim-start uses
        // `from_holdings_with_accounts`, which carries real types.
        accounts.insert(
            AccountId::new(),
            RuntimeAccount::from_scalar(balance, stock_fraction, AccountType::Taxable),
        );
        Self {
            balance,
            stock_fraction,
            accounts,
            cad_to_usd: None,
            tax_fx_pinned: false,
            investment_income: Vec::new(),
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            sleeve_priority: SleevePriority::ProRata,
            unapplied_attribution: 0.0,
            consumption_withdrawals: None,
            charitable_inkind_remaining: 0.0,
            consumption_refund: None,
            cash_buffer: None,
            replacement_journal: ReplacementJournal::default(),
            usd_cash_book: None,
            cad_cash_book: None,
            housing: None,
            housing_receipt: None,
            housing_book: None,
            funding_policy: Default::default(),
            tax_arrears: Vec::new(),
            unpaid_premiums: 0.0,
            unpaid_spending: 0.0,
            proved: Default::default(),
        }
    }

    /// Set the realized CAD→USD path rate used to value `CurrencyFacet::Cad`
    /// accounts in the USD numéraire (ADR 0068 §2), then recompute the aggregate
    /// cache so [`Self::total_balance`] reads back the converted total. `None`
    /// restores parity. The FX-hedge bucket (`sa3m`) / CAD annuity (`7l0y`)
    /// consumers call this each turn with the path's realized rate.
    ///
    /// **Byte-identity for USD-only households (the golden-safety bar).** When the
    /// portfolio holds NO `Cad` account, the aggregate is rate-INVARIANT (every
    /// account passes through `balance_in_numeraire` unchanged), so the cache is
    /// already correct and the recompute is SKIPPED. This is load-bearing: the
    /// recompute re-derives `self.balance` from the per-account sleeve sum, which
    /// differs from the strategy's VERBATIM `aggregate_ending_balance` scalar (kept
    /// by `fold_accounts`) at the ~15th f64 digit (the reconcile rounding). The
    /// runner calls this EVERY turn (driving CAD valuation for the hedge), so
    /// skipping the no-op recompute keeps every USD-only golden byte-for-byte
    /// unchanged. A portfolio WITH a `Cad` account recomputes (its USD value
    /// genuinely moved with the rate).
    /// Set the sleeve the next fold's net draw is funded from (tk mj9r9k).
    ///
    /// Pure state assignment — no recompute, because sourcing changes only
    /// HOW the next fold splits the draw across sleeves, never any currently
    /// cached aggregate. The runner sets it each turn from its withdrawal
    /// sourcing policy + the path's trailing-equity window.
    pub fn set_sleeve_priority(&mut self, priority: SleevePriority) {
        self.sleeve_priority = priority;
    }

    /// The sleeve priority in force for the next fold.
    pub fn sleeve_priority(&self) -> SleevePriority {
        self.sleeve_priority
    }

    /// Current rate for acquisition/disposition; same reference as tax when
    /// no market FX leg is present.
    pub fn tax_cad_to_usd(&self) -> f64 {
        if self.tax_fx_pinned {
            return reference_cad_usd();
        }
        self.cad_to_usd
            .map(|rate| rate.rate().to_f64().unwrap())
            .unwrap_or_else(reference_cad_usd)
    }

    /// Pin acquisition and disposition FX for the spending-only diagnostic.
    pub fn set_tax_fx_pinned(&mut self, pinned: bool) {
        self.tax_fx_pinned = pinned;
    }

    pub fn set_cad_to_usd(&mut self, rate: Option<ExchangeRate<CAD, USD>>) {
        self.cad_to_usd = rate;
        if self
            .accounts
            .values()
            .any(|a| a.currency == CurrencyFacet::Cad)
        {
            self.recompute_aggregate_cache();
        }
    }

    /// The realized CAD→USD path rate currently used for numéraire conversion
    /// (`None` ⇒ parity). See [`Self::set_cad_to_usd`].
    pub fn cad_to_usd(&self) -> Option<ExchangeRate<CAD, USD>> {
        self.cad_to_usd
    }

    /// Sole canonical sim-start production constructor — projects from a
    /// [`Holdings`] snapshot. Sim start:
    /// `Holdings = project(log, HoldingsProjection)` then
    /// `PortfolioState::from_holdings(&h)`. Per-turn evolution is
    /// fold-based in `Strategy::fold_portfolio`.
    pub fn from_holdings(h: &Holdings) -> Self {
        Self::from_holdings_with_accounts(h, &BTreeMap::new())
    }

    /// Like [`Self::from_holdings`] but threads per-account structural state
    /// (from [`portfolio::AccountProjection`]) so each [`RuntimeAccount`]
    /// carries its real [`AccountType`]. This is the realization-aware
    /// sim-start path (merrillfront-meh): the runner projects both
    /// `HoldingsProjection` and `AccountProjection` over the prior log and
    /// hands both in here.
    ///
    /// Any account present in `h.per_account` but absent from `accounts`
    /// defaults to [`AccountType::Taxable`]. In practice this never happens —
    /// both projections fold the same log, so every opened account appears in
    /// both — but defaulting keeps the constructor total.
    pub fn from_holdings_with_accounts(
        h: &Holdings,
        accounts_map: &BTreeMap<AccountId, Account>,
    ) -> Self {
        let mut accounts = BTreeMap::new();
        let mut total_balance: f64 = 0.0;
        for (id, acct_holdings) in &h.per_account {
            // Shouldn't happen in practice: HoldingsProjection and
            // AccountProjection share the same log, so an opened account is
            // in both. Default to Taxable / Usd if a Holdings entry has no
            // matching Account (e.g. hand-built test Holdings).
            let (account_type, currency) = accounts_map
                .get(id)
                .map(|a| (a.account_type, a.currency))
                .unwrap_or((AccountType::Taxable, CurrencyFacet::Usd));
            let acct = RuntimeAccount::from_holdings(acct_holdings, account_type, currency);
            // Numéraire-aware (ADR 0068 §2). No path rate is known at sim-start
            // construction, so CAD holdings (none in any current seed) value at
            // parity here; the runner re-prices via `set_cad_to_usd` once the
            // path's realized FX is available. USD holdings ⇒ identity.
            total_balance += acct.balance_in_numeraire(None);
            accounts.insert(*id, acct);
        }
        // Initial per-account stock_fraction is 0 (strategies set it on
        // the first turn), so the wealth-weighted aggregate is also 0.
        Self {
            balance: total_balance,
            stock_fraction: 0.0,
            accounts,
            cad_to_usd: None,
            tax_fx_pinned: false,
            investment_income: Vec::new(),
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            sleeve_priority: SleevePriority::ProRata,
            unapplied_attribution: 0.0,
            consumption_withdrawals: None,
            charitable_inkind_remaining: 0.0,
            consumption_refund: None,
            cash_buffer: None,
            replacement_journal: ReplacementJournal::with_owners(
                accounts_map
                    .iter()
                    .map(|(id, account)| (*id, account.tax_attribution.clone())),
            ),
            usd_cash_book: None,
            cad_cash_book: None,
            housing: None,
            housing_receipt: None,
            housing_book: None,
            funding_policy: Default::default(),
            tax_arrears: Vec::new(),
            unpaid_premiums: 0.0,
            unpaid_spending: 0.0,
            proved: Default::default(),
        }
    }

    /// Cached aggregate balance across all accounts. Equivalent to
    /// `self.balance`, exposed as a method so new code can move off
    /// direct field access without changing semantics.
    pub fn total_balance(&self) -> f64 {
        self.balance
    }

    /// Assessed, unpaid USD tax principal in current real portfolio units.
    /// Not a forecast and not spendable cash.
    /// No late-payment interest or penalties are currently modeled.
    pub fn unpaid_tax_usd(&self) -> f64 {
        self.tax_arrears
            .iter()
            .map(|p| p.real_amount(self.basis_price_level()).to_f64_lossy())
            .sum()
    }

    /// Household **net worth** in the USD numéraire: investable wealth
    /// ([`Self::total_balance`]) minus assessed unpaid taxes, plus owned-home equity (ADR 0074 Decision 3,
    /// inc3 Step B). With no home or unpaid taxes this EQUALS
    /// `total_balance`, so terminal-wealth / bequest / net-worth-snapshot reads
    /// rewired to it stay byte-identical on every existing golden. With a home it
    /// adds `(home − mortgage)` converted to USD at the path `cad_to_usd` rate —
    /// the signed contribution (negative when underwater) that does NOT belong in
    /// the spendable aggregate but DOES belong in the estate.
    pub fn net_worth_f64(&self) -> f64 {
        self.balance - self.unpaid_tax_usd()
            + self
                .housing
                .map_or(0.0, |h| h.equity_in_numeraire(self.cad_to_usd))
    }

    /// The owned-home net-worth position, if any (ADR 0074 Decision 3).
    /// Actual funded home/loan state, distinct from a legacy scheduled position.
    pub fn housing_book(&self) -> Option<&crate::housing_accounting::Book> {
        self.housing_book.as_ref()
    }

    pub fn housing(&self) -> Option<HousingPosition> {
        self.housing
    }

    /// Install or update the owned-home net-worth position (inc3 Step B). Called
    /// each turn by the housing overlay (Step C) with the projected CAD home
    /// value + outstanding mortgage balance; this state is a dumb store, so the
    /// loan + capgain semantics live in the overlay. Does not touch
    /// [`Self::accounts`] or the investable aggregate — only [`Self::net_worth_f64`]
    /// reflects it.
    pub fn set_housing_position(&mut self, position: HousingPosition) {
        self.housing = Some(position);
    }

    /// Cached wealth-weighted aggregate stock fraction. Equivalent to
    /// `self.stock_fraction`. See module docs for the weighting formula
    /// and zero-balance behavior (returns 0.0, not NaN).
    pub fn aggregate_stock_fraction(&self) -> f32 {
        self.stock_fraction
    }

    /// Look up one [`RuntimeAccount`] by id.
    pub fn account(&self, id: &AccountId) -> Option<&RuntimeAccount> {
        self.accounts.get(id)
    }

    /// Iterate `(AccountId, RuntimeAccount)` pairs in `AccountId` order.
    pub fn accounts(&self) -> impl Iterator<Item = (&AccountId, &RuntimeAccount)> {
        self.accounts.iter()
    }

    /// Install the independently modeled accounts before any cashflow. These
    /// accounts retain their own complete return and look-through allocation.
    pub fn set_independent_market_accounts(
        &mut self,
        accounts: std::collections::BTreeSet<AccountId>,
    ) {
        assert!(
            accounts.iter().all(|id| self.accounts.contains_key(id)),
            "unknown independent market account"
        );
        assert!(
            accounts
                .iter()
                .all(|id| self.accounts[id].purchase_policy.is_none()),
            "whole-fund and credited accounts cannot use separate purchase baskets"
        );
        self.independent_market_accounts = accounts;
    }

    /// Growth only: preserve quantities, nominal acquisition basis, funding eligibility
    /// and retirement allocation. Credited nominal contracts replace (never add
    /// to) market returns and are deflated by the same sampled month's US CPI.
    pub fn grow_with_nominal_contracts(
        &mut self,
        stocks: f64,
        bonds: f64,
        inflation: f64,
        annual_credits: &BTreeMap<AccountId, f64>,
    ) {
        self.grow_account_markets(stocks, bonds, inflation, annual_credits, &BTreeMap::new());
    }

    /// Bind a plan's fund routes: which accounts' synthetic sleeves stand for
    /// their own named fund or credited contract. Bound at the opening, before
    /// anything is traded, a match without a pooled book reads a routed
    /// sleeve as its fund's from the first trade, not only once the first
    /// month's growth has bound the month's routes.
    pub fn bind_fund_routes(&mut self, routes: &crate::account_market::FundRoutes) {
        self.replacement_journal
            .bind_own_markets(routes.own_markets());
    }

    pub(super) fn grow_account_markets(
        &mut self,
        stocks: f64,
        bonds: f64,
        inflation: f64,
        annual_credits: &BTreeMap<AccountId, f64>,
        markets: &BTreeMap<AccountId, crate::account_market::Observation>,
    ) {
        assert!(
            [stocks, bonds, inflation]
                .iter()
                .all(|r| r.is_finite() && *r > -1.)
        );
        for (id, annual) in annual_credits {
            assert!(annual.is_finite() && *annual > -1.);
            let account = self.accounts.get(id).expect("missing credited account");
            assert!(
                account.purchase_policy.is_none(),
                "credited account has a market purchase basket"
            );
            assert!(!account.overlay_managed);
            assert!(
                matches!(
                    account.account_type,
                    AccountType::Ucrp
                        | AccountType::Plan457b
                        | AccountType::Plan401k
                        | AccountType::RothIra
                ),
                "unsupported credited retirement account"
            );
        }
        for (id, observation) in markets {
            let account = self.accounts.get(id).expect("missing fund account");
            assert!(
                observation.valid() && !annual_credits.contains_key(id),
                "invalid or conflicting fund contract"
            );
            assert!(!account.overlay_managed && account.currency == CurrencyFacet::Usd);
            assert!(!matches!(
                account.account_type,
                AccountType::Cash | AccountType::Ucrp
            ));
            let tax = crate::foreign_dividend::account_tax(account.account_type)
                .expect("unsupported fund wrapper");
            if let crate::account_market::Observation::Bond {
                capital_fraction,
                capital_distributions,
                income,
                ..
            } = observation
            {
                assert_ne!(
                    *income,
                    crate::account_market::IncomeKind::CapitalGainDistributionUs
                );
                assert!(
                    *capital_fraction == 0.
                        || tax == crate::foreign_dividend::AccountDividendTax::Deferred
                        || capital_distributions.is_some(),
                    "unclassified taxable fund capital distribution"
                );
            }
            assert!(
                !observation.requires_deferred()
                    || tax == crate::foreign_dividend::AccountDividendTax::Deferred,
                "reinvesting funds require a deferred wrapper"
            );
            assert!(
                !observation.whole_account() || account.purchase_policy.is_none(),
                "whole-account fund has separate purchase baskets"
            );
        }
        self.independent_market_accounts = annual_credits
            .keys()
            .copied()
            .chain(
                markets
                    .iter()
                    .filter(|(_, m)| m.whole_account())
                    .map(|(id, _)| *id),
            )
            .collect();
        self.bind_fund_routes(&crate::account_market::FundRoutes::new(
            annual_credits.keys().copied(),
            markets.iter().map(|(id, m)| (*id, m.whole_account())),
        ));
        self.reexpress_basis(inflation);
        for (id, account) in &mut self.accounts {
            if account.account_type == AccountType::Cash
                && account.cash_growth == cash::CashGrowth::ConstantNominal
            {
                // Cash amounts use the same USD price-level numeraire as the
                // rest of native accounting. CAD conversion still uses this
                // world's contemporaneous FX, independently of US inflation.
                account
                    .equity
                    .set_value(account.equity.value() / (1. + inflation));
                account
                    .bond
                    .set_value(account.bond.value() / (1. + inflation));
                account.equity.advance_unheld_quotes(1. / (1. + inflation));
                account.bond.advance_unheld_quotes(1. / (1. + inflation));
            } else if let Some(annual) = annual_credits.get(id) {
                let real = (1. + annual).powf(1. / 12.) / (1. + inflation) - 1.;
                account.grow_sleeves(real, real);
            } else {
                assert_ne!(
                    account.account_type,
                    AccountType::Ucrp,
                    "UCRP requires saved credited-interest terms"
                );
                match markets.get(id) {
                    Some(
                        crate::account_market::Observation::Bond { real_return, .. }
                        | crate::account_market::Observation::ReinvestingBond { real_return, .. },
                    ) => account.grow_sleeves(stocks, *real_return),
                    Some(crate::account_market::Observation::Reinvesting {
                        real_return, ..
                    }) => account.grow_sleeves(*real_return, *real_return),
                    None => account.grow_sleeves(stocks, bonds),
                }
            }
        }
        self.recompute_aggregate_cache();
    }

    /// The runner-owned cash buffer handle, if a buffer is installed (ADR 0087).
    pub fn cash_buffer(&self) -> Option<CashBufferState> {
        self.cash_buffer
    }

    /// Install the runner-owned cash buffer sleeve (ADR 0087, tk 2hywhh): create
    /// a dedicated overlay-managed `Cash` account holding zero cash and register
    /// it as the buffer with the given `target` (USD numéraire) and `currency`.
    /// Income then credits this account up to `target` (see the income-credit
    /// fold in [`Self::fold_accounts`]), the rebalancer reserves it off the top
    /// (the runner's §4 skip excludes overlay-managed `Cash`), and the annual tax
    /// settlement drains it cash-first instead of selling appreciated lots.
    ///
    /// Called once at sim start by [`crate::MCRunner::with_cash_buffer`] when a
    /// positive target is configured; never called for the `N=0` default, so the
    /// no-buffer state is byte-identical to the pre-buffer model.
    pub fn install_cash_buffer(&mut self, target: f64, currency: CurrencyFacet) {
        assert!(
            self.usd_cash_book.is_none() && self.cad_cash_book.is_none(),
            "cash buffer needs explicit currency custody"
        );
        let account_id = AccountId::new();
        self.accounts
            .insert(account_id, RuntimeAccount::hedge_cash(0.0, currency));
        self.cash_buffer = Some(CashBufferState {
            account_id,
            target,
            currency,
            coverage: CashReserveCoverage::DesignatedAccount,
        });
        self.recompute_aggregate_cache();
    }

    /// Turn-end housekeeping for live and replayed paths.
    /// Only adjacent equivalent lots outside the replacement window may merge:
    /// property, both unit costs, relative quote and purchase date must agree.
    /// Short-term pieces must also share their exact holding-period start.
    /// Preserve loss-matching order and distinct gain/loss or holding cohorts.
    ///
    /// The older sleeve-wide accumulator bounded the ledger more aggressively
    /// but erased facts needed by those decisions. Do not restore that bound
    /// by averaging incompatible tax lots. No values or ownership change here.
    pub fn coalesce_long_term_lots(&mut self, today: Date) {
        for (id, account) in &mut self.accounts {
            // A merge is no trade: the proved books keep each merged lot in
            // its own slot, at its own cost.
            let mut merges = Vec::new();
            account.coalesce_long_term_recording(today, Some(&mut merges), |_| (), |_, _, _| true);
            if !merges.is_empty() {
                self.proved.with(|books| books.merge(*id, account, &merges));
            }
        }
    }

    /// Apply relative security returns to prices while keeping quantities and
    /// USD/CAD costs fixed. Opening-trade units may be normalized, but a market
    /// return is never an acquisition, disposal, or change in shares held.
    /// Called once after the ordinary market/cashflow fold, before rebalancing
    /// and annual tax settlement. Consumption for this month precedes this
    /// residual shock. The model's shared monthly row supplies every account.
    pub fn apply_security_returns(&mut self, factors: &BTreeMap<String, f64>) {
        for (id, account) in &mut self.accounts {
            if self.independent_market_accounts.contains(id)
                || constant_priced(account.account_type)
            {
                continue;
            }
            let sleeve = &mut account.equity;
            sleeve.advance_unheld_security_quotes(factors);
            if sleeve.value() <= 0.0 {
                continue;
            }
            let shares = sleeve.pricing_units();
            assert!(shares > 0.0, "security risk requires a live equity ledger");
            let price = sleeve.common_quote();
            let mut changed = false;
            for lot in &mut sleeve.lots {
                let factor = *factors.get(lot.symbol.as_str()).unwrap_or_else(|| {
                    panic!("security risk lacks symbol {}", lot.symbol.as_str())
                });
                assert!(
                    factor.is_finite() && factor > 0.0,
                    "invalid security gross return"
                );
                if factor == 1.0 {
                    continue;
                }
                changed = true;
                lot.price_weight *= factor;
            }
            if changed {
                sleeve.set_value(price * sleeve.pricing_units());
                sleeve
                    .retain_source_quote(price)
                    .expect("security returns preserve the common quote");
            }
        }
        self.recompute_aggregate_cache();
    }

    /// A lots-free copy: every scalar (sleeve values, currency, account
    /// type, FX) identical, `lots` empty — O(accounts), not O(lots).
    /// Use for balance comparisons only. Strategies receive the live lots.
    pub fn clone_without_lots(&self) -> Self {
        self.require_unpooled("clone_without_lots");
        Self {
            balance: self.balance,
            stock_fraction: self.stock_fraction,
            accounts: self
                .accounts
                .iter()
                .map(|(id, a)| {
                    (
                        *id,
                        RuntimeAccount {
                            equity: Sleeve::new(a.equity.value(), Vec::new()),
                            bond: Sleeve::new(a.bond.value(), Vec::new()),
                            currency: a.currency,
                            account_type: a.account_type,
                            overlay_managed: a.overlay_managed,
                            purchase_policy: a.purchase_policy.clone(),
                            cash_growth: a.cash_growth,
                            lot_selection: a.lot_selection,
                        },
                    )
                })
                .collect(),
            cad_to_usd: self.cad_to_usd,
            tax_fx_pinned: self.tax_fx_pinned,
            investment_income: self.investment_income.clone(),
            independent_market_accounts: self.independent_market_accounts.clone(),
            basis_price_level: self.basis_price_level,
            sleeve_priority: self.sleeve_priority,
            unapplied_attribution: self.unapplied_attribution,
            consumption_withdrawals: None,
            charitable_inkind_remaining: self.charitable_inkind_remaining,
            consumption_refund: None,
            cash_buffer: self.cash_buffer,
            replacement_journal: self.replacement_journal.clone(),
            usd_cash_book: None,
            cad_cash_book: None,
            housing: self.housing,
            housing_receipt: self.housing_receipt.clone(),
            housing_book: self.housing_book.clone(),
            funding_policy: self.funding_policy.clone(),
            tax_arrears: self.tax_arrears.clone(),
            unpaid_premiums: self.unpaid_premiums,
            unpaid_spending: self.unpaid_spending,
            proved: Default::default(),
        }
    }

    pub fn account_ids(&self) -> impl Iterator<Item = &AccountId> {
        self.accounts.keys()
    }

    /// IRC §1014 basis step-up at inheritance (ADR 0096 / iem9) of `share`
    /// of every lot in the named account: the decedent's part of each lot as
    /// the US counts it. A lot's **US** per-unit basis moves by `share` of its
    /// date-of-death value per unit less its basis, as the specification's
    /// `Ownership.passedBasis` moves it: the survivors' part keeps its basis
    /// and the decedent's part takes its value. With `share` one the basis is
    /// the value, a step-down where the value is lower. `ca_per_unit` is
    /// UNCHANGED; Canada's rule is applied separately
    /// ([`Self::deem_sold_at_death`]).
    ///
    /// No-op for an account not present or a sleeve with no shares (no price
    /// defined). Sleeve values, balances, quantities, and the aggregate cache
    /// are untouched. IRC §1223(9) makes eligible inherited property
    /// long-term immediately: a lot stepped up in whole takes the adjusted
    /// holding start; a lot only partly inherited keeps its own, as one lot
    /// keeps one holding period. The actual purchase date is unchanged.
    pub(crate) fn step_up_us_basis(
        &mut self,
        account_id: &AccountId,
        share: f64,
        inherited_at: Date,
    ) {
        if share <= 0.0 {
            return;
        }
        self.replacement_journal
            .exclude_inherited_us_capacity(*account_id);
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
        let Some(acct) = self.accounts.get_mut(account_id) else {
            return;
        };
        let whole = share >= 1.0;
        for sleeve in [&mut acct.equity, &mut acct.bond] {
            let shares = sleeve.pricing_units();
            if shares <= 0.0 {
                continue;
            }
            let fmv_per_unit = sleeve.common_quote();
            for lot in sleeve.lots.iter_mut() {
                let value = fmv_per_unit * lot.price_weight;
                if whole {
                    lot.basis.us_per_unit = value;
                    lot.acquired_at = lot.acquired_at.min(inherited_start);
                } else {
                    lot.basis.us_per_unit += share * (value - lot.basis.us_per_unit);
                }
            }
        }
    }

    /// Purchases already made in an account that passes at a death are the
    /// dead owner's, inherited, and not the successor's own: none can
    /// replace a successor's US loss, whether or not the US steps the
    /// account up.
    pub(crate) fn exclude_inherited_purchases(&mut self, account: AccountId) {
        self.replacement_journal
            .exclude_inherited_us_capacity(account);
    }

    /// What a death does to each country's books (ITA §70(5) + IRC §1014),
    /// account by account: each [`DeathRebase`] names the decedent's part of
    /// each lot that Canada deems sold and that the US steps up, as each
    /// counts it, zero where its rule leaves the account alone. Canada deems
    /// that part sold at its value and whoever gets it to have bought it at
    /// that value ([`Self::deem_sold_at_death`]); the US steps it up
    /// ([`Self::step_up_us_basis`]). The caller reports the deemed gain
    /// first, at the cost the lots had. No shares, values or quotes change.
    pub(crate) fn rebase_at_death(
        &mut self,
        decedent: domain::id::MemberId,
        rebases: &[DeathRebase],
        at: Date,
    ) -> Result<(), &'static str> {
        let step_ups = |state: &mut Self| {
            for rebase in rebases {
                state.step_up_us_basis(&rebase.account, rebase.us, at);
            }
        };
        self.deem_sold_at_death(decedent, rebases)?;
        step_ups(self);
        Ok(())
    }

    /// Canada's side of a death that deems the decedent's share sold (ITA
    /// §70(5)): the `canada` part of each lot in each named account takes its
    /// value as its Canadian cost, as `Ownership.passedBasis` gives it.
    pub(crate) fn deem_sold_at_death(
        &mut self,
        _decedent: domain::id::MemberId,
        rebases: &[DeathRebase],
    ) -> Result<(), &'static str> {
        let cad_to_usd = self.tax_cad_to_usd();
        for rebase in rebases.iter().filter(|r| r.canada > 0.0) {
            let Some(account) = self.accounts.get_mut(&rebase.account) else {
                continue;
            };
            for sleeve in [&mut account.equity, &mut account.bond] {
                if sleeve.pricing_units() <= 0.0 {
                    continue;
                }
                let quote = sleeve.common_quote();
                for lot in sleeve.lots.iter_mut() {
                    let value = quote * lot.price_weight / cad_to_usd;
                    if rebase.canada >= 1.0 {
                        lot.basis.ca_per_unit = value;
                    } else {
                        lot.basis.ca_per_unit += rebase.canada * (value - lot.basis.ca_per_unit);
                    }
                }
            }
        }
        Ok(())
    }

    /// Step the per-account map forward for one turn, then recompute the
    /// aggregate cache *from the resulting per-account balances*. This is
    /// the per-account write path strategies adopt in merrillfront-1p9;
    /// prior to it, `fold_portfolio` mutated only the aggregate cache and
    /// the per-account map carried YAML-load values forward untouched.
    ///
    /// ## Single-account (every golden fixture)
    ///
    /// The sole account absorbs `fold.aggregate_ending_balance` verbatim
    /// and takes `fold.stock_fraction`. The recomputed aggregate is then
    /// byte-identical to the legacy scalar path (see
    /// [`Self::recompute_aggregate_cache`], which short-circuits the
    /// single-account weighted average to avoid a lossy divide). The
    /// strategy's monolithic balance math (TPAW/SPAW
    /// `single_month_with_rate_recovery`, which folds NPV-of-income,
    /// ceiling/floor and rate-recovery in a way that does *not* decompose
    /// per-account) is preserved exactly.
    ///
    /// ## Multi-account (no golden)
    ///
    /// Genuine per-account dynamics, the month's flows at its opening, as on
    /// one account, then its returns:
    ///
    /// 1. **Withdrawal debit** — by `fold.attribution`, or proportional to
    ///    the opening balance when attribution is empty.
    /// 2. **Income credit** — `fold.income` lands in the first account in
    ///    `AccountId` order. This is a deterministic placeholder, NOT a tax
    ///    decision: the aggregate is invariant to which account receives it,
    ///    and Cash-first / account-type-aware routing arrives with the
    ///    realized-gain bridge (merrillfront-meh / -klt), which is also when
    ///    `RuntimeAccount` gains an `account_type`.
    /// 3. **Returns per account** — each account's sleeves grow by their own
    ///    leg returns, `returns_a` and `returns_b`.
    ///
    /// Requires at least one account for a meaningful result; the runner
    /// always constructs ≥1 via [`Self::from_holdings`]. On an empty map the
    /// aggregate cache is zeroed (consistent with the empty sum).
    pub fn fold_accounts(&mut self, fold: AccountFold<'_>) {
        if self.bound_accounting() {
            self.try_fold_bound_accounts(fold)
                .expect("pooled account fold");
        } else {
            self.fold_accounts_staged(fold)
                .expect("native account fold");
        }
    }

    fn fold_accounts_staged(&mut self, fold: AccountFold<'_>) -> Result<(), &'static str> {
        // Reset the receipt of portfolio draws that could not be funded:
        // unavailable balances or unknown account ids.
        self.unapplied_attribution = 0.0;
        // Captured before the accounts are mutably borrowed below.
        let priorities: BTreeMap<_, _> = self
            .accounts
            .keys()
            .map(|id| {
                (
                    *id,
                    if self.independent_market_accounts.contains(id) {
                        SleevePriority::ProRata
                    } else {
                        self.sleeve_priority
                    },
                )
            })
            .collect();
        let valuation = self.accounting_valuation();
        let eligible: std::collections::BTreeSet<_> = self
            .accounts
            .keys()
            .filter(|id| self.can_fund(id))
            .copied()
            .collect();
        let mut savings_destinations: std::collections::BTreeSet<_> = self
            .accounts
            .keys()
            .filter(|id| self.can_rebalance(id))
            .copied()
            .collect();
        if savings_destinations.is_empty() {
            savings_destinations.extend(
                self.accounts
                    .keys()
                    .copied()
                    .filter(|id| self.has_bound_cash(*id) && eligible.contains(id)),
            );
        }
        for (id, amount) in fold.attribution {
            assert!(
                self.funding_policy == funding::FundingPolicy::Legacy
                    || amount.to_f64_lossy() == 0.
                    || eligible.contains(id),
                "reserved account cannot fund an attributed withdrawal"
            );
        }
        // Household consumption/saving is USD. Newly admitted CAD custody
        // needs one conversion to account-face units; existing tax-payment and
        // exogenous-credit APIs already supply native-face amounts separately.
        // Preserve the legacy overlay fold until it uses the native books.
        let flow_fx: BTreeMap<_, _> = self
            .accounts
            .iter()
            .map(|(id, account)| {
                let rate = if self.cad_cash_book.is_some() && account.currency == CurrencyFacet::Cad
                {
                    valuation.cad_to_usd().to_f64().expect("valid cash FX")
                } else {
                    1.
                };
                (*id, rate)
            })
            .collect();
        let reserve_accounts = self.cash_reserve_accounts();
        let mut accounting = accounting_flow::FlowAccounting {
            at: fold.at,
            valuation,
            journal: &mut self.replacement_journal,
            books: &self.proved,
            defer_purchases: true,
            cash_book: self.usd_cash_book.as_mut(),
            cad_cash_book: self.cad_cash_book.as_mut(),
        };
        let receipts = self.consumption_withdrawals.get_or_insert_with(Vec::new);
        // Match the runner's income offset: consumed pay is neither a sale nor
        // a purchase. Crediting gross pay after debiting gross consumption would
        // manufacture acquisition basis (and cash on depleted-earner paths).
        let offset = fold.income.max(0.0).min(fold.withdrawal_total.max(0.0));
        let withdrawal_total = fold.withdrawal_total - offset;
        let income = fold.income - offset;
        let draw_ratio = if fold.withdrawal_total > 0.0 {
            withdrawal_total / fold.withdrawal_total
        } else {
            1.0
        };
        if self.accounts.len() <= 1
            && accounting.cash_book.is_none()
            && accounting.cad_cash_book.is_none()
        {
            // Single-account: the aggregate cache carries the strategy's
            // scalar `aggregate_ending_balance` and target `stock_fraction`
            // VERBATIM (ADR 0043 §5) — this is what keeps the goldens
            // byte-identical, NOT an f64 sleeve-sum identity (the per-sleeve
            // split is a lossy round-trip and the emergent `stock_fraction()`
            // collapses to 0.0 at zero balance, so recomputing the aggregate
            // from sleeves would drift `final_balance` /
            // `final_stock_fraction_bits`). The sleeves underneath now do
            // genuine per-sleeve GROWTH + reconcile-to-scalar so they carry
            // embedded gain for the next opening's rebalance realization;
            // the recorded golden fields read the scalar cache, not the
            // sleeves, so emitted rebalance Sells don't perturb them.
            let mut applied = None;
            let mut ending = fold.aggregate_ending_balance;
            if let Some(id) = self.accounts.keys().next().copied() {
                let sf = fold
                    .per_account_stock_fraction
                    .get(&id)
                    .copied()
                    .unwrap_or(fold.stock_fraction);
                debug_assert!(
                    (0.0..=1.0).contains(&sf),
                    "stock fraction out of range: {sf}"
                );
                // ADR 0043 §5 per-sleeve growth, NOT reseed-to-target: grow
                // each sleeve's value by its leg return (lots stay → synthetic
                // price rises → embedded gain accrues, so a de-risking
                // rebalance later realizes a real gain — subsumes cgr). Then
                // reconcile the sleeve *sum* to the strategy's monolithic
                // scalar `aggregate_ending_balance`. Cashflow is applied before
                // returns below; reconciliation preserves the scalar's policy
                // calculation and floating-point identity. The emergent sf is the *drifted* fraction;
                // the next month's basket at its opening returns it to target.
                // TPAW's scalar applies contributions before returns. Mint
                // saved pay at today's price, then grow it with the old holding.
                accounting.credit(id, &mut self.accounts, income.max(0.0), "saved-income")?;
                // The scalar fold also absorbs an overlay's detached-bucket
                // slice. Only the attribution to this account is an asset sale;
                // the duplicate outlay is refunded after the base fold. An
                // account the funding policy reserves is never drawn on by
                // default routing: what it would have paid is unpaid.
                let reserved = fold.attribution.is_empty() && !eligible.contains(&id);
                let attributed_draw = if reserved {
                    0.0
                } else if fold.attribution.is_empty() {
                    withdrawal_total
                } else {
                    fold.attribution
                        .get(&id)
                        .map(|a| a.to_f64_lossy() * draw_ratio)
                        .unwrap_or(0.0)
                        .min(withdrawal_total)
                };
                // The account gives all it holds or what it is asked; what it
                // cannot give, and what the attribution names no account
                // for, is left unpaid and reported.
                let unnamed = if fold.attribution.is_empty() {
                    0.0
                } else {
                    let named = fold
                        .attribution
                        .values()
                        .map(|a| a.to_f64_lossy() * draw_ratio)
                        .sum();
                    crate::unpaid_spending::unnamed(withdrawal_total, named)
                };
                self.unpaid_spending += unnamed
                    + if reserved {
                        withdrawal_total.max(0.0)
                    } else {
                        (attributed_draw - self.accounts[&id].balance().max(0.0)).max(0.0)
                    };
                if attributed_draw > 0.0 {
                    let receipt = accounting.withdraw(
                        id,
                        &mut self.accounts,
                        attributed_draw,
                        priorities[&id],
                        self.charitable_inkind_remaining,
                    )?;
                    self.charitable_inkind_remaining -= receipt.charitable_fmv;
                    receipts.push((id, receipt));
                }
                let acct = self.accounts.get_mut(&id).unwrap();
                acct.grow_sleeves(fold.returns_a, fold.returns_b);
                if unnamed > 0.0 {
                    // No account was asked for that part of the draw, so this
                    // one keeps it: it ends at what its own flows leave, not
                    // at the strategy's scalar, which spent it.
                    ending = acct.balance();
                } else {
                    let before = (acct.equity.value(), acct.bond.value());
                    let held = acct.held_quantities();
                    acct.reconcile_to_sourced(fold.aggregate_ending_balance, priorities[&id]);
                    accounting.books.clear(id, &held, acct);
                    if withdrawal_total > attributed_draw && !reserved {
                        self.consumption_refund = Some((
                            id,
                            (before.0 - acct.equity.value()).max(0.0),
                            (before.1 - acct.bond.value()).max(0.0),
                        ));
                    }
                }
                applied = Some(sf);
            } else {
                // No account at all: nothing pays the draw.
                self.unpaid_spending += withdrawal_total.max(0.0);
            }
            match applied {
                // Non-empty: carry the strategy scalar verbatim (byte-identical).
                Some(sf) => {
                    self.balance = ending;
                    self.stock_fraction = sf;
                }
                // Empty map: zero the cache (consistent with the empty sum).
                None => self.recompute_aggregate_cache(),
            }
            self.unpaid_spending = crate::unpaid_spending::whole_cents(self.unpaid_spending);
            return Ok(());
        }

        // Multi-account: per-account decomposition. The month's spending is
        // drawn, and its pay credited, at the month's opening, as on one
        // account and in `consumption_accounting`; the month's returns follow.
        // Income-funded consumption was already paid (by reducing saved pay).
        // An overlay that also pays that expense must be allowed to refund it;
        // only an unfunded NET draw belongs in the unapplied receipt.
        if fold.attribution.is_empty() {
            // Default routing: split the total proportional to the opening
            // balance. Real per-account-tax-character routing is the
            // sequencer's job (ADR 0038). The debit and matching lot reduction
            // use the same pre-sale price; the receipt retains the tax result.
            let total_bal: f64 = self
                .accounts
                .iter()
                .filter(|(id, _)| eligible.contains(id))
                .map(|(id, a)| a.balance() * flow_fx[id])
                .sum();
            if total_bal > 0.0 && withdrawal_total > 0.0 {
                let account_ids: Vec<_> = self.accounts.keys().copied().collect();
                for id in &account_ids {
                    let acct = &self.accounts[id];
                    if !eligible.contains(id) {
                        continue;
                    }
                    let bal = acct.balance();
                    // Floor at 0 (mirrors `apply_exogenous_debit`) so an
                    // over-large withdrawal can't drive a sleeve negative.
                    let receipt = accounting.withdraw(
                        *id,
                        &mut self.accounts,
                        bal / total_bal * withdrawal_total,
                        priorities[id],
                        self.charitable_inkind_remaining,
                    )?;
                    self.charitable_inkind_remaining -= receipt.charitable_fmv;
                    receipts.push((*id, receipt));
                }
                // The proportional floor binds UNIFORMLY (every account
                // scales by the same `W / total_bal` factor), so the applied
                // debit is exactly `min(W, total_bal)`; any excess landed
                // nowhere — record it in the typed receipt (see field doc).
                // The accounts gave all they hold; the rest is unpaid.
                self.unapplied_attribution = (withdrawal_total - total_bal).max(0.0);
                self.unpaid_spending += self.unapplied_attribution;
            } else if withdrawal_total > 0.0 {
                // Depleted-at-turn-start: no assets fund this withdrawal.
                // The income-funded part was paid by reducing saved pay and
                // remains refundable if a spending overlay also covers it.
                self.unapplied_attribution = withdrawal_total;
                self.unpaid_spending += withdrawal_total;
            }
        } else {
            for (id, amount) in fold.attribution {
                if self.accounts.contains_key(id) {
                    // Floor at 0 (mirrors `apply_exogenous_debit`): the
                    // account gives all it holds or what it is asked, and
                    // what it cannot give is left unpaid and reported.
                    let asked = amount.to_f64_lossy() * draw_ratio / flow_fx[id];
                    self.unpaid_spending +=
                        (asked - self.accounts[id].balance().max(0.0)).max(0.0) * flow_fx[id];
                    let receipt = accounting.withdraw(
                        *id,
                        &mut self.accounts,
                        asked,
                        priorities[id],
                        self.charitable_inkind_remaining,
                    )?;
                    self.charitable_inkind_remaining -= receipt.charitable_fmv;
                    receipts.push((*id, receipt));
                } else {
                    // Unknown id (t1zb): the slice lands on NO account. Record
                    // it in the typed receipt instead of skipping silently —
                    // the hedge overlay attributes its detached bucket here by
                    // design, and must not credit back a slice that was never
                    // debited. (Floored per-account residue above is NOT part
                    // of this receipt — that is a known-account drain floor,
                    // a different, pre-existing semantic.)
                    self.unapplied_attribution += amount.to_f64_lossy() * draw_ratio;
                }
            }
            // What the attribution names no account for is unpaid.
            let named = fold
                .attribution
                .values()
                .map(|a| a.to_f64_lossy() * draw_ratio)
                .sum();
            self.unpaid_spending += crate::unpaid_spending::unnamed(withdrawal_total, named);
        }

        if income != 0.0 {
            let mut remaining = income;
            let reserve_held = self
                .accounts
                .iter()
                .filter(|(id, _)| reserve_accounts.contains(id))
                .map(|(id, a)| a.balance() * flow_fx[id])
                .sum::<f64>();
            // ADR 0087: route income into the cash buffer up to its target FIRST
            // (so the household holds cash to pay consumption + the annual tax
            // settlement, rather than reinvesting every dollar and being forced
            // to sell appreciated lots later — rtc6sq channel B). The buffer is a
            // dedicated `Cash` account; crediting it mints zero-gain cash, so it
            // is never a realization. `None` ⇒ this block is skipped entirely and
            // the remainder path below is byte-identical to the prior behavior.
            if remaining > 0.0
                && let Some(buf) = self.cash_buffer
                && self.accounts.contains_key(&buf.account_id)
            {
                let room = (buf.target - reserve_held).max(0.0);
                let to_buffer = remaining.min(room);
                if to_buffer > 0.0 {
                    accounting.reserve_credit(buf.account_id, &mut self.accounts, to_buffer)?;
                    remaining -= to_buffer;
                }
            }
            // Invest the saved remainder in the first NON-buffer account (the prior
            // "first account by AccountId order" behavior — unchanged when no
            // buffer is installed, since `buffer_id` is then `None`).
            if remaining != 0.0 {
                let buffer_id = self.cash_buffer.map(|b| b.account_id);
                let has_nonbuffer_destination =
                    savings_destinations.iter().any(|id| Some(*id) != buffer_id);
                if let Some(id) = self
                    .accounts
                    .keys()
                    .find(|id| {
                        savings_destinations.contains(id)
                            && (Some(**id) != buffer_id || !has_nonbuffer_destination)
                    })
                    .copied()
                {
                    if remaining > 0.0 {
                        accounting.credit(
                            id,
                            &mut self.accounts,
                            remaining / flow_fx[&id],
                            "saved-income",
                        )?;
                    } else {
                        let acct = self.accounts.get_mut(&id).unwrap();
                        let held = acct.held_quantities();
                        acct.reconcile_to((acct.balance() + remaining).max(0.0));
                        accounting.books.clear(id, &held, acct);
                    }
                }
            }
        }

        // ADR 0043 §5 per-sleeve growth, after the month's flows: each
        // account's two sleeves grow by their own leg returns (lots stay →
        // embedded gain accrues), so a de-risking rebalance at the next
        // month's opening realizes a real gain on the appreciated taxable
        // equity sleeve. (The decided allocation is the target the month's
        // basket rebalanced to at its opening, not a reseed fraction here.)
        for acct in self.accounts.values_mut() {
            if acct.account_type != AccountType::Cash
                || acct.cash_growth != cash::CashGrowth::ConstantNominal
            {
                acct.grow_sleeves(fold.returns_a, fold.returns_b);
            }
        }

        self.recompute_aggregate_cache();
        self.unpaid_spending = crate::unpaid_spending::whole_cents(self.unpaid_spending);
        Ok(())
    }

    /// Reset turn-local sale bookkeeping before the strategy/overlay fold.
    pub(crate) fn begin_consumption_fold(&mut self, actions: &[crate::action::Action]) {
        self.consumption_withdrawals = None;
        self.consumption_refund = None;
        self.unpaid_spending = 0.0;
        self.charitable_inkind_remaining = actions
            .iter()
            .filter_map(|action| {
                if let crate::action::Action::Withdrawal(wd) = action {
                    Some(wd.charitable_inkind.to_f64_lossy())
                } else {
                    None
                }
            })
            .sum();
    }

    pub(crate) fn take_consumption_withdrawals(
        &mut self,
    ) -> Option<Vec<(AccountId, crate::realization::AccountWithdrawal)>> {
        self.consumption_withdrawals.take()
    }

    /// USD equity value used by the synthetic dividend deck. The buffer and
    /// overlay-owned accounts are not market investment sources.
    pub fn dividend_equity_base(&self) -> f64 {
        self.dividend_accounts().iter().map(|(_, v)| v).sum()
    }

    fn dividend_accounts(&self) -> Vec<(AccountId, f64)> {
        let buffer = self.cash_buffer.map(|b| b.account_id);
        self.accounts()
            .filter(|(id, a)| {
                Some(**id) != buffer
                    && !a.overlay_managed
                    && !self.independent_market_accounts.contains(id)
            })
            .map(|(id, a)| (*id, a.equity.value() * self.account_usd_rate(a)))
            .filter(|(_, v)| *v > 0.0)
            .collect()
    }

    fn account_usd_rate(&self, account: &RuntimeAccount) -> f64 {
        match account.currency {
            CurrencyFacet::Usd => 1.0,
            CurrencyFacet::Cad => self.tax_cad_to_usd(),
        }
    }

    /// Decompose and post dividends independently for every owning account.
    /// Pension income remains invested in that pension and never creates a
    /// personal foreign-tax credit. Account-level treaty recognition is a
    /// compiler input gate, separate from this accounting operation.
    pub fn emit_account_dividends(
        &mut self,
        yields: &crate::foreign_dividend::DividendYields,
        at: Date,
    ) -> Vec<crate::foreign_dividend::AccountDividend> {
        if self.bound_accounting() {
            self.try_emit_bound_account_dividends(yields, at)
                .expect("pooled account dividends")
        } else {
            self.emit_account_dividends_staged(yields, at)
                .expect("native account dividends")
        }
    }

    pub fn try_emit_bound_account_dividends(
        &mut self,
        yields: &crate::foreign_dividend::DividendYields,
        at: Date,
    ) -> Result<Vec<crate::foreign_dividend::AccountDividend>, &'static str> {
        self.staged_transaction(|state| state.emit_account_dividends_staged(yields, at))
    }

    fn emit_account_dividends_staged(
        &mut self,
        yields: &crate::foreign_dividend::DividendYields,
        at: Date,
    ) -> Result<Vec<crate::foreign_dividend::AccountDividend>, &'static str> {
        use crate::foreign_dividend::{AccountDividend, account_tax, emit};
        // Unit-yield information is needed even when no shares remain to earn
        // cash. Advance exited equity quotes on the same ex-dividend path.
        let ex_dividend = 1. - emit(yields, 1.).total_gross();
        self.advance_unheld_equity_dividends(ex_dividend);
        let receipts: Vec<_> = self
            .dividend_accounts()
            .into_iter()
            .map(|(account, base)| AccountDividend {
                account,
                emission: emit(yields, base),
                tax: account_tax(self.accounts[&account].account_type)
                    .expect("unsupported account dividend tax treatment"),
            })
            .collect();
        for receipt in &receipts {
            self.apply_account_dividend(
                receipt.account,
                receipt.emission.total_gross(),
                receipt.emission.total_withholding(),
                at,
            )?;
        }
        self.recompute_aggregate_cache();
        Ok(receipts)
    }

    /// Aggregate test fixture seam. Production uses yields so ex-dividend
    /// quotes advance even when no holdings earn cash this month.
    #[cfg(test)]
    pub fn apply_foreign_dividend(&mut self, gross_total: f64, withholding_total: f64, at: Date) {
        self.require_unpooled("apply_foreign_dividend");
        if gross_total == 0.0 {
            assert_eq!(withholding_total, 0.0);
            return;
        }
        let sources = self.dividend_accounts();
        let base: f64 = sources.iter().map(|(_, v)| v).sum();
        assert!(base > 0.0, "dividend without equity");
        self.advance_unheld_equity_dividends(1. - gross_total / base);
        for (account, value) in sources {
            self.apply_account_dividend(
                account,
                gross_total * value / base,
                withholding_total * value / base,
                at,
            )
            .expect("native fixture dividend");
        }
        self.recompute_aggregate_cache();
    }

    fn advance_unheld_equity_dividends(&mut self, factor: f64) {
        let buffer = self.cash_buffer.map(|b| b.account_id);
        for (id, account) in &mut self.accounts {
            if Some(*id) != buffer
                && !account.overlay_managed
                && !self.independent_market_accounts.contains(id)
            {
                account.equity.advance_unheld_quotes(factor);
            }
        }
    }

    fn apply_account_dividend(
        &mut self,
        id: AccountId,
        gross: f64,
        withholding: f64,
        at: Date,
    ) -> Result<(), &'static str> {
        use crate::foreign_dividend::{AccountDividendTax, account_tax};
        let account = &self.accounts[&id];
        let rate = self.account_usd_rate(account);
        let current = account_tax(account.account_type)
            .expect("unsupported account dividend tax treatment")
            == AccountDividendTax::Current;
        assert!(
            gross.is_finite()
                && withholding.is_finite()
                && gross >= 0.0
                && withholding >= 0.0
                && withholding <= gross
                && gross <= account.equity.value() * rate + 1e-8,
            "invalid dividend amounts"
        );
        if gross == 0.0 {
            return Ok(());
        }
        let equity = &mut self.accounts.get_mut(&id).unwrap().equity;
        equity.set_value(equity.value() - gross / rate);
        let mut net = gross - withholding;
        // Only unrestricted, currently taxable distributions may enter the
        // household buffer. The remaining net returns to the SAME account.
        if current
            && self.can_fund(&id)
            && self.same_buffer_owner(id)
            && let Some(buffer) = self.cash_buffer
        {
            let valuation = self.accounting_valuation();
            let buffer_rate = self.account_usd_rate(&self.accounts[&buffer.account_id]);
            let held = self.cash_buffer_held_usd();
            let deposit = net.min((buffer.target - held).max(0.0));
            accounting_flow::FlowAccounting {
                at,
                valuation,
                journal: &mut self.replacement_journal,
                books: &self.proved,
                defer_purchases: false,
                cash_book: self.usd_cash_book.as_mut(),
                cad_cash_book: self.cad_cash_book.as_mut(),
            }
            .reserve_credit(
                buffer.account_id,
                &mut self.accounts,
                deposit / buffer_rate,
            )?;
            net -= deposit;
        }
        if net > 0.0 {
            let valuation = self.accounting_valuation();
            // Reinvest in the distributing equity sleeve: no cross-account
            // transfer, implicit withdrawal or equity-to-bond rebalancing.
            accounting_flow::FlowAccounting {
                at,
                valuation,
                journal: &mut self.replacement_journal,
                books: &self.proved,
                defer_purchases: false,
                cash_book: self.usd_cash_book.as_mut(),
                cad_cash_book: self.cad_cash_book.as_mut(),
            }
            .distribution(id, &mut self.accounts, net / rate, AssetClass::Equity)?;
        }
        Ok(())
    }

    /// Typed receipt of the most recent [`Self::fold_accounts`] call: the
    /// net portfolio-draw dollars that could not be funded — unknown-id attribution
    /// slices (a detached overlay-managed bucket) on the attributed branch, and
    /// the skipped / floored residue on the proportional default-routing branch
    /// (where the floor binds uniformly, so the applied debit is exactly
    /// `min(W, total_bal)`). Zero on the single-account scalar path, where
    /// the strategy's aggregate bakes the full (already-clamped) withdrawal.
    /// See the field doc. Read by a fold-owning sleeve overlay (e.g. the flex
    /// defense sleeve) to size its bucket credit-back exactly (t1zb).
    pub fn unapplied_attribution(&self) -> f64 {
        self.unapplied_attribution
    }

    /// Drain live lot quantities on `account_id` per `decrements` — used by
    /// the runner's realization step (merrillfront-meh) after emitting
    /// `TradeEvent::Sell`s, so subsequent turns see depleted lots. Each
    /// decrement subtracts `shares` from the lot with the matching `LotId`;
    /// unknown lot ids are ignored. Quantities are floored at zero (a sold
    /// lot never goes negative). Does NOT touch the cash balance — that
    /// debit is the strategy's `fold_accounts` responsibility.
    pub fn drain_lots(
        &mut self,
        account_id: &AccountId,
        decrements: &[crate::realization::LotDecrement],
    ) {
        self.require_unpooled_account(*account_id, "drain_lots");
        let Some(acct) = self.accounts.get_mut(account_id) else {
            return;
        };
        acct.drain_lots(decrements);
    }

    /// Apply a rebalance turnover (ADR 0043 §4) on one account, balance-neutral
    /// across its two sleeves. The runner computes the [`crate::rebalance::RebalancePlan`]
    /// from the post-fold (grown, embedded-gain-carrying) sleeve values and a
    /// target equity fraction.
    ///
    /// - **Sell side** (de-risk = sell equity, re-risk = sell bond): the sold
    ///   sleeve's value is reduced by the sell amount. For a taxable account
    ///   the caller realizes the sleeve first (via
    ///   [`crate::realization::realize_taxable_withdrawal`]) and passes the
    ///   resulting `decrements` so the lot quantities drain; the synthetic
    ///   price is unchanged by the value reduction because shares drop in
    ///   proportion.
    /// - **Buy side**: the bought sleeve's value is increased by the same
    ///   amount and a fresh [`RuntimeLot`] is added with `basis_per_unit ==
    ///   price` — the basis STEPS UP to the current synthetic price (a rebought
    ///   lot carries zero embedded gain at purchase). `price` is the bought
    ///   property's current weighted-unit price, or its retained quote after
    ///   a full exit. A previously unseen synthetic property starts at $100.
    ///
    /// Total account balance is unchanged (sell amount == buy amount), and the
    /// aggregate cache is left untouched (see the body comment — keeps the
    /// single-account `stock_fraction` cache scalar-pinned per ADR 0043 §5).
    /// Lot draining on the sold sleeve (taxable realization) is the caller's
    /// concern via [`Self::drain_lots`]; this method only moves value + adds
    /// the stepped-up bought lot.
    ///
    /// `seed` + `event_id_counter` mint the bought lot's [`LotId`] via the
    /// per-path counter ([`LotId::from_path_local`]), mirroring the runner's
    /// `next_event_id` (b6p / j515.7): the lot id is path-local — it is only
    /// matched against `LotDecrement.lot_id` within the SAME path's
    /// [`Self::drain_lots`] and its value never reaches any serialized /
    /// scored output — so a monotonic counter is sound and avoids the
    /// per-rebalance UUID-v7 `getentropy` syscall (`LotId::new`).
    pub fn apply_rebalance(
        &mut self,
        account_id: &AccountId,
        equity_sell: f64,
        bond_sell: f64,
        sale_date: Date,
        seed: u64,
        event_id_counter: &mut u64,
    ) {
        let _ = self.apply_rebalance_with_acquisitions(
            account_id,
            equity_sell,
            bond_sell,
            sale_date,
            seed,
            event_id_counter,
        );
    }

    /// The same rebalance, with exact newly minted identities for the journal.
    pub(crate) fn apply_rebalance_with_acquisitions(
        &mut self,
        account_id: &AccountId,
        equity_sell: f64,
        bond_sell: f64,
        sale_date: Date,
        seed: u64,
        event_id_counter: &mut u64,
    ) -> Vec<LotId> {
        self.require_unpooled_account(*account_id, "apply_rebalance_with_acquisitions");
        let cad_to_usd = self.tax_cad_to_usd();
        let Some(acct) = self.accounts.get_mut(account_id) else {
            return vec![];
        };
        if acct.purchase_policy.is_some() {
            let (asset, amount) = if equity_sell > 0. {
                acct.equity
                    .set_value((acct.equity.value() - equity_sell).max(0.));
                (AssetClass::Bond, equity_sell)
            } else if bond_sell > 0. {
                acct.bond.set_value((acct.bond.value() - bond_sell).max(0.));
                (AssetClass::Equity, bond_sell)
            } else {
                return vec![];
            };
            return acct.purchase_named(asset, amount, sale_date, cad_to_usd, |_, _, _| {
                let id = LotId::from_path_local(seed, *event_id_counter);
                *event_id_counter += 1;
                id
            });
        }
        // A legacy balance-only sleeve has no units to quote. As in
        // credit_minting_lot, keep it balance-only: minting shares for
        // just the increment would price them at the entire balance.
        let (from, to, amount) = if equity_sell > 0. {
            (&mut acct.equity, &mut acct.bond, equity_sell)
        } else {
            (&mut acct.bond, &mut acct.equity, bond_sell)
        };
        if amount > 0. && to.value() > 0. && to.pricing_units() == 0. {
            from.set_value((from.value() - amount).max(0.));
            to.set_value(to.value() + amount);
            return vec![];
        }
        // Exactly one side sells (plan_rebalance never sets both); the other is
        // bought with a stepped-up-basis lot.
        if equity_sell > 0.0 {
            Self::move_between_sleeves(
                &mut acct.equity,
                &mut acct.bond,
                equity_sell,
                AssetClass::Bond,
                acct.account_type,
                sale_date,
                seed,
                event_id_counter,
                cad_to_usd,
            );
        } else if bond_sell > 0.0 {
            Self::move_between_sleeves(
                &mut acct.bond,
                &mut acct.equity,
                bond_sell,
                AssetClass::Equity,
                acct.account_type,
                sale_date,
                seed,
                event_id_counter,
                cad_to_usd,
            );
        }
        // Deliberately do NOT recompute the aggregate cache: the rebalance is
        // balance-neutral (sell == buy), so the cached `balance` is still
        // correct, and the cached `stock_fraction` must stay as `fold_accounts`
        // pinned it (the strategy's VERBATIM target — ADR 0043 §5). Recomputing
        // the single-account cache from the now-rebalanced sleeves would shift
        // `final_stock_fraction_bits` by an f32 ULP and break the goldens, even
        // though band-0 brings emergent sf to ≈ target. The per-account sleeves
        // are authoritative for downstream realization; the aggregate sf cache
        // is a migration-era convenience.
        if equity_sell > 0. {
            vec![acct.bond.lots.last().unwrap().id]
        } else if bond_sell > 0. {
            vec![acct.equity.lots.last().unwrap().id]
        } else {
            vec![]
        }
    }

    /// ADR 0087 amendment: move `amount` of `sold_class` sleeve VALUE from `src`
    /// into the cash buffer account (`buffer_id`) as zero-gain cash — the buffer
    /// top-up's value half. The caller has already realized + drained the sold lots
    /// (taxable accounts) or is moving tax-free (tax-advantaged); this only shifts
    /// sleeve VALUE off `src` and credits the buffer. Balance-neutral across the two
    /// accounts (total unchanged), so the cached aggregate `balance` stays correct
    /// without a recompute, and — like [`Self::apply_rebalance`] — `stock_fraction`
    /// is deliberately left pinned (the per-account sleeves are authoritative for the
    /// next fold). Only ever called on a buffer-installed (`N>0`) path, so the `N=0`
    /// goldens never reach it.
    pub fn move_sleeve_value_to_buffer(
        &mut self,
        src: &AccountId,
        sold_class: AssetClass,
        amount: f64,
        buffer_id: &AccountId,
    ) {
        self.require_unpooled("move_sleeve_value_to_buffer");
        if amount <= 0.0 {
            return;
        }
        if let Some(acct) = self.accounts.get_mut(src) {
            match sold_class {
                AssetClass::Equity => acct
                    .equity
                    .set_value((acct.equity.value() - amount).max(0.0)),
                // Bond (and, defensively, any non-equity class) drains the bond
                // sleeve — `plan_buffer_topup` only ever emits Equity/Bond.
                _ => acct.bond.set_value((acct.bond.value() - amount).max(0.0)),
            }
        }
        if let Some(buf) = self.accounts.get_mut(buffer_id) {
            buf.credit_cash(amount);
        }
    }

    /// Move `amount` of value from `from` to `to`: reduce `from.value`,
    /// increase `to.value`, and add a stepped-up-basis lot to `to` (of class
    /// `to_class`) at its current synthetic price. Lot DRAINING on the `from`
    /// sleeve is the caller's responsibility via `drain_lots` in every wrapper.
    /// Sheltered turnover still disposes of shares even though it posts no
    /// personal capital-gain observation.
    #[allow(clippy::too_many_arguments)] // acquisition FX joins existing deterministic lot identity context
    fn move_between_sleeves(
        from: &mut Sleeve,
        to: &mut Sleeve,
        amount: f64,
        to_class: AssetClass,
        account_type: AccountType,
        sale_date: Date,
        seed: u64,
        event_id_counter: &mut u64,
        cad_to_usd: f64,
    ) {
        // Use the pre-buy live or retained property quote. An empty sleeve
        // does not reset a previously held property's share coordinate.
        let symbol = synthetic_symbol(to_class, account_type);
        let (price, weight) = to.purchase_quote(symbol.as_str());
        let quantity = amount / price;
        assert!(
            quantity.is_finite() && quantity > 0.,
            "invalid rebalance acquisition: amount={amount}, price={price}, weight={weight}"
        );
        to.unheld_quotes.remove(&symbol);
        from.set_value((from.value() - amount).max(0.0));
        to.set_value(to.value() + amount);
        let id = LotId::from_path_local(seed, *event_id_counter);
        *event_id_counter += 1;
        to.lots.push(RuntimeLot {
            fund_history: Some(tax::us::fund_loss::CashCapitalHistory::new(sale_date)),
            price_weight: weight,
            id,
            symbol,
            quantity,
            // Basis STEPS UP to the current synthetic price — a freshly bought
            // lot has zero embedded gain at purchase (ADR 0043 §4); identical
            // in both jurisdictions at acquisition (ADR 0096 §2).
            basis: acquired_basis(price, cad_to_usd),
            acquired_at: sale_date,
            purchased_at: Some(sale_date),
            asset_class: to_class,
        });
    }

    /// Debit per-account balances by an exogenous attribution (tax, insurance
    /// premiums, cash-value draws). Unlike [`Self::fold_accounts`], this
    /// applies the attribution directly on EVERY account count — including the
    /// single-account case — because an exogenous debit is a genuine balance
    /// reduction, not a per-account breakdown of a strategy's monolithic
    /// aggregate. Recomputes the aggregate cache from the parts. Balances floor
    /// at zero (a debit larger than a balance leaves it empty; "in arrears" is
    /// handled upstream).
    ///
    /// ## Lot state survives the debit (c5dw2x / ADR 0075)
    ///
    /// This used to `reseed_sleeves` — replacing the debited account's entire
    /// lot ledger with fresh basis==value synthetic lots, i.e. a FULL BASIS
    /// STEP-UP of the account on every exogenous debit, however small. Under
    /// the tax-aware chain, even a tiny premium debit erased the taxable
    /// account's embedded gains each month. Now:
    ///
    /// - `lots_already_drained == true` (a `Tax` debit whose lot sells the
    ///   runner's `realize_attribution` step already emitted + drained):
    ///   taxable-type accounts scale sleeve VALUES only
    ///   ([`RuntimeAccount::reconcile_to`]) — scaling quantities here too
    ///   would double-drain against that realization. Non-taxable types (no
    ///   lot drain in `realize_attribution`) take the pro-rata branch below.
    /// - `lots_already_drained == false` (`InsurancePremium` /
    ///   `CashValueDraw`, which realize nothing by design — ADR 0057 §4,
    ///   7iky): price-preserving pro-rata drain
    ///   ([`RuntimeAccount::drain_pro_rata`]) — values AND lot quantities
    ///   scale together, so per-share basis and the embedded-gain ratio are
    ///   unchanged. The debited dollars carry their pro-rata slice of
    ///   unrealized gain away untaxed — the documented premium-funding
    ///   simplification, bounded by the debit total.
    pub fn apply_exogenous_debit(
        &mut self,
        attribution: &BTreeMap<AccountId, Currency<USD>>,
        lots_already_drained: bool,
    ) {
        self.require_unpooled("apply_exogenous_debit");
        for (id, amount) in attribution {
            if let Some(acct) = self.accounts.get_mut(id) {
                let amt = amount.to_f64_lossy();
                let debited = (acct.balance() - amt).max(0.0);
                let realized_here = lots_already_drained
                    && matches!(
                        acct.account_type,
                        AccountType::Taxable | AccountType::CaNonRegistered
                    );
                if realized_here {
                    acct.reconcile_to(debited);
                } else {
                    acct.drain_pro_rata(debited);
                }
            }
        }
        self.recompute_aggregate_cache();
    }

    /// The runner's exogenous debit that realizes nothing by itself (a
    /// premium, a cash-value draw): [`Self::apply_exogenous_debit`]'s
    /// price-preserving pro-rata drain, returning the sale each drain makes
    /// at the account's quotes on `at`. Every share that leaves is sold: the
    /// caller reports the gains and takes the shares off the proved books.
    pub fn debit_selling(
        &mut self,
        attribution: &BTreeMap<AccountId, Currency<USD>>,
        at: Date,
    ) -> Vec<(AccountId, crate::realization::AccountWithdrawal)> {
        self.require_unpooled("apply_exogenous_debit");
        let valuation = self.accounting_valuation();
        let cad_to_usd = self.tax_cad_to_usd();
        let level = self.basis_price_level();
        let mut receipts = Vec::new();
        for (id, amount) in attribution {
            if let Some(acct) = self.accounts.get_mut(id) {
                let debited = (acct.balance() - amount.to_f64_lossy()).max(0.0);
                let chooser = proved::Chooser::of(
                    &self.proved,
                    *id,
                    (acct.account_type, acct.overlay_managed),
                    self.replacement_journal.account_owners().get(id),
                    level,
                );
                if let Some(receipt) =
                    acct.drain_pro_rata_selling(debited, at, cad_to_usd, valuation, &chooser)
                {
                    receipts.push((*id, receipt));
                }
            }
        }
        self.recompute_aggregate_cache();
        receipts
    }

    /// Realize and debit taxes from the same pre-payment holdings. Amounts use
    /// the existing attribution convention (native account-face currency).
    /// Subtract in Decimal before converting the remainder to f64: a complete
    /// debit must stay complete, and a small positive remainder must keep lots.
    /// Returned receipts are already applied; emit their gains without draining
    /// their lot decrements again.
    pub fn withdraw_tax_attribution(
        &mut self,
        attribution: &BTreeMap<AccountId, Currency<USD>>,
        at: Date,
    ) -> Vec<(AccountId, crate::realization::AccountWithdrawal)> {
        let valuation = self.accounting_valuation();
        let mut receipts = Vec::new();
        for (id, amount) in attribution {
            let Some(account) = self.accounts.get(id) else {
                continue;
            };
            if amount.amount() <= rust_decimal::Decimal::ZERO || account.balance() <= 0.0 {
                continue;
            }
            if self.has_bound_cash(*id) {
                let receipt = self
                    .withdraw_currency_cash(*id, *amount)
                    .expect("currency cash tax payment");
                receipts.push((*id, receipt));
                continue;
            }
            let level = self.basis_price_level();
            let account = self.accounts.get_mut(id).unwrap();
            let remaining = crate::realization::tax_remaining_balance(account, *amount);
            let chooser = proved::Chooser::of(
                &self.proved,
                *id,
                (account.account_type, account.overlay_managed),
                self.replacement_journal.account_owners().get(id),
                level,
            );
            let withdrawal = crate::realization::plan_tax_withdrawal(
                account, remaining, at, valuation, &chooser,
            );
            account.apply_tax_withdrawal(&withdrawal);
            receipts.push((*id, withdrawal.receipt));
        }
        self.recompute_aggregate_cache();
        receipts
    }

    /// Credit per-account balances by an exogenous attribution — the additive
    /// mirror of [`Self::apply_exogenous_debit`] (zrxu, ADR 0058). Consumers
    /// are tax-free dollar inflows with NO embedded gain (life-insurance death
    /// benefits, DI benefit months), applied post-fold at ADR 0051 step 5.
    /// Splits `amount` across the account's sleeves at its CURRENT stock
    /// fraction (so the proceeds follow the existing allocation) and mints one
    /// fresh basis==value lot per credited sleeve at the sleeve's current
    /// synthetic price ([`Sleeve::credit_minting_lot`]) — the credited dollars
    /// carry zero embedded gain, and the account's EXISTING lots (and their
    /// unrealized gain) survive. `at` stamps the minted lots' `acquired_at`
    /// so future growth on the proceeds gets a faithful LTCG/STCG split.
    /// Recomputes the aggregate cache from the parts.
    ///
    /// Pre-c5dw2x/ADR 0075 this `reseed_sleeves`-ed the whole account —
    /// a full basis step-up of every previously-held lot on each credit
    /// (monthly, for an on-claim DI benefit): the credit-side twin of the
    /// debit artifact documented on [`Self::apply_exogenous_debit`].
    ///
    /// **Depleted-estate note.** Crediting into a fully-drawn-down account
    /// (`balance() == 0`) splits at that account's `stock_fraction()`, which is
    /// `0.0` for an empty account — so the proceeds land 100% in the bond sleeve.
    /// This is harmless for scoring (the scorer reads the scalar `balance_f64()`,
    /// not the sleeve split) and the proceeds still land in full; it is only a
    /// sleeve-allocation cosmetic on a path that has already exhausted the
    /// portfolio. Documented so it is not a silent surprise.
    ///
    /// **Byte-identity when absent (the golden-safety bar).** This is a no-op
    /// unless called with a non-empty attribution: the runner only calls it
    /// inside a loop over `Action::ExogenousCredit`s, and an unknown account id
    /// leaves state untouched. The frictionless TPAW/SPAW/DasDP path emits no
    /// `ExogenousCredit`, so the existing goldens stay byte-identical — exactly
    /// as `apply_exogenous_debit` guarantees for its empty case.
    pub fn apply_exogenous_credit(
        &mut self,
        attribution: &BTreeMap<AccountId, Currency<USD>>,
        at: Date,
    ) {
        if self.bound_accounting() {
            self.try_apply_bound_exogenous_credit(attribution, at)
                .expect("pooled exogenous credit");
            return;
        }
        let valuation = self.accounting_valuation();
        let cad_to_usd = self.tax_cad_to_usd();
        for (id, amount) in attribution {
            if let Some(acct) = self.accounts.get_mut(id) {
                let amt = amount.to_f64_lossy();
                if amt <= 0.0 {
                    continue;
                }
                let acquired = acct.credit_investment(amt, at, cad_to_usd, *id, "exogenous");
                self.replacement_journal
                    .capture_staged(*id, acct, acquired, at, valuation)
                    .expect("valid original acquisition capture");
            }
        }
        self.settle_unbound_us(at);
        self.recompute_aggregate_cache();
    }

    /// Phase 1 of ONE pre-fold portfolio conversion (ADR 0051 step 4a) — a
    /// component-emitted [`crate::action::Action::Trade`] that moves realized
    /// wealth OUT of the investable portfolio BEFORE the income/withdrawal/return
    /// fold runs, so the strategy's wealth math at this turn and every later turn
    /// sees the reduced balance. The first consumer is the annuity premium at
    /// `t*` (merrillfront-n7b): a `Sell` converts investable wealth into a
    /// guaranteed-income stream registered separately (L1).
    ///
    /// **Two-phase by design (n4fo / ADR 0062 §1).** The funding sale now
    /// realizes a taxable capital gain exactly like an in-fold rebalance/
    /// withdrawal sale, so the runner orchestrates it in two steps mirroring the
    /// rebalance path:
    ///
    /// 1. [`Self::pre_fold_sale_plan`] (pure) computes the dollar proceeds and
    ///    runs [`crate::realization::realize_taxable_withdrawal`] on the SOLD
    ///    sleeve, returning the LTCG/STCG income + per-lot sells/decrements.
    /// 2. The runner emits those via `MCRunner::emit_taxable_realization` (which
    ///    appends `TradeEvent::Sell` + `IncomeObserved` AND drains the lots),
    ///    then calls [`Self::apply_pre_fold_sale_debit`] to reduce the sleeve's
    ///    *value* by the proceeds and recompute the aggregate cache — the
    ///    balance-only effect this seam has always had.
    ///
    /// This mirrors the rebalance-turnover split (`realize_taxable_withdrawal` →
    /// `emit_taxable_realization` → `apply_rebalance`): the gain emission +
    /// lot-drain is the realization helper's job; the value move is the
    /// portfolio-state mutator's job. A `Buy` is NOT a portfolio→external
    /// conversion (it re-deploys in-portfolio cash, a fold/allocation concern),
    /// so both phases ignore `Buy`s — the pre-fold site is the wealth-OUT seam.
    ///
    /// **Byte-identity when absent (the golden-safety bar).** Both phases are
    /// no-ops unless an `Action::Trade { side: Sell }` is present: the runner
    /// only invokes them inside a loop over `Action::Trade`s, an unknown account
    /// id or a non-`Sell` side yields `None`/no-op, and the frictionless
    /// TPAW/SPAW/DasDP path emits no `Trade`. So the existing goldens stay
    /// byte-identical — exactly as `realize_net_flow` / `apply_exogenous_debit`
    /// already guarantee for their empty cases.
    ///
    /// **Cache note.** After the debit, `recompute_aggregate_cache` leaves the
    /// single-account `stock_fraction` at its *emergent* (post-sell) value until
    /// the turn's `fold_portfolio` re-pins it to the strategy's target. No
    /// current consumer reads the fraction between this step and the fold (they
    /// read `total_balance()` as the wealth input), but a future one that did
    /// would observe the transient drift.
    ///
    /// Compute (pure) the realization for ONE pre-fold premium `Sell` — phase 1
    /// of the two-phase seam (phase 2 is [`Self::apply_pre_fold_sale_debit`]).
    /// Classifies the symbol to its sleeve, derives the dollar proceeds at ADR 0041
    /// synthetic per-sleeve price (`proceeds = (quantity · price).min(value)`,
    /// the exact amount the seam has always debited), and runs
    /// [`crate::realization::realize_taxable_withdrawal`] for `amount =
    /// proceeds`. Returns `None` for a `Buy`, an unknown account, or a
    /// degenerate sleeve (no shares / no value / non-positive quantity) — the
    /// same guards the prior single-phase method used, so absence stays a no-op.
    /// `sale_date` (the turn date) is the holding-period split key for
    /// LTCG/STCG. Immutable: the runner emits + drains + debits from the plan.
    pub fn pre_fold_sale_plan(
        &self,
        trade: &crate::action::TradeDecision,
        sale_date: Date,
    ) -> Option<PreFoldSale> {
        use crate::action::TradeSide;
        // Pre-fold conversion = wealth OUT of the portfolio. Only a Sell
        // reduces the investable balance here; a Buy re-deploys in-portfolio
        // cash (fold/allocation concern), so it is ignored at this seam.
        if trade.side != TradeSide::Sell {
            return None;
        }
        let acct = self.accounts.get(&trade.account)?;
        // Read the sleeve holding this symbol. Classify by symbol exactly as
        // the seeding path does (`classify`), so a SYNTH_BONDS sell hits the
        // bond sleeve and everything else the equity sleeve.
        let asset_class = classify(&trade.symbol);
        let sleeve = match asset_class {
            AssetClass::Bond => &acct.bond,
            _ => &acct.equity,
        };
        // Synthetic per-sleeve price (ADR 0041): value / Σ shares. Proceeds =
        // quantity · price. Guard the degenerate sleeve (no shares / no value):
        // nothing to realize, leave untouched.
        let total_shares = sleeve.pricing_units();
        if total_shares <= 0.0 || sleeve.value() <= 0.0 || trade.quantity <= 0.0 {
            return None;
        }
        let price = sleeve.common_quote();
        // An overlay computes its full-sale quantity from value / price.
        // Close the sleeve when that round trip misses by a few ULPs:
        // independently rounding the two residuals invents a new price.
        let proceeds = if trade.quantity >= total_shares * (1. - 8. * f64::EPSILON) {
            sleeve.value()
        } else {
            trade.quantity * price
        };
        // Realize the SOLD sleeve at the synthetic price for `proceeds` dollars
        // — the SAME helper an in-fold rebalance/withdrawal sale uses. With
        // `amount = proceeds` the helper's `fraction = (amount/value).clamp` is
        // identical to the prior inline `proceeds/value` (proceeds <= value via
        // the `.min` above, so the clamp is a no-op), so the lot decrements are
        // byte-identical to the prior single-phase drain.
        let realization = acct.realize_withdrawal_at_fx(
            sleeve,
            proceeds,
            sale_date,
            self.tax_cad_to_usd(),
            &self.lot_chooser(trade.account),
        );
        Some(PreFoldSale {
            account: trade.account,
            asset_class,
            proceeds,
            realization,
        })
    }

    /// Apply phase 2 of a pre-fold premium `Sell`: reduce the SOLD sleeve's
    /// *value* by `proceeds` and recompute the aggregate cache. The lot
    /// quantities are drained separately by `MCRunner::emit_taxable_realization`
    /// (from the [`PreFoldSale::realization`] decrements), mirroring how the
    /// rebalance path splits lot-drain (`emit_taxable_realization`) from the
    /// value move (`apply_rebalance`). A no-op for an unknown account.
    pub fn apply_pre_fold_sale_debit(
        &mut self,
        account: &AccountId,
        asset_class: AssetClass,
        proceeds: f64,
    ) {
        self.require_unpooled("apply_pre_fold_sale_debit");
        let Some(acct) = self.accounts.get_mut(account) else {
            return;
        };
        let sleeve = match asset_class {
            AssetClass::Bond => &mut acct.bond,
            _ => &mut acct.equity,
        };
        sleeve.set_value((sleeve.value() - proceeds).max(0.0));
        self.recompute_aggregate_cache();
    }

    /// Recompute the aggregate cache (`balance`, `stock_fraction`) from the
    /// per-account map, restoring the module invariant after a per-account
    /// mutation.
    ///
    /// The single-account case is short-circuited: the aggregate equals the
    /// sole account's fields *exactly*, avoiding the `(bal·sf)/bal` round
    /// trip whose final f32 bit can differ from `sf`. This is what keeps the
    /// golden `final_stock_fraction_bits` byte-identical.
    fn recompute_aggregate_cache(&mut self) {
        // Numéraire-aware (ADR 0068 §2): a CAD account contributes its
        // realized-rate USD value. `self.cad_to_usd == None` (every USD-only
        // household, every golden) ⇒ `balance_in_numeraire == balance` ⇒
        // byte-identical to the pre-ADR raw sum.
        let rate = self.cad_to_usd;
        if self.accounts.len() == 1 {
            let acct = self.accounts.values().next().expect("len == 1");
            self.balance = acct.balance_in_numeraire(rate);
            self.stock_fraction = acct.stock_fraction();
            return;
        }
        let balance: f64 = self
            .accounts
            .values()
            .map(|a| a.balance_in_numeraire(rate))
            .sum();
        let stock_total: f64 = self
            .accounts
            .values()
            .map(|a| a.balance_in_numeraire(rate) * a.stock_fraction() as f64)
            .sum();
        self.balance = balance;
        self.stock_fraction = if balance > 0.0 {
            (stock_total / balance) as f32
        } else {
            0.0
        };
    }
}

impl RuntimeAccount {
    pub(crate) fn realize_withdrawal_at_fx(
        &self,
        sleeve: &Sleeve,
        amount: f64,
        at: Date,
        fx: f64,
        chooser: &proved::Chooser<'_>,
    ) -> crate::realization::Realization {
        // The books choose the lots, where the path keeps them.
        let sold = if amount > 0.0 && sleeve.value() > 0.0 {
            (amount / sleeve.value()).clamp(0., 1.)
        } else {
            0.
        };
        let rule = if self.lot_selection.is_proportional() {
            proved::Rule::ProRata { sold }
        } else {
            proved::Rule::HighestBasis {
                retained: 1. - sold,
            }
        };
        if sold > 0.
            && let Some(chosen) = chooser.sold(sleeve, rule)
        {
            return crate::realization::realize_chosen(sleeve, &chosen, at, fx);
        }
        if self.lot_selection.is_proportional() {
            return crate::realization::realize_taxable_withdrawal_at_fx(sleeve, amount, at, fx);
        }
        let retained = if amount > 0. && sleeve.value() > 0. {
            1. - (amount / sleeve.value()).clamp(0., 1.)
        } else {
            1.
        };
        let selected = crate::lot_selection::select(sleeve, retained, self.lot_selection)
            .expect("validated explicit lot-selection book");
        crate::realization::realize_selected_lots_at_fx(sleeve, &selected.sold, at, fx)
            .expect("valid selected withdrawal")
    }
    /// Acquire new investments without changing the basis or age of old shares.
    /// Also used by exogenous credits and reinvested net dividends.
    fn credit_investment(
        &mut self,
        amount: f64,
        at: Date,
        cad_to_usd: f64,
        account: AccountId,
        source: &str,
    ) -> Vec<(AssetClass, LotId)> {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut acquired = Vec::new();
        let equity = amount * f64::from(self.stock_fraction());
        if self.purchase_policy.is_some() {
            for (asset, dollars) in [
                (AssetClass::Equity, equity),
                (AssetClass::Bond, amount - equity),
            ] {
                acquired.extend(
                    self.purchase_named(
                        asset,
                        dollars,
                        at,
                        cad_to_usd,
                        |symbol, sleeve, dollars| {
                            purchases::purchase_identity(
                                account, at, source, symbol, sleeve, dollars,
                            )
                        },
                    )
                    .into_iter()
                    .map(|id| (asset, id)),
                );
            }
            return acquired;
        }
        let kind = self.account_type;
        for (sleeve, dollars, asset) in [
            (&mut self.equity, equity, AssetClass::Equity),
            (&mut self.bond, amount - equity, AssetClass::Bond),
        ] {
            let symbol = synthetic_symbol(asset, kind);
            let symbol = symbol.as_str();
            let before = sleeve.lots.len();
            // No wall clock or random UUID in path state. Account, turn,
            // channel and existing ledger distinguish acquisitions; both hash
            // halves are domain-separated. Identical replay has identical ids.
            let hash = |half: u8| {
                let mut h = DefaultHasher::new();
                (
                    half,
                    account,
                    at,
                    source,
                    symbol,
                    before,
                    sleeve.lots.last().map(|l| l.id),
                    dollars.to_bits(),
                )
                    .hash(&mut h);
                h.finish()
            };
            let id = LotId::from_path_local(hash(0), hash(1));
            sleeve.credit_minting_lot(dollars, at, asset, symbol, cad_to_usd);
            if sleeve.lots.len() > before {
                sleeve.lots[before].id = id;
                acquired.push((asset, id));
            }
        }
        acquired
    }

    /// Total market value = sum of sleeve values, in the account's OWN currency
    /// ([`Self::currency`]). For a `Usd` account this is already the numéraire;
    /// for a `Cad` account it is a CAD value — use [`Self::balance_in_numeraire`]
    /// to read it in USD.
    pub fn balance(&self) -> f64 {
        self.equity.value() + self.bond.value()
    }

    /// Market value converted to the USD numéraire at the realized CAD→USD
    /// `rate` (ADR 0068 §2). Mirrors `CashflowView::amount_in_usd_f64`: a `Cad`
    /// account with `Some(rate)` is converted via the domain primitive; a `Usd`
    /// account, or a `Cad` account with `None` (parity, 1 CAD = 1 USD), passes
    /// through at face value. So an all-`Usd` portfolio is byte-identical to the
    /// raw [`Self::balance`] sum for any `rate`.
    pub fn balance_in_numeraire(&self, rate: Option<ExchangeRate<CAD, USD>>) -> f64 {
        match (self.currency, rate) {
            (CurrencyFacet::Cad, Some(rate)) => {
                let cad = Currency::<CAD>::from_f64(self.balance());
                convert(cad, rate).to_f64_lossy()
            }
            _ => self.balance(),
        }
    }
    /// Emergent equity fraction (ADR 0043); 0.0 when the account is empty.
    pub fn stock_fraction(&self) -> f32 {
        let total = self.balance();
        if total > 0.0 {
            (self.equity.value() / total) as f32
        } else {
            0.0
        }
    }
    /// All lots across both sleeves (Phase-1 whole-account realization;
    /// Phase 3 moves realization per sleeve).
    pub fn lots_iter(&self) -> impl Iterator<Item = &RuntimeLot> {
        self.equity.lots.iter().chain(self.bond.lots.iter())
    }

    /// Migration/test seed: split `balance` into Equity/Bond sleeves at
    /// `stock_fraction`, each with one synthetic lot (basis == value, so
    /// zero embedded gain — matches the prior scalar shim's behavior).
    fn from_scalar(balance: f64, stock_fraction: f32, account_type: AccountType) -> Self {
        let (equity, bond) = Self::synth_sleeves(balance, stock_fraction, account_type);
        Self {
            equity,
            bond,
            currency: CurrencyFacet::Usd,
            account_type,
            overlay_managed: false,
            purchase_policy: None,
            cash_growth: Default::default(),
            lot_selection: Default::default(),
        }
    }

    /// Build a synthetic Equity/Bond sleeve pair from a target balance and
    /// stock fraction. Each sleeve gets one synthetic lot of shares at the
    /// synthetic share price (basis == value, so zero embedded gain) when its
    /// value is positive; empty otherwise.
    fn synth_sleeves(
        balance: f64,
        stock_fraction: f32,
        account_type: AccountType,
    ) -> (Sleeve, Sleeve) {
        let eqv = balance * stock_fraction as f64;
        let bdv = balance - eqv;
        let price = f64::from(portfolio::units::SYNTHETIC_SHARE_PRICE);
        let mk = |value: f64, ac: AssetClass| {
            Sleeve::new(
                value,
                if value > 0.0 {
                    vec![RuntimeLot {
                        fund_history: None,
                        price_weight: price,
                        id: LotId::new(),
                        symbol: synthetic_symbol(ac, account_type),
                        quantity: value / price,
                        basis: acquired_basis(price, reference_cad_usd()),
                        acquired_at: Date::from_ymd(2000, 1, 1).expect("valid"),
                        purchased_at: None,
                        asset_class: ac,
                    }]
                } else {
                    vec![]
                },
            )
        };
        (mk(eqv, AssetClass::Equity), mk(bdv, AssetClass::Bond))
    }

    // `reseed_sleeves` (overwrite both sleeves with fresh basis==value lots)
    // is GONE (3m8gmf): on an account holding appreciated lots it was a full
    // basis step-up — the c5dw2x artifact class. Every caller migrated to the
    // lot-preserving [`Self::reconcile_to`] / [`Self::drain_pro_rata`] /
    // [`Sleeve::credit_minting_lot`] (ADR 0075). Do not reintroduce it.

    /// ADR 0043 §5 per-sleeve GROWTH: each sleeve's *value* grows by its own
    /// leg return (equity by `r_a`, bond by `r_b`), keeping its lots and share
    /// counts untouched. The synthetic per-sleeve price (`value / Σ q`) rises,
    /// so the sleeve carries *embedded gain* — which is exactly why a later
    /// de-risking rebalance realizes a real gain (subsumes cgr). In exact
    /// arithmetic this preserves the blended-return identity
    /// `eq·(1+r_a) + bd·(1+r_b) = balance·(1 + sf·r_a + (1-sf)·r_b)`, so the
    /// aggregate total matches the strategy's monolithic scalar up to f64 ULP
    /// (the scalar is retained verbatim for the cache — see `fold_accounts`).
    fn grow_sleeves(&mut self, returns_a: f64, returns_b: f64) {
        // merrillfront-7iky Task 2: `InsuranceCashValue` accounts are
        // NON-MARKET — their balance is driven solely by the life-insurance
        // overlay's premium credits / declared accumulation (a later task),
        // never by the market sleeve returns. Skip growth here. Net cashflow
        // (`reconcile_to`) still applies, so an overlay-driven credit/debit and
        // any attributed flow land normally.
        // The cash buffer's contract is zero real return (ADR 0087). It must
        // not inherit the bond sleeve's total return or an investment coupon.
        if constant_priced(self.account_type) {
            return;
        }
        let prices = [self.equity.common_quote(), self.bond.common_quote()];
        for (sleeve, price, factor) in [
            (&mut self.equity, prices[0], 1. + returns_a),
            (&mut self.bond, prices[1], 1. + returns_b),
        ] {
            let units = sleeve.pricing_units();
            if units > 0. {
                let price = price * factor;
                // Mark unchanged custody from its updated source quote. Growing
                // price and aggregate value independently accumulates rounding
                // until an otherwise valid long path fails quote validation.
                sleeve.set_value(price * units);
                sleeve
                    .retain_source_quote(price)
                    .expect("market mark preserves unit pricing");
            } else {
                sleeve.set_value(sleeve.value() * factor);
            }
        }
        self.equity.advance_unheld_quotes(1.0 + returns_a);
        self.bond.advance_unheld_quotes(1.0 + returns_b);
    }

    /// Compact adjacent exact-field cohorts without changing sale/matching order,
    /// optionally recording identities for a separate custody ledger. Its
    /// qualifier can keep distinct property/unit bindings in separate groups;
    /// callers without a separate ledger pass `()` to retain the native policy.
    /// The custody guard may decline an otherwise equivalent merge when its
    /// exact quantity cannot be represented as one lot. Keeping the sources is
    /// always valid; compaction must never quantize their shares.
    pub(crate) fn coalesce_long_term_recording<K: Ord>(
        &mut self,
        today: Date,
        mut receipts: Option<&mut Vec<LotMerge>>,
        qualifier: impl Fn(&RuntimeLot) -> K,
        custody_allows: impl Fn(&[LotId], LotId, f64) -> bool,
    ) {
        for sleeve in [&mut self.equity, &mut self.bond] {
            let mut compact: Vec<RuntimeLot> = Vec::with_capacity(sleeve.lots.len());
            let (mut prefix_units, mut total_units) = (
                quotes::PricingUnits::default(),
                quotes::PricingUnits::default(),
            );
            let mut previous_key: Option<K> = None;
            let mut sources = Vec::new();
            let mut flush = |sources: &mut Vec<LotId>, destination| {
                if let Some(receipts) = receipts.as_deref_mut()
                    && sources.len() > 1
                {
                    receipts.push(LotMerge {
                        sources: std::mem::take(sources),
                        destination,
                    });
                }
                sources.clear();
            };
            for lot in std::mem::take(&mut sleeve.lots)
                .into_iter()
                .filter(|l| l.quantity > 0.)
            {
                let key = qualifier(&lot);
                let next_units = total_units.adding(lot.quantity * lot.price_weight);
                let merge = compact.last().is_some_and(|previous| {
                    let quantity = previous.quantity + lot.quantity;
                    let outside_window = |l: &RuntimeLot| {
                        l.purchased_at.is_none_or(|at| {
                            at <= today
                                && !tax::replacement_window::Window::STATUTORY
                                    .contains_delta(at.days_until(&today))
                        })
                    };
                    let same_future_holding =
                        (crate::realization::is_long_term(previous.acquired_at, today)
                            && crate::realization::is_long_term(lot.acquired_at, today))
                            || (previous.acquired_at == lot.acquired_at
                                && lot.purchased_at.is_some_and(|at| at <= today));
                    previous_key.as_ref() == Some(&key)
                        // Never round away a share residue or change the
                        // aggregate pricing units (hence the source quote).
                        && quantity.is_finite()
                        && quantity - previous.quantity == lot.quantity
                        && quantity - lot.quantity == previous.quantity
                        && prefix_units.adding(quantity * lot.price_weight).identical(next_units)
                        && previous.symbol == lot.symbol
                        && previous.asset_class == lot.asset_class
                        && previous.price_weight.to_bits() == lot.price_weight.to_bits()
                        && previous.basis.us_per_unit.to_bits() == lot.basis.us_per_unit.to_bits()
                        && previous.basis.ca_per_unit.to_bits() == lot.basis.ca_per_unit.to_bits()
                        && previous.purchased_at == lot.purchased_at
                        && previous.fund_history == lot.fund_history
                        && outside_window(previous) && outside_window(&lot)
                        && same_future_holding
                        && custody_allows(&sources, lot.id, quantity)
                });
                if merge {
                    let previous = compact.last_mut().unwrap();
                    previous.quantity += lot.quantity;
                    previous.acquired_at = previous.acquired_at.max(lot.acquired_at);
                    sources.push(lot.id);
                } else {
                    if let Some(previous) = compact.last() {
                        flush(&mut sources, previous.id);
                    }
                    sources.push(lot.id);
                    prefix_units = total_units;
                    compact.push(lot);
                    previous_key = Some(key);
                }
                total_units = next_units;
            }
            if let Some(previous) = compact.last() {
                flush(&mut sources, previous.id);
            }
            sleeve.lots = compact;
        }
    }

    /// Apply tax holdings computed from retained quantities, never by
    /// subtracting an almost-full floating-point sale again.
    pub(crate) fn apply_tax_withdrawal(&mut self, withdrawal: &crate::realization::TaxWithdrawal) {
        for (index, (sleeve, value, fraction)) in [
            (
                &mut self.equity,
                withdrawal.equity_remaining,
                withdrawal.equity_retained_fraction,
            ),
            (
                &mut self.bond,
                withdrawal.bond_remaining,
                withdrawal.bond_retained_fraction,
            ),
        ]
        .into_iter()
        .enumerate()
        {
            let quotes = sleeve.disposal_quotes();
            sleeve.set_value(value);
            for lot in &mut sleeve.lots {
                lot.quantity = match &withdrawal.selected_retained {
                    Some(retained) => retained[index][&lot.id],
                    None => lot.quantity * fraction,
                };
            }
            sleeve.lots.retain(|lot| lot.quantity > 0.0);
            sleeve.retain_exited_quotes(quotes);
        }
    }

    /// Price, debit and drain a consumption withdrawal atomically, the
    /// floating-point book choosing its lots (tests).
    #[cfg(test)]
    fn withdraw_for_consumption(
        &mut self,
        amount: f64,
        priority: SleevePriority,
        at: Date,
        valuation: cashflow::accounting::AccountingValuation,
        charitable_inkind: f64,
    ) -> crate::realization::AccountWithdrawal {
        self.withdraw_for_consumption_chosen(
            amount,
            priority,
            at,
            valuation,
            charitable_inkind,
            &proved::Chooser::none(),
        )
    }

    /// [`Self::withdraw_for_consumption`], its lots chosen by `chooser`.
    fn withdraw_for_consumption_chosen(
        &mut self,
        amount: f64,
        priority: SleevePriority,
        at: Date,
        valuation: cashflow::accounting::AccountingValuation,
        charitable_inkind: f64,
        chooser: &proved::Chooser<'_>,
    ) -> crate::realization::AccountWithdrawal {
        let receipt = crate::realization::plan_account_withdrawal_chosen(
            self,
            amount,
            priority,
            at,
            valuation,
            charitable_inkind,
            chooser,
        );
        self.apply_consumption_withdrawal(&receipt, None);
        receipt
    }

    /// Apply an already-priced consumption receipt. Exact accounting adapters
    /// supply final quantities; those must not be subtracted a second time.
    pub(crate) fn apply_consumption_withdrawal(
        &mut self,
        receipt: &crate::realization::AccountWithdrawal,
        retained: Option<&BTreeMap<domain::id::LotId, f64>>,
    ) {
        let equity_quotes = self.equity.disposal_quotes();
        let bond_quotes = self.bond.disposal_quotes();
        let prices = [self.equity.common_quote(), self.bond.common_quote()];
        let priced = [
            self.equity.pricing_units() > 0.,
            self.bond.pricing_units() > 0.,
        ];
        let remaining = (self.balance() - receipt.amount).max(0.0);
        if let Some(retained) = retained {
            for lot in self.equity.lots.iter_mut().chain(&mut self.bond.lots) {
                if let Some(quantity) = retained.get(&lot.id) {
                    lot.quantity = *quantity;
                }
            }
        } else {
            self.drain_lots(&receipt.equity.decrements);
            self.drain_lots(&receipt.bond.decrements);
        }
        self.equity
            .set_value((self.equity.value() - receipt.equity_debit).max(0.0));
        self.bond
            .set_value((remaining - self.equity.value()).max(0.0));
        if remaining == 0.0 && retained.is_none() {
            // Receipts above still report the gift, sale and taxable gain.
            // Complete liquidation leaves no fractional share/value remnants
            // for future market growth or contributions to resurrect. A bound
            // accounting adapter instead owns exact retained custody and its
            // source-quoted value; scalar cancellation cannot discard it.
            self.equity.clear_positions();
            self.bond.clear_positions();
        }
        if retained.is_none() && remaining > 0. {
            // Value the retained shares at the same pre-sale quotes. Subtracting
            // almost the entire balance (then assigning bonds as a residual)
            // can erase a positive holding while its share receipt survives.
            // Bound adapters supply their own exact custody and valuation.
            for (sleeve, price, had_units) in [
                (&mut self.equity, prices[0], priced[0]),
                (&mut self.bond, prices[1], priced[1]),
            ] {
                if !had_units {
                    // Legacy balance-only sleeves have no priced custody;
                    // their scalar debit above remains authoritative.
                    continue;
                }
                sleeve.set_value(price * sleeve.pricing_units());
                sleeve
                    .retain_source_quote(price)
                    .expect("withdrawal preserves source quote");
            }
        }
        // No zero-value lot husks may survive a liquidation and contaminate
        // the price/basis of a later contribution.
        self.equity.lots.retain(|lot| lot.quantity > 0.0);
        self.bond.lots.retain(|lot| lot.quantity > 0.0);
        // Full withdrawal cleanup may remove a rounding remainder left by
        // gift and sale decrements. Keep the original pre-disposal quote.
        self.equity.retain_exited_quotes(equity_quotes);
        self.bond.retain_exited_quotes(bond_quotes);
    }

    fn drain_lots(&mut self, decrements: &[crate::realization::LotDecrement]) {
        let equity_quotes = self.equity.disposal_quotes();
        let bond_quotes = self.bond.disposal_quotes();
        // Index lots by id once — a per-decrement linear search is
        // O(decrements x lots), and a pro-rata realization emits one
        // decrement per lot, making the turn O(lots^2) (measured as the
        // dominant cost of canonical tax-aware paths: ~10k lots by the
        // late horizon). Same lots found, same arithmetic, same order —
        // byte-identical.
        let index: std::collections::HashMap<domain::id::LotId, (bool, usize)> = self
            .equity
            .lots
            .iter()
            .enumerate()
            .map(|(i, l)| (l.id, (true, i)))
            .chain(
                self.bond
                    .lots
                    .iter()
                    .enumerate()
                    .map(|(i, l)| (l.id, (false, i))),
            )
            .collect();
        for dec in decrements {
            if let Some(&(in_equity, i)) = index.get(&dec.lot_id) {
                let lot = if in_equity {
                    &mut self.equity.lots[i]
                } else {
                    &mut self.bond.lots[i]
                };
                lot.quantity = (lot.quantity - dec.shares).max(0.0);
            }
        }
        self.equity.retain_exited_quotes(equity_quotes);
        self.bond.retain_exited_quotes(bond_quotes);
    }

    /// Reconcile both sleeve *values* to sum exactly to `target_total` by
    /// scaling each proportionally, keeping the lot ledgers (so embedded gain
    /// and the equity/bond split are preserved). This is where the net
    /// per-turn cashflow (the strategy's monolithic withdrawal/income, already
    /// baked into `aggregate_ending_balance`) lands on the sleeve values —
    /// applied EXACTLY ONCE here in the fold. The month's basket (runner,
    /// at the next opening) only *redistributes* value between sleeves to
    /// hit the target allocation (balance-neutral); it does not re-debit the
    /// withdrawal. On an empty (zero-value) account the target is routed to
    /// the equity sleeve as a synthetic lot so the account still reconciles.
    /// [`Self::reconcile_to`] under an explicit sleeve priority (tk mj9r9k).
    ///
    /// [`SleevePriority::ProRata`] delegates verbatim, so the default arm is
    /// byte-identical. The directional variants apply only to a NET DRAW
    /// (`target_total < current`): a net credit has no "which sleeve funds it"
    /// question — Estrada's rule is about funding withdrawals — so inflows fall
    /// through to the pro-rata scaling in every arm.
    ///
    /// The drained sleeve is floored at zero and the shortfall spills to the
    /// other, so an oversized draw can never drive a sleeve negative. The bond
    /// sleeve stays anchored as the residual (`target − equity`), preserving
    /// `reconcile_to`'s bit-exact sleeve-sum identity (ADR 0043 §5).
    fn reconcile_to_sourced(&mut self, target_total: f64, priority: SleevePriority) {
        let current = self.balance();
        let draw = current - target_total;
        // Inflows, empty accounts, and the pro-rata arm keep the original path.
        if target_total == 0.0
            || priority == SleevePriority::ProRata
            || draw <= 0.0
            || current <= 0.0
        {
            return self.reconcile_to(target_total);
        }
        let (equity, bond) = (self.equity.value(), self.bond.value());
        let new_equity = match priority {
            SleevePriority::ProRata => unreachable!("handled above"),
            SleevePriority::BondFirst => {
                // Drain bonds; only the shortfall past the bond sleeve touches
                // equity.
                let shortfall = (draw - bond).max(0.0);
                (equity - shortfall).max(0.0)
            }
            SleevePriority::EquityFirst => (equity - draw).max(0.0),
        };
        self.equity.set_value(new_equity);
        self.bond.set_value(target_total - new_equity);
    }

    /// Each lot's quantity, to see what a scalar reconciliation clears.
    fn held_quantities(&self) -> Vec<(domain::id::LotId, f64)> {
        self.lots_iter()
            .filter(|lot| lot.quantity > 0.)
            .map(|lot| (lot.id, lot.quantity))
            .collect()
    }

    fn reconcile_to(&mut self, target_total: f64) {
        if target_total == 0.0 {
            // The unbound scalar path can finish spending a few ULPs before
            // its separately priced receipt. Do not leave positive quantities
            // at a zero quote for the next month's growth or contribution.
            // Bound custody never uses this legacy scalar reconciliation.
            self.equity.clear_positions();
            self.bond.clear_positions();
            return;
        }
        let current = self.balance();
        if current > 0.0 {
            let scale = target_total / current;
            if (scale - 1.0).abs() > f64::EPSILON {
                // Scale sleeve *values* only — lot share counts are untouched
                // here. The synthetic per-sleeve price (`value / Σ q`)
                // therefore reflects both the growth step and this net
                // cashflow, and the runner's rebalance at the next opening
                // drains lot quantities exactly once when it realizes. Scaling
                // quantities here too would double-reduce shares against that
                // realization. The bond sleeve is anchored as the residual
                // (`target − equity`) so the sleeve sum is bit-exact to
                // `target_total` (keeps the single-account aggregate identity
                // exact — ADR 0043 §5).
                // Multiplication can round one ULP above the whole account
                // when bonds are empty. A negative residual would trigger a
                // fictitious rebalance and mint zero-priced bond custody.
                let scaled_bonds = self.bond.value() * scale;
                self.equity
                    .set_value((self.equity.value() * scale).min(target_total));
                self.bond.set_value(target_total - self.equity.value());
                if self.bond.value() == 0. && scaled_bonds > 0. {
                    // A positive sleeve smaller than the account's rounding
                    // unit must retain its value. Put the residual in equity.
                    self.bond.set_value(scaled_bonds);
                    self.equity.set_value(target_total - scaled_bonds);
                }
            }
        } else {
            // Legacy scalar reconciliation has no acquisition date. Retain
            // its synthetic basis convention, but do not reset an exited
            // property's quote or assert an actual historical purchase.
            self.equity.clear_positions();
            self.bond.clear_positions();
            self.equity.credit_minting_lot(
                target_total,
                Date::from_ymd(2000, 1, 1).expect("valid"),
                AssetClass::Equity,
                "SYNTH_STOCKS",
                reference_cad_usd(),
            );
            for lot in &mut self.equity.lots {
                lot.purchased_at = None;
            }
        }
    }

    /// Price-preserving pro-rata drain to `target_total` (c5dw2x / ADR 0075):
    /// scale both sleeve values AND every lot quantity by the same factor, so
    /// the synthetic per-sleeve price (`value / Σq`) — and with it per-share
    /// basis and the embedded-gain ratio — is unchanged. The exogenous-debit
    /// analogue of a sale whose realization is deliberately not reported
    /// (insurance premiums, ADR 0057 §4). Compare [`Self::reconcile_to`],
    /// which scales values ONLY — for the seams where the runner drains lot
    /// quantities itself, exactly once.
    ///
    /// `target_total <= 0` empties both sleeves (values zero, lots cleared),
    /// leaving no zero-value lot husks for a later credit to misprice.
    /// [`Self::drain_pro_rata`], returning the sale it makes of the shares
    /// that leave, at the sleeves' quotes: none if nothing leaves.
    fn drain_pro_rata_selling(
        &mut self,
        target_total: f64,
        at: Date,
        cad_to_usd: f64,
        valuation: cashflow::accounting::AccountingValuation,
        chooser: &proved::Chooser<'_>,
    ) -> Option<crate::realization::AccountWithdrawal> {
        let current = self.balance();
        if current <= 0.0 {
            return None;
        }
        let (kept, amount) = if target_total <= 0.0 {
            (0.0, current)
        } else {
            let scale = target_total / current;
            if (scale - 1.0).abs() <= f64::EPSILON {
                return None;
            }
            (scale, current - target_total)
        };
        // The same part of every lot, as the books choose it where the path
        // keeps them; the floating-point book scales its values and keeps
        // what the sale leaves of each lot.
        let sold = |sleeve: &Sleeve| {
            let rule = proved::Rule::ProRata { sold: 1.0 - kept };
            chooser.sold(sleeve, rule).unwrap_or_else(|| {
                sleeve
                    .lots
                    .iter()
                    .map(|lot| (lot.id, lot.quantity - lot.quantity * kept))
                    .collect()
            })
        };
        let (equity_sold, bond_sold) = (sold(&self.equity), sold(&self.bond));
        let receipt = crate::realization::AccountWithdrawal {
            valuation,
            account_type: self.account_type,
            amount,
            equity_debit: self.equity.value() * (1.0 - kept),
            bond_debit: self.bond.value() * (1.0 - kept),
            equity: crate::realization::realize_chosen(&self.equity, &equity_sold, at, cad_to_usd),
            bond: crate::realization::realize_chosen(&self.bond, &bond_sold, at, cad_to_usd),
            charitable_fmv: 0.0,
            gifts: Vec::new(),
        };
        let before: BTreeMap<domain::id::LotId, f64> =
            self.lots_iter().map(|lot| (lot.id, lot.quantity)).collect();
        self.drain_pro_rata(target_total);
        for (sleeve, sold) in [
            (&mut self.equity, &equity_sold),
            (&mut self.bond, &bond_sold),
        ] {
            for lot in &mut sleeve.lots {
                let held = before.get(&lot.id).copied().unwrap_or(lot.quantity);
                lot.quantity = match sold.get(&lot.id) {
                    Some(&shares) if shares >= held => 0.,
                    Some(&shares) => held - shares,
                    None => held,
                };
            }
            sleeve.lots.retain(|lot| lot.quantity > 0.0);
        }
        Some(receipt)
    }

    fn drain_pro_rata(&mut self, target_total: f64) {
        let current = self.balance();
        if current <= 0.0 {
            return;
        }
        if target_total <= 0.0 {
            self.equity.clear_positions();
            self.bond.clear_positions();
            return;
        }
        let scale = target_total / current;
        if (scale - 1.0).abs() <= f64::EPSILON {
            return;
        }
        let equity_quotes = self.equity.disposal_quotes();
        let bond_quotes = self.bond.disposal_quotes();
        // Scaling can round the equity a hair above the target when the bond
        // sleeve holds nothing; cap it so the residual is never negative.
        self.equity
            .set_value((self.equity.value() * scale).min(target_total));
        // Bond anchored as the residual so the sleeve sum is bit-exact to
        // `target_total` (mirrors `reconcile_to`).
        self.bond.set_value(target_total - self.equity.value());
        for lot in self.equity.lots.iter_mut().chain(self.bond.lots.iter_mut()) {
            lot.quantity *= scale;
        }
        self.equity.retain_exited_quotes(equity_quotes);
        self.bond.retain_exited_quotes(bond_quotes);
    }

    /// Project from a `portfolio::AccountHoldings`. Decimal → f64 at the
    /// boundary.
    ///
    /// Phase-2 (ADR 0043) seeding: each projected lot is classified by symbol
    /// ([`classify`]) into the equity or bond sleeve. Each sleeve's `value` is
    /// the sum of its lots' synthetic-price-at-seed market values
    /// (`quantity · market_unit_price`). Tax cost never weights exposure. The
    /// account is worth its lots at those quotes plus `h.cash`, so
    /// `equity.value + bond.value == lot values + h.cash`. Cash beside quoted
    /// lots is modeled in the safe sleeve, at the same opening unit price as
    /// the other accounts' synthetic bonds. Its total basis is its amount.
    fn from_holdings(
        h: &AccountHoldings,
        account_type: AccountType,
        currency: CurrencyFacet,
    ) -> Self {
        use rust_decimal::Decimal;
        let mut equity = Sleeve::default();
        let mut bond = Sleeve::default();
        let quoted = h.lots.iter().any(|l| {
            l.quantity.amount() > Decimal::ZERO && l.market_unit_price.amount() > Decimal::ZERO
        });
        let cash_lot = (quoted && h.cash.amount() > Decimal::ZERO).then(|| {
            let unit = Decimal::from(portfolio::units::SYNTHETIC_SHARE_PRICE);
            portfolio::Lot {
                id: LotId::new(),
                symbol: synthetic_symbol(AssetClass::Bond, account_type),
                quantity: domain::quantity::Quantity::new(h.cash.amount() / unit),
                us_basis: h.cash,
                ca_cost: Currency::new(h.cash.amount() / domain::currency::REFERENCE_CAD_USD),
                market_unit_price: Currency::new(unit),
                // No acquisition date is known: take the synthetic date this
                // file gives every lot it makes without one, and claim no
                // actual purchase.
                acquired_at: Date::from_ymd(2000, 1, 1).expect("valid"),
                purchased_at: None,
            }
        });
        for l in h.lots.iter().chain(cash_lot.iter()) {
            let basis = LotBasis {
                us_per_unit: l.us_per_share(),
                ca_per_unit: l.ca_per_share(),
            };
            let quantity = l.quantity.amount().to_f64().unwrap_or(0.0);
            let asset_class = classify(&l.symbol);
            let market_value = quantity * l.market_unit_price.to_f64_lossy();
            let runtime_lot = RuntimeLot {
                fund_history: None,
                price_weight: l.market_unit_price.to_f64_lossy(),
                id: l.id,
                symbol: l.symbol.clone(),
                quantity,
                basis,
                acquired_at: l.acquired_at,
                purchased_at: l.purchased_at,
                asset_class,
            };
            match asset_class {
                AssetClass::Bond => {
                    bond.set_value(bond.value() + market_value);
                    bond.lots.push(runtime_lot);
                }
                _ => {
                    equity.set_value(equity.value() + market_value);
                    equity.lots.push(runtime_lot);
                }
            }
        }

        // Preserve relative quotes while retaining the existing common-price
        // coordinate for uniform-price and dollar-normalized opening books.
        // This changes no quantity or cost. A multi-security sleeve can no
        // longer sell every security at one arbitrary average quote.
        for sleeve in [&mut equity, &mut bond] {
            let shares: f64 = sleeve.lots.iter().map(|lot| lot.quantity).sum();
            let common_price = if shares > 0.0 {
                sleeve.value() / shares
            } else {
                0.0
            };
            for lot in &mut sleeve.lots {
                lot.price_weight = if common_price > 0.0 {
                    lot.price_weight / common_price
                } else {
                    // Unmarked legacy books retain their old synthetic unit;
                    // this is not a certificate of a sourced market quote.
                    1.0
                };
            }
        }

        // With no quoted lots, the account is worth its cash, held without lots
        // or as the value of lots that have no quote.
        if !quoted {
            let cash = h.cash.to_f64_lossy();
            if account_type == AccountType::Cash {
                // Currency has no security lots. Keep it out of equity exposure;
                // the cash return contract controls growth independently of bonds.
                bond.set_value(cash);
            } else {
                // No lots (or zero-value lots): the cash is invested in equity.
                // Matches the prior Phase-1 behavior for the lot-free case.
                equity.set_value(cash);
            }
        }

        Self {
            equity,
            bond,
            currency,
            account_type,
            overlay_managed: false,
            purchase_policy: None,
            cash_growth: Default::default(),
            lot_selection: Default::default(),
        }
    }
}

/// Coarse 2-sleeve classification (ADR 0043 §1, corrected by ADR 0107): routes a
/// lot to the equity or bond (safe) sleeve by its symbol. Delegates to the
/// shared [`AssetClass::classify_symbol`] so the simulator and the read-model
/// viewer classify identically — `SYNTH_BONDS` and real bond-ETF tickers (BSV,
/// BND, …) → [`AssetClass::Bond`]; `SYNTH_STOCKS`, equity ETFs, single names,
/// and unmapped tickers → [`AssetClass::Equity`]. Earlier versions incorrectly
/// treated every real bond ticker as equity.
fn classify(symbol: &Symbol) -> AssetClass {
    AssetClass::classify_symbol(symbol)
}

#[cfg(test)]
pub mod test_helpers {
    //! Test-only constructors that bypass the
    //! [`PortfolioState::from_holdings`] projection path. Production code
    //! always projects from a [`Holdings`] snapshot; tests use these
    //! helpers to skip the event-log roundtrip.

    use super::*;

    /// Convenience for tests: a single auto-created account with the
    /// given balance and stock_fraction (no lots). The aggregate cache
    /// fields are seeded from the same scalars.
    pub fn single_account_state(balance: f64, stock_fraction: f32) -> PortfolioState {
        single_account_state_with_id(AccountId::new(), balance, stock_fraction)
    }

    /// Like [`single_account_state`] but the caller picks the
    /// [`AccountId`] (useful when a test needs to round-trip through
    /// `PortfolioState::account(&id)`).
    pub fn single_account_state_with_id(
        id: AccountId,
        balance: f64,
        stock_fraction: f32,
    ) -> PortfolioState {
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id,
            RuntimeAccount::from_scalar(balance, stock_fraction, AccountType::Taxable),
        );
        PortfolioState {
            balance,
            stock_fraction,
            accounts,
            cad_to_usd: None,
            tax_fx_pinned: false,
            investment_income: Vec::new(),
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            sleeve_priority: SleevePriority::ProRata,
            unapplied_attribution: 0.0,
            consumption_withdrawals: None,
            charitable_inkind_remaining: 0.0,
            consumption_refund: None,
            cash_buffer: None,
            replacement_journal: ReplacementJournal::default(),
            usd_cash_book: None,
            cad_cash_book: None,
            housing: None,
            housing_receipt: None,
            housing_book: None,
            funding_policy: Default::default(),
            tax_arrears: Vec::new(),
            unpaid_premiums: 0.0,
            unpaid_spending: 0.0,
            proved: Default::default(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::test_helpers::{single_account_state, single_account_state_with_id};
    use super::*;
    use domain::currency::Currency;
    use domain::quantity::Quantity;
    use domain::time::Timestamp;
    use portfolio::state::Lot;
    use rust_decimal::Decimal;

    fn date() -> Date {
        Date::from_ymd(2026, 1, 1).unwrap()
    }

    #[test]
    // Independently authored rational amounts exercise decimal/f64 boundaries.
    fn native_tax_payment_preserves_fx_depletion_and_paid_arrears_accounting() {
        use crate::action::{Action, ExogenousDebitKind, TaxObligation};
        use crate::runner::{EmitCtx, SellEmission, apply_exogenous_debits};
        use cashflow::{CashflowEvent, TaxJurisdiction, TaxYear};
        use events::{Actor, EventLog, SystemActor};
        for currency in [CurrencyFacet::Usd, CurrencyFacet::Cad] {
            for realize in [true, false] {
                for mode in 0..3 {
                    let (mut p, id) = appreciated_state(AccountType::Taxable);
                    let a = p.accounts.get_mut(&id).unwrap();
                    a.currency = currency;
                    a.equity.set_value(1_000_000.0 / 3.0);
                    a.bond.set_value(2_000_000.0 / 7.0);
                    let native = Currency::<USD>::from_f64_retain(a.balance()).amount();
                    let fx = Decimal::new(731_234_567_891, 12);
                    p.set_cad_to_usd(Some(ExchangeRate::new(fx, Timestamp::from_date(date()))));
                    let rate = if currency == CurrencyFacet::Cad {
                        fx
                    } else {
                        Decimal::ONE
                    };
                    let available = native * rate;
                    let due = match mode {
                        0 => available / Decimal::from(2),
                        1 => available - Decimal::new(1, 12),
                        _ => available * Decimal::from(2),
                    };
                    let first = due / Decimal::from(3);
                    let mut log = EventLog::in_memory();
                    let actor = Actor::System(SystemActor::InitialPlanIngest);
                    let mut counter = 0;
                    apply_exogenous_debits(
                        realize,
                        SellEmission::Forensic,
                        &[Action::ExogenousDebit {
                            per_account_attribution: BTreeMap::new(),
                            kind: ExogenousDebitKind::Tax {
                                payments: vec![
                                    TaxObligation {
                                        jurisdiction: TaxJurisdiction::Us,
                                        year: TaxYear(2026),
                                        amount: Currency::new(first),
                                    },
                                    TaxObligation {
                                        jurisdiction: TaxJurisdiction::Ca,
                                        year: TaxYear(2026),
                                        amount: Currency::new(due - first),
                                    },
                                ],
                            },
                        }],
                        &mut p,
                        &mut EmitCtx {
                            log: &mut log,
                            t: Timestamp::from_date(date()),
                            actor: &actor,
                            seed: 991,
                            event_id_counter: &mut counter,
                        },
                        &BTreeMap::from([(
                            id,
                            domain::TaxAttribution::SoleOwner(domain::id::MemberId::new()),
                        )]),
                    );
                    let paid: Decimal = log
                        .iter()
                        .filter_map(|e| cashflow::codec::decode(e).ok())
                        .filter_map(|e| match e {
                            CashflowEvent::TaxPaid { amount, .. } => Some(amount.amount()),
                            _ => None,
                        })
                        .sum();
                    assert_eq!(paid, due.min(available));
                    let unpaid: Decimal = p
                        .take_unpaid_tax_for_payment()
                        .into_iter()
                        .map(|o| o.amount.amount())
                        .sum();
                    assert_eq!(paid + unpaid, due);
                    if !realize {
                        assert!(
                            !log.iter()
                                .filter_map(|e| cashflow::codec::decode(e).ok())
                                .any(|e| matches!(e, CashflowEvent::IncomeObserved { .. }))
                        );
                    }
                    let after = p.account(&id).unwrap();
                    for sleeve in [&after.equity, &after.bond] {
                        assert!(
                            sleeve.value() <= 0.0 || sleeve.lots.iter().any(|l| l.quantity > 0.0)
                        );
                    }
                    if mode == 2 {
                        assert_eq!(after.balance(), 0.0);
                        assert!(after.equity.lots.is_empty() && after.bond.lots.is_empty());
                    } else {
                        assert!(after.balance() > 0.0);
                    }
                    p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.0)]));
                }
            }
        }
    }

    #[test]
    fn tax_after_gift_rebalance_and_coalescing_keeps_live_holdings() {
        for mode in 0..3 {
            let (mut p, id) = appreciated_state(AccountType::Taxable);
            let valuation = p.accounting_valuation();
            p.accounts.get_mut(&id).unwrap().withdraw_for_consumption(
                700.0,
                SleevePriority::ProRata,
                date(),
                valuation,
                200.0,
            );
            p.coalesce_long_term_lots(date());
            p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.1)]));
            let sleeve = &p.account(&id).unwrap().equity;
            let sell = sleeve.value() * 0.25;
            let realization = crate::realization::realize_taxable_withdrawal_at_fx(
                sleeve,
                sell,
                date(),
                p.tax_cad_to_usd(),
            );
            p.drain_lots(&id, &realization.decrements);
            p.apply_rebalance(&id, sell, 0.0, date(), 991, &mut 0);
            let available =
                Currency::<USD>::from_f64_retain(p.account(&id).unwrap().balance()).amount();
            let debit = match mode {
                0 => available / Decimal::from(2),
                1 => available - Decimal::new(1, 12),
                _ => available,
            };
            p.withdraw_tax_attribution(&BTreeMap::from([(id, Currency::new(debit))]), date());
            p.coalesce_long_term_lots(date());
            for s in [
                &p.account(&id).unwrap().equity,
                &p.account(&id).unwrap().bond,
            ] {
                assert!(s.value() <= 0.0 || s.lots.iter().any(|l| l.quantity > 0.0));
            }
            p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.1)]));
            if mode < 2 {
                assert!(p.total_balance() > 0.0);
            } else {
                assert_eq!(p.total_balance(), 0.0);
            }
        }
    }

    #[test]
    fn tax_withdrawal_preserves_tiny_holdings_and_both_tax_bases() {
        tax_withdrawal_basis_case(crate::lot_selection::LotSelection::Proportional);
    }

    #[test]
    fn selected_tax_withdrawal_preserves_tiny_holdings_and_both_tax_bases() {
        tax_withdrawal_basis_case(crate::lot_selection::LotSelection::UsHighestBasisWithinSecurity);
    }

    fn tax_withdrawal_basis_case(selection: crate::lot_selection::LotSelection) {
        use cashflow::TaxFacet;
        for kind in [
            AccountType::Taxable,
            AccountType::CaNonRegistered,
            AccountType::RothIra,
        ] {
            for equities in [true, false] {
                for bonds in [true, false] {
                    if !equities && !bonds {
                        continue;
                    }
                    for mode in 0..5 {
                        let (mut p, id) = appreciated_state(kind);
                        p.install_lot_selection(selection).unwrap();
                        let a = p.accounts.get_mut(&id).unwrap();
                        if equities {
                            a.equity.set_value(1_000_000.0 / 3.0);
                        } else {
                            a.equity = Sleeve::default();
                        }
                        if bonds {
                            a.bond.set_value(2_000_000.0 / 7.0);
                        } else {
                            a.bond = Sleeve::default();
                        }
                        let before = a.clone();
                        let available = Currency::<USD>::from_f64_retain(before.balance()).amount();
                        let debit = match mode {
                            0 => Decimal::ZERO,
                            1 => available / Decimal::from(4),
                            // Smaller than one ULP of the starting balance.
                            2 => available - Decimal::new(1, 12),
                            3 => available,
                            _ => available * Decimal::from(2),
                        };
                        let receipts = p.withdraw_tax_attribution(
                            &BTreeMap::from([(id, Currency::new(debit))]),
                            date(),
                        );
                        let after = p.account(&id).unwrap();
                        let expected = Currency::<USD>::new((available - debit).max(Decimal::ZERO))
                            .to_f64_lossy();
                        assert!((after.balance() - expected).abs() <= expected * 1e-14);
                        if mode == 2 {
                            assert!(after.balance() > 0.0);
                        }
                        if mode >= 3 {
                            assert_eq!(after.balance(), 0.0);
                            assert!(after.equity.lots.is_empty() && after.bond.lots.is_empty());
                        }
                        for (old, new) in
                            [(&before.equity, &after.equity), (&before.bond, &after.bond)]
                        {
                            assert!(
                                new.value() <= 0.0 || new.lots.iter().any(|l| l.quantity > 0.0)
                            );
                            if mode == 2 && old.value() > 0.0 {
                                assert!(new.value() > 0.0);
                            }
                        }
                        // Sold gains plus the remaining embedded gains equal
                        // the original gains in each jurisdiction independently.
                        for facet in [TaxFacet::RealizedLTCGUS, TaxFacet::RealizedGainCA] {
                            let gains = |a: &RuntimeAccount| {
                                [&a.equity, &a.bond]
                                    .into_iter()
                                    .map(|s| {
                                        crate::realization::realize_taxable_withdrawal_at_fx(
                                            s,
                                            s.value(),
                                            date(),
                                            p.tax_cad_to_usd(),
                                        )
                                        .income
                                        .iter()
                                        .filter(|x| x.facet == facet)
                                        .map(|x| x.amount)
                                        .sum::<f64>()
                                    })
                                    .sum::<f64>()
                            };
                            let sold: f64 = receipts
                                .iter()
                                .flat_map(|(_, r)| r.equity.income.iter().chain(&r.bond.income))
                                .filter(|x| x.facet == facet)
                                .map(|x| x.amount)
                                .sum();
                            assert!((sold + gains(after) - gains(&before)).abs() < 1e-7);
                        }
                        p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.2)]));
                        // A later deposit must always create a live holding.
                        p.apply_exogenous_credit(
                            &BTreeMap::from([(id, Currency::from_f64(500.0))]),
                            date(),
                        );
                        let after_credit = p.account(&id).unwrap();
                        for sleeve in [&after_credit.equity, &after_credit.bond] {
                            assert!(
                                sleeve.value() <= 0.0
                                    || sleeve.lots.iter().any(|l| l.quantity > 0.0)
                            );
                        }
                        if mode >= 3 {
                            let a = p.account(&id).unwrap();
                            let sale = crate::realization::realize_taxable_withdrawal_at_fx(
                                &a.bond,
                                a.bond.value(),
                                date(),
                                p.tax_cad_to_usd(),
                            );
                            assert!(sale.income.iter().all(|line| line.amount.abs() < 1e-10));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn selected_tax_debit_removes_high_basis_lots_without_changing_security_mix() {
        use crate::lot_selection::LotSelection;
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        let a = p.accounts.get_mut(&id).unwrap();
        let template = a.equity.lots[0].clone();
        a.equity.set_value(400.);
        a.equity.lots = [
            ("A", 10., 1., 5.),
            ("A", 5., 2., 30.),
            ("B", 4., 1., 9.),
            ("B", 4., 4., 16.),
        ]
        .into_iter()
        .map(|(sym, q, w, b)| {
            let mut lot = template.clone();
            lot.id = LotId::new();
            lot.symbol = Symbol::new(sym);
            lot.quantity = q;
            lot.price_weight = w;
            lot.basis = LotBasis {
                us_per_unit: b,
                ca_per_unit: b * 2.,
            };
            lot
        })
        .collect();
        a.bond = Sleeve::default();
        let ids: Vec<_> = a.equity.lots.iter().map(|l| l.id).collect();
        p.recompute_aggregate_cache();
        p.install_lot_selection(LotSelection::UsHighestBasisWithinSecurity)
            .unwrap();
        let receipts =
            p.withdraw_tax_attribution(&BTreeMap::from([(id, Currency::from_f64(200.))]), date());
        let remaining = &p.accounts[&id].equity;
        assert_eq!(remaining.value(), 200.);
        assert_eq!(remaining.lots.len(), 2);
        assert_eq!(remaining.lots[0].id, ids[0]);
        assert_eq!(remaining.lots[0].quantity, 10.);
        assert_eq!(remaining.lots[1].id, ids[3]);
        assert_eq!(remaining.lots[1].quantity, 2.5);
        assert!(
            (receipts[0]
                .1
                .equity
                .sells
                .iter()
                .map(|l| l.quantity * l.unit_proceeds)
                .sum::<f64>()
                - 200.)
                .abs()
                < 1e-12
        );
        assert_eq!(p.total_balance(), 200.);
    }

    #[test]
    fn lot_selection_admission_is_atomic_and_survives_cloning() {
        use crate::lot_selection::LotSelection;
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        let mut cad = p.accounts[&id].clone();
        cad.currency = CurrencyFacet::Cad;
        let cad_id = AccountId::new();
        p.accounts.insert(cad_id, cad);
        assert!(
            p.install_lot_selection(LotSelection::UsHighestBasisWithinSecurity)
                .is_err()
        );
        assert!(
            p.accounts
                .values()
                .all(|a| a.lot_selection.is_proportional())
        );
        p.accounts.remove(&cad_id);
        p.install_lot_selection(LotSelection::UsHighestBasisWithinSecurity)
            .unwrap();
        for book in [p.clone(), p.clone_without_lots()] {
            assert_eq!(
                book.accounts[&id].lot_selection,
                LotSelection::UsHighestBasisWithinSecurity
            );
        }
        p.install_lot_selection(LotSelection::Proportional).unwrap();
        assert!(p.accounts[&id].lot_selection.is_proportional());
    }

    /// A non-parity realized CAD→USD rate (0.80 = SYNTH_CADUSD level 1.25) for
    /// the ADR 0068 numéraire-conversion tests.
    fn cad_usd_080() -> ExchangeRate<CAD, USD> {
        ExchangeRate::new(Decimal::new(8, 1), Timestamp::from_date(date()))
    }

    #[test]
    fn complete_withdrawal_after_partial_gift_clears_values_and_lots() {
        for kind in [AccountType::Taxable, AccountType::CaNonRegistered] {
            for priority in [
                SleevePriority::ProRata,
                SleevePriority::BondFirst,
                SleevePriority::EquityFirst,
            ] {
                for gift in [0.0, 100_000.0 / 7.0, 1_000_000.0 / 3.0] {
                    for excess in [0.0, 10_000.0] {
                        let (mut p, id) = appreciated_state(kind);
                        let account = p.accounts.get_mut(&id).unwrap();
                        account.equity.set_value(1_000_000.0 / 3.0);
                        account.equity.lots[0].quantity = 1_000.0 / 13.0;
                        account.bond.set_value(2_000_000.0 / 7.0);
                        let before = account.clone();
                        let receipt = account.withdraw_for_consumption(
                            before.balance() + excess,
                            priority,
                            date(),
                            cashflow::accounting::AccountingValuation::new(
                                Decimal::ONE,
                                Decimal::new(8, 1),
                            )
                            .unwrap(),
                            gift,
                        );
                        assert_eq!(receipt.amount, before.balance());
                        assert_eq!(receipt.equity_debit, before.equity.value());
                        assert_eq!(receipt.bond_debit, before.bond.value());
                        assert_eq!(account.equity.value(), 0.0);
                        assert_eq!(account.bond.value(), 0.0);
                        assert!(account.equity.lots.is_empty());
                        assert!(account.bond.lots.is_empty());
                        // The gift is not a sale. Only the cash-funded share
                        // realizes either jurisdiction's original tax basis.
                        for (sleeve, sale, proceeds) in [
                            (
                                &before.equity,
                                &receipt.equity,
                                before.equity.value() - receipt.charitable_fmv,
                            ),
                            (&before.bond, &receipt.bond, before.bond.value()),
                        ] {
                            let cash: f64 = sale
                                .sells
                                .iter()
                                .map(|s| s.quantity * s.unit_proceeds)
                                .sum();
                            assert!((cash - proceeds).abs() < 1e-8);
                            for (facet, fx, basis) in [
                                (
                                    cashflow::TaxFacet::RealizedLTCGUS,
                                    1.0,
                                    sleeve
                                        .lots
                                        .iter()
                                        .map(|l| l.quantity * l.basis.us_per_unit)
                                        .sum::<f64>(),
                                ),
                                (
                                    cashflow::TaxFacet::RealizedGainCA,
                                    0.8,
                                    sleeve
                                        .lots
                                        .iter()
                                        .map(|l| l.quantity * l.basis.ca_per_unit)
                                        .sum::<f64>(),
                                ),
                            ] {
                                let gain: f64 = sale
                                    .income
                                    .iter()
                                    .filter(|l| l.facet == facet)
                                    .map(|l| l.amount)
                                    .sum();
                                let expected = proceeds / fx - basis * (proceeds / sleeve.value());
                                assert!((gain - expected).abs() < 1e-8);
                            }
                        }
                        // A later deposit must acquire fresh basis, without
                        // resurrecting any shares from the liquidated holding.
                        account.equity.credit_minting_lot(
                            100.0,
                            date(),
                            AssetClass::Equity,
                            "SYNTH_STOCKS",
                            0.8,
                        );
                        assert_eq!(account.equity.lots.len(), 1);
                        let quote = before.equity.value() / before.equity.pricing_units()
                            * before.equity.lots[0].price_weight;
                        assert_eq!(account.equity.lots[0].quantity, 100.0 / quote);
                        assert_eq!(account.equity.lots[0].basis.us_per_unit, quote);
                        assert_eq!(account.equity.lots[0].basis.ca_per_unit, quote / 0.8);
                        p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.2)]));
                        assert!((p.total_balance() - 120.0).abs() < 1e-10);
                    }
                }
            }
        }
    }

    #[test]
    fn equity_liquidation_after_partial_gift_preserves_remaining_bonds() {
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        let account = p.accounts.get_mut(&id).unwrap();
        account.equity.set_value(500_000.0 / 3.0);
        account.equity.lots[0].quantity = 500.0 / 11.0;
        account.bond.set_value(2_000_000.0 / 7.0);
        let equity = account.equity.value();
        let bond = account.bond.clone();
        let receipt = account.withdraw_for_consumption(
            equity,
            SleevePriority::EquityFirst,
            date(),
            cashflow::accounting::AccountingValuation::new(Decimal::ONE, Decimal::new(8, 1))
                .unwrap(),
            100_000.0 / 7.0,
        );
        assert_eq!(receipt.equity_debit, equity);
        assert_eq!(receipt.bond_debit, 0.0);
        assert_eq!(account.equity.value(), 0.0);
        assert!(account.equity.lots.is_empty());
        assert_eq!(account.bond.lots, bond.lots);
        assert!((account.bond.value() - bond.value()).abs() < 1e-8);
        p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.0)]));
        assert!((p.total_balance() - bond.value()).abs() < 1e-8);
    }

    #[test]
    fn partial_withdrawal_keeps_even_a_small_live_remainder() {
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        let account = p.accounts.get_mut(&id).unwrap();
        account.equity.set_value(1_000_000.0 / 3.0);
        account.equity.lots[0].quantity = 1_000.0 / 13.0;
        account.bond = Sleeve::default();
        let before = account.equity.value();
        let amount = before - 1e-7;
        let receipt = account.withdraw_for_consumption(
            amount,
            SleevePriority::ProRata,
            date(),
            cashflow::accounting::AccountingValuation::new(Decimal::ONE, Decimal::new(8, 1))
                .unwrap(),
            100_000.0 / 7.0,
        );
        assert!(receipt.equity_debit < before);
        assert!(account.equity.value() > 0.0);
        assert!(account.equity.lots.iter().any(|lot| lot.quantity > 0.0));
        let remaining = account.equity.value();
        p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.2)]));
        assert!((p.account(&id).unwrap().equity.value() - remaining * 1.2).abs() < 1e-20);
    }

    proptest::proptest! {
        #[test]
        fn full_withdrawal_clears_split_and_tiny_lots(
            equity in 1.0f64..1e6,
            bond in 0.0f64..1e6,
            quantity in 1e-14f64..1e4,
            gift_fraction in 0.0f64..1.0,
            split in 0.01f64..0.99,
            priority in 0usize..3,
        ) {
            let (mut p, id) = appreciated_state(AccountType::Taxable);
            let account = p.accounts.get_mut(&id).unwrap();
            account.equity.set_value(equity);
            account.bond.set_value(bond);
            account.equity.lots[0].quantity = quantity * split;
            let mut other = account.equity.lots[0].clone();
            other.id = LotId::new();
            other.quantity = quantity * (1.0 - split);
            other.basis.us_per_unit = 0.5;
            account.equity.lots.push(other);
            let priority = [SleevePriority::ProRata, SleevePriority::BondFirst,
                SleevePriority::EquityFirst][priority];
            account.withdraw_for_consumption(
                account.balance(), priority, date(), cashflow::accounting::AccountingValuation::new(Decimal::ONE, Decimal::new(8, 1)).unwrap(), equity * gift_fraction,
            );
            proptest::prop_assert_eq!(account.balance(), 0.0);
            proptest::prop_assert!(account.equity.lots.is_empty());
            proptest::prop_assert!(account.bond.lots.is_empty());
            p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.0)]));
        }
    }

    #[test]
    fn full_consumption_with_gift_leaves_no_unbacked_equity() {
        let mut p = PortfolioState::new(1000., 0.5);
        let id = *p.account_ids().next().unwrap();
        let a = p.accounts.get_mut(&id).unwrap();
        a.equity.set_value(947733.5120142308);
        a.bond.set_value(269338.0169113406);
        a.equity.lots[0].quantity = 328799.8652040626;
        let balance = a.balance();
        let receipt = a.withdraw_for_consumption(
            balance,
            SleevePriority::ProRata,
            date(),
            cashflow::accounting::AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
            189877.56896611425,
        );
        assert_eq!(receipt.amount, balance);
        assert_eq!(a.equity.value(), 0.);
        assert_eq!(a.bond.value(), 0.);
        assert!(a.equity.lots.is_empty());
        assert!(a.bond.lots.is_empty());
        p.recompute_aggregate_cache();
        p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 1.0)]));
        assert_eq!(p.total_balance(), 0.);
    }

    #[test]
    fn security_returns_preserve_both_bases_and_company_identity() {
        for kind in [AccountType::Taxable, AccountType::CaNonRegistered] {
            let (mut p, id) = appreciated_state(kind);
            let a = p.accounts.get_mut(&id).unwrap();
            let mut first = a.equity.lots[0].clone();
            first.symbol = Symbol::new("A");
            first.quantity = 1000.0;
            first.basis.us_per_unit = 0.8;
            first.basis.ca_per_unit = 1.2;
            let mut second = first.clone();
            second.id = LotId::new();
            second.symbol = Symbol::new("B");
            second.quantity = 2000.0;
            a.equity.lots = vec![first, second]; // price 1; total basis 2400 / 3600
            p.apply_security_returns(&BTreeMap::from([("A".into(), 2.0), ("B".into(), 0.5)]));
            p.coalesce_long_term_lots(date());
            let sleeve = &p.account(&id).unwrap().equity;
            assert_eq!(sleeve.lots.len(), 2);
            assert_eq!(sleeve.value(), 3000.0);
            let us: f64 = sleeve
                .lots
                .iter()
                .map(|l| l.quantity * l.basis.us_per_unit)
                .sum();
            let ca: f64 = sleeve
                .lots
                .iter()
                .map(|l| l.quantity * l.basis.ca_per_unit)
                .sum();
            assert!((us - 2400.0).abs() < 1e-8);
            assert!((ca - 3600.0).abs() < 1e-8);
            assert_eq!(sleeve.lots[0].symbol.as_str(), "A");
            assert_eq!(sleeve.lots[0].quantity, 1000.0);
            assert_eq!(sleeve.lots[1].quantity, 2000.0);
            assert_eq!(sleeve.lots[0].price_weight, 2.0);
            assert_eq!(sleeve.lots[1].price_weight, 0.5);
            assert_eq!(sleeve.lots[0].basis.us_per_unit, 0.8);
            assert_eq!(sleeve.lots[0].basis.ca_per_unit, 1.2);
            // Native sale arithmetic sees A's $1200 gain and B's $600 loss.
            let sale =
                crate::realization::realize_taxable_withdrawal(sleeve, sleeve.value(), date());
            assert_eq!(sale.sells[0].quantity, 1000.0);
            assert_eq!(sale.sells[0].unit_proceeds, 2.0);
            assert_eq!(sale.sells[1].quantity, 2000.0);
            assert_eq!(sale.sells[1].unit_proceeds, 0.5);
            let mut unshocked = p.clone();
            unshocked
                .apply_security_returns(&BTreeMap::from([("A".into(), 0.5), ("B".into(), 2.0)]));
            let original = &unshocked.account(&id).unwrap().equity;
            let other =
                crate::realization::realize_taxable_withdrawal(original, original.value(), date());
            assert_eq!(sale.income.len(), other.income.len());
            for (a, b) in sale.income.iter().zip(&other.income) {
                assert_eq!(a.facet, b.facet);
                assert!((a.amount - b.amount).abs() < 1e-8);
            } // Same aggregate value and bases, despite different issuer outcomes.
            assert_eq!(p.account(&id).unwrap().bond.value(), 600.0);
            p.step_up_us_basis(&id, 1.0, date());
            let inherited = &p.account(&id).unwrap().equity;
            let inherited_us: f64 = inherited
                .lots
                .iter()
                .map(|l| l.quantity * l.basis.us_per_unit)
                .sum();
            let inherited_ca: f64 = inherited
                .lots
                .iter()
                .map(|l| l.quantity * l.basis.ca_per_unit)
                .sum();
            assert!((inherited_us - inherited.value()).abs() < 1e-8);
            assert!((inherited_ca - 3600.0).abs() < 1e-8);
            assert_eq!(inherited.lots[0].basis.us_per_unit, 2.0);
            assert_eq!(inherited.lots[1].basis.us_per_unit, 0.5);
        }
    }

    #[test]
    fn inherited_recent_lots_have_fmv_basis_and_long_term_character_even_at_zero_fmv() {
        let death = Date::from_ymd(2026, 3, 1).unwrap();
        let purchased = Date::from_ymd(2026, 2, 28).unwrap();
        for fmv in [0., 1000.] {
            let mut p = PortfolioState::new(fmv, 1.);
            let id = *p.accounts.keys().next().unwrap();
            let account = p.accounts.get_mut(&id).unwrap();
            // A zero-value constructor has no equity lot; borrow a normal
            // one so this case represents held, currently worthless shares.
            account.equity.lots = PortfolioState::new(1000., 1.)
                .accounts
                .values()
                .next()
                .unwrap()
                .equity
                .lots
                .clone();
            let lot = &mut account.equity.lots[0];
            lot.quantity = 10.;
            lot.price_weight = 1.;
            lot.basis.us_per_unit = 50.;
            lot.basis.ca_per_unit = 70.;
            lot.acquired_at = purchased;
            lot.purchased_at = Some(purchased);
            p.step_up_us_basis(&id, 1.0, death);
            let sleeve = &mut p.accounts.get_mut(&id).unwrap().equity;
            assert_eq!(sleeve.lots[0].basis.us_per_unit, fmv / 10.);
            assert_eq!(sleeve.lots[0].basis.ca_per_unit, 70.);
            assert_eq!(sleeve.lots[0].purchased_at, Some(purchased));
            assert!(crate::realization::is_long_term(
                sleeve.lots[0].acquired_at,
                death
            ));
            sleeve.set_value(fmv + 100.);
            let sale =
                crate::realization::realize_taxable_withdrawal(sleeve, sleeve.value(), death);
            assert_eq!(
                sale.sells[0].tax.us_facet,
                cashflow::TaxFacet::RealizedLTCGUS
            );
            assert!((sale.sells[0].tax.us_gain - 100.).abs() < 1e-9);
        }
    }

    #[test]
    fn security_return_is_invariant_to_splitting_an_account() {
        let (mut whole, id) = appreciated_state(AccountType::Taxable);
        whole.accounts.get_mut(&id).unwrap().equity.lots[0].symbol = Symbol::new("A");
        let mut split = whole.clone();
        let half = split.accounts.get_mut(&id).unwrap();
        for sleeve in [&mut half.equity, &mut half.bond] {
            sleeve.set_value(sleeve.value() * 0.5);
            for lot in &mut sleeve.lots {
                lot.quantity *= 0.5;
            }
        }
        let second = half.clone();
        split.accounts.insert(AccountId::new(), second);
        let factors = BTreeMap::from([("A".into(), 1.3)]);
        whole.apply_security_returns(&factors);
        split.apply_security_returns(&factors);
        assert!((whole.total_balance() - split.total_balance()).abs() < 1e-8);
        let basis = |p: &PortfolioState| {
            p.accounts
                .values()
                .flat_map(|a| &a.equity.lots)
                .map(|l| l.quantity * l.basis.us_per_unit)
                .sum::<f64>()
        };
        assert!((basis(&whole) - basis(&split)).abs() < 1e-8);
        let before = whole.clone();
        whole.apply_security_returns(&BTreeMap::from([("A".into(), 1.0)]));
        assert_eq!(whole.total_balance(), before.total_balance());
        assert_eq!(basis(&whole), basis(&before));
    }

    #[test]
    fn new_purchase_uses_same_quote_and_units_as_existing_security() {
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        p.apply_security_returns(&BTreeMap::from([("SYNTH_STOCKS".into(), 2.0)]));
        let a = p.accounts.get_mut(&id).unwrap();
        let before = a.equity.lots[0].clone();
        let price = a.equity.value() / a.equity.pricing_units() * before.price_weight;
        a.equity
            .credit_minting_lot(600., date(), AssetClass::Equity, "SYNTH_STOCKS", 0.8);
        let purchased = a.equity.lots.last().unwrap();
        assert_eq!(purchased.quantity, 600. / price);
        assert_eq!(purchased.price_weight, before.price_weight);
        assert_eq!(purchased.basis.us_per_unit, price);
        assert_eq!(purchased.basis.ca_per_unit, price / 0.8);
        assert_eq!(purchased.purchased_at, Some(date()));
        assert_eq!(a.equity.lots[0], before);
        let common = a.equity.value() / a.equity.pricing_units();
        assert!((common * purchased.price_weight - price).abs() < 1e-10);
    }

    #[test]
    fn compaction_preserves_security_and_separate_gain_and_loss_lots() {
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        let a = p.accounts.get_mut(&id).unwrap();
        let mut gain = a.equity.lots[0].clone();
        gain.symbol = Symbol::new("A");
        gain.quantity = 1000.;
        gain.basis = LotBasis::uniform(0.8);
        gain.acquired_at = Date::from_ymd(2020, 1, 1).unwrap();
        let mut same = gain.clone();
        same.id = LotId::new();
        same.quantity = 500.;
        let mut loss = gain.clone();
        loss.id = LotId::new();
        loss.basis = LotBasis::uniform(1.2);
        let mut other = gain.clone();
        other.id = LotId::new();
        other.symbol = Symbol::new("B");
        a.equity = Sleeve::new(3500., vec![gain, same, loss, other]);
        p.coalesce_long_term_lots(date()); // Applies without a security-risk overlay.
        let s = &p.account(&id).unwrap().equity;
        assert_eq!(s.lots.len(), 3);
        assert_eq!(s.value(), 3500.);
        let same = s
            .lots
            .iter()
            .find(|l| l.symbol.as_str() == "A" && l.basis.us_per_unit < 1.)
            .unwrap();
        assert_eq!(same.quantity, 1500.);
        let loss = s.lots.iter().find(|l| l.basis.us_per_unit > 1.).unwrap();
        assert_eq!(loss.quantity, 1000.);
        assert_eq!(loss.symbol.as_str(), "A");
        assert!((loss.quantity * (1. - loss.basis.us_per_unit) + 200.).abs() < 1e-9);
        assert_eq!(
            s.lots.iter().filter(|l| l.symbol.as_str() == "B").count(),
            1
        );
    }

    #[test]
    fn compaction_preserves_distinct_actual_purchase_dates() {
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        let sleeve = &mut p.accounts.get_mut(&id).unwrap().equity;
        let mut earlier = sleeve.lots[0].clone();
        earlier.acquired_at = Date::from_ymd(2020, 1, 1).unwrap();
        earlier.purchased_at = Some(Date::from_ymd(2026, 1, 1).unwrap());
        let mut later = earlier.clone();
        later.id = LotId::new();
        later.purchased_at = Some(Date::from_ymd(2026, 1, 15).unwrap());
        let mut unknown = earlier.clone();
        unknown.id = LotId::new();
        unknown.purchased_at = None;
        sleeve.lots = vec![earlier.clone(), later.clone(), unknown.clone()];
        p.coalesce_long_term_lots(Date::from_ymd(2026, 2, 1).unwrap());
        let after = &p.account(&id).unwrap().equity.lots;
        assert_eq!(after.len(), 3);
        for before in [earlier, later, unknown] {
            assert!(after.contains(&before));
        }
    }

    #[test]
    fn equivalent_lot_compaction_preserves_exact_unit_basis_and_quote() {
        for weight in [0.5, 0.7] {
            let (mut p, id) = appreciated_state(AccountType::Taxable);
            let sleeve = &mut p.accounts.get_mut(&id).unwrap().equity;
            let mut source = sleeve.lots[0].clone();
            source.acquired_at = Date::from_ymd(2020, 1, 1).unwrap();
            source.purchased_at = Some(source.acquired_at);
            source.basis = LotBasis {
                us_per_unit: 0.1,
                ca_per_unit: 0.3,
            };
            source.price_weight = weight;
            sleeve.lots = [1., 2., 3.]
                .into_iter()
                .map(|quantity| {
                    let mut lot = source.clone();
                    lot.id = LotId::new();
                    lot.quantity = quantity;
                    lot
                })
                .collect();
            let (value, units, quote) = (
                sleeve.value(),
                sleeve.pricing_units(),
                sleeve.common_quote(),
            );
            p.coalesce_long_term_lots(date());
            let sleeve = &p.accounts[&id].equity;
            assert_eq!(sleeve.value(), value);
            assert_eq!(sleeve.pricing_units(), units);
            assert_eq!(sleeve.common_quote(), quote);
            // At weight .7, regrouping these products changes the compensated
            // pricing sum. Identical per-unit fields alone are not sufficient.
            assert_eq!(sleeve.lots.len(), if weight == 0.5 { 1 } else { 3 });
            assert_eq!(sleeve.lots.iter().map(|l| l.quantity).sum::<f64>(), 6.);
            for lot in &sleeve.lots {
                assert_eq!(lot.basis, source.basis);
                assert_eq!(lot.price_weight, source.price_weight);
            }
        }
    }

    #[test]
    fn opening_quotes_and_quantities_survive_mixed_security_projection() {
        use cashflow::TaxFacet;
        let make = |symbol: &str, q, quote, us, ca, acquired| Lot {
            id: LotId::new(),
            symbol: Symbol::new(symbol),
            quantity: Quantity::new(Decimal::from(q)),
            market_unit_price: Currency::new(Decimal::from(quote)),
            us_basis: Currency::new(Decimal::from(us) * Decimal::from(q)),
            ca_cost: Currency::new(Decimal::from(ca) * Decimal::from(q)),
            acquired_at: acquired,
            purchased_at: None,
        };
        let h = AccountHoldings {
            cash: Currency::zero(),
            lots: vec![
                make(
                    "A",
                    100_i32,
                    100_i32,
                    120_i32,
                    130_i32,
                    Date::from_ymd(2020, 1, 1).unwrap(),
                ),
                make("B", 1_i32, 1000_i32, 500_i32, 600_i32, date()),
            ],
        };
        let a = RuntimeAccount::from_holdings(&h, AccountType::Taxable, CurrencyFacet::Usd);
        let sale = crate::realization::realize_taxable_withdrawal_at_fx(
            &a.equity,
            1100.,
            Date::from_ymd(2026, 6, 1).unwrap(),
            1.,
        );
        for (actual, expected) in [
            (sale.sells[0].quantity, 10.),
            (sale.sells[0].unit_proceeds, 100.),
            (sale.sells[1].quantity, 0.1),
            (sale.sells[1].unit_proceeds, 1000.),
        ] {
            assert!((actual - expected).abs() < 1e-9);
        }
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
    fn default_is_empty_portfolio() {
        let p = PortfolioState::default();
        assert_eq!(p.balance, 0.0);
        assert_eq!(p.stock_fraction, 0.0);
        assert_eq!(p.total_balance(), 0.0);
        assert_eq!(p.aggregate_stock_fraction(), 0.0);
        assert!(p.account_ids().next().is_none());
    }

    // ---- Housing net-worth position (ADR 0074 Decision 3, inc3 Step B) -------

    #[test]
    fn no_housing_means_net_worth_equals_investable_balance() {
        // The byte-identity anchor: with no home, net worth IS the investable
        // balance — so every terminal-wealth / bequest / snapshot read rewired
        // to net_worth_f64 is unchanged on a pre-housing path.
        let p = PortfolioState::new(1_000_000.0, 0.6);
        assert!(p.housing().is_none());
        assert_eq!(p.net_worth_f64(), p.total_balance());
        assert_eq!(p.net_worth_f64(), 1_000_000.0);
    }

    #[test]
    fn positive_home_equity_adds_to_net_worth_but_not_investable_balance() {
        // A $1M investable portfolio + a $2M home with a $1.2M mortgage = $0.8M
        // equity. Net worth rises to $1.8M; the SPENDABLE balance TPAW plans
        // against stays $1M (you cannot withdraw from the house).
        let mut p = PortfolioState::new(1_000_000.0, 0.6);
        p.set_housing_position(HousingPosition {
            home_value_cad: 2_000_000.0,
            mortgage_balance_cad: 1_200_000.0,
        });
        assert_eq!(
            p.total_balance(),
            1_000_000.0,
            "investable balance unchanged"
        );
        assert_eq!(p.net_worth_f64(), 1_800_000.0, "net worth includes equity");
    }

    #[test]
    fn underwater_home_makes_a_negative_signed_contribution_to_net_worth() {
        // The signed-position case the audit exists for: a $900k home under a
        // $1.1M mortgage is −$200k equity, which REDUCES net worth below the
        // investable balance.
        let mut p = PortfolioState::new(1_000_000.0, 0.6);
        p.set_housing_position(HousingPosition {
            home_value_cad: 900_000.0,
            mortgage_balance_cad: 1_100_000.0,
        });
        assert_eq!(p.housing().unwrap().equity_cad(), -200_000.0);
        assert_eq!(p.net_worth_f64(), 800_000.0);
    }

    #[test]
    fn home_equity_is_converted_at_the_realized_cad_usd_rate() {
        // CAD equity enters net worth in the USD numéraire, exactly like a Cad
        // account's balance. At 0.80 CAD→USD, $1M CAD equity = $800k USD.
        let mut p = PortfolioState::new(500_000.0, 0.5);
        p.set_cad_to_usd(Some(cad_usd_080()));
        p.set_housing_position(HousingPosition {
            home_value_cad: 1_500_000.0,
            mortgage_balance_cad: 500_000.0, // 1.0M CAD equity
        });
        // 500k USD investable + 1.0M CAD × 0.80 = 500k + 800k = 1.3M USD.
        assert!((p.net_worth_f64() - 1_300_000.0).abs() < 1e-6);
        // The investable balance is the USD portfolio only — untouched by FX.
        assert_eq!(p.total_balance(), 500_000.0);
    }

    #[test]
    fn clone_without_lots_preserves_the_housing_position() {
        let mut p = PortfolioState::new(1_000_000.0, 0.6);
        p.set_housing_position(HousingPosition {
            home_value_cad: 2_000_000.0,
            mortgage_balance_cad: 1_200_000.0,
        });
        let cloned = p.clone_without_lots();
        assert_eq!(cloned.housing(), p.housing());
        assert_eq!(cloned.net_worth_f64(), 1_800_000.0);
    }

    #[test]
    fn new_creates_single_account_with_cached_fields() {
        let p = PortfolioState::new(100_000.0, 0.6);
        // Cache fields mirror the scalar args.
        assert_eq!(p.balance, 100_000.0);
        assert!((p.stock_fraction - 0.6).abs() < 1e-6);
        // Exactly one account, balance + stock_fraction mirror the scalars.
        let entries: Vec<_> = p.accounts().collect();
        assert_eq!(entries.len(), 1);
        let (_id, acct) = entries[0];
        assert_eq!(acct.balance(), 100_000.0);
        assert!((acct.stock_fraction() - 0.6).abs() < 1e-6);
        // Sleeves seeded from the scalars: equity = bal·sf, bond = remainder.
        assert!((acct.equity.value() - 60_000.0).abs() < 60_000.0 * 1e-6);
        assert!((acct.bond.value() - 40_000.0).abs() < 40_000.0 * 1e-6);
    }

    #[test]
    fn tax_fx_pin_does_not_pin_valuation_fx() {
        let mut p = PortfolioState::new(1000.0, 0.9);
        p.set_cad_to_usd(Some(cad_usd_080()));
        assert_eq!(p.tax_cad_to_usd(), 0.8);
        p.set_tax_fx_pinned(true);
        assert_eq!(p.tax_cad_to_usd(), 0.73);
        assert_eq!(p.cad_to_usd().unwrap().rate(), Decimal::new(8, 1));
        assert_eq!(p.clone_without_lots().tax_cad_to_usd(), 0.73);
        p.set_tax_fx_pinned(false);
        assert_eq!(p.tax_cad_to_usd(), 0.8);
    }

    #[test]
    fn from_holdings_round_trips_per_account() {
        let acct_a = AccountId::new();
        let acct_b = AccountId::new();
        let lot_id = LotId::new();
        let lot = Lot {
            id: lot_id,
            symbol: Symbol::new("VTI"),
            quantity: Quantity::new(Decimal::new(100, 0)),
            us_basis: Currency::new(Decimal::new(20_000, 0)),
            ca_cost: Currency::new(Decimal::new(20_000, 0) / domain::currency::REFERENCE_CAD_USD),
            market_unit_price: Currency::new(Decimal::new(200, 0)),
            acquired_at: date(),
            purchased_at: None,
        };
        let mut per_account = BTreeMap::new();
        per_account.insert(
            acct_a,
            // $40,000 of cash beside a $20,000 lot: the account is worth $60,000.
            AccountHoldings {
                cash: Currency::new(Decimal::new(40_000, 0)),
                lots: vec![lot.clone()],
            },
        );
        per_account.insert(
            acct_b,
            AccountHoldings {
                cash: Currency::new(Decimal::new(40_000, 0)),
                lots: vec![],
            },
        );
        let holdings = Holdings { per_account };
        let p = PortfolioState::from_holdings(&holdings);

        // Aggregate cache equals the sum of per-account balances.
        assert_eq!(p.total_balance(), 100_000.0);
        // No per-account stock_fraction has been set yet, so the weighted
        // aggregate is 0.
        assert_eq!(p.aggregate_stock_fraction(), 0.0);

        // Per-account round-trip — balances + lot fields preserved.
        let a = p.account(&acct_a).expect("account a present");
        assert_eq!(a.balance(), 60_000.0);
        let a_lots: Vec<_> = a.lots_iter().collect();
        assert_eq!(a_lots.len(), 2);
        assert_eq!(a_lots[0].id, lot_id);
        assert_eq!(a_lots[0].symbol, Symbol::new("VTI"));
        assert_eq!(a_lots[0].quantity, 100.0);
        assert_eq!(a_lots[0].basis.us_per_unit, 200.0);
        // The lot's total over its shares, in f64.
        assert!((a_lots[0].basis.ca_per_unit - 200.0 / 0.73).abs() < 1e-12);
        assert_eq!(a_lots[0].acquired_at, date());
        assert_eq!(a.equity.value(), 20_000.0, "the lot keeps its quote");
        // The cash stays cash: $40,000 in the safe sleeve, based at its amount.
        assert_eq!(a_lots[1].symbol, Symbol::new("SYNTH_BONDS"));
        assert_eq!(a_lots[1].quantity, 400.0);
        assert_eq!(a_lots[1].basis.us_per_unit, 100.0);
        assert_eq!(a_lots[1].quantity * a_lots[1].basis.us_per_unit, 40_000.);
        assert_eq!(a_lots[1].purchased_at, None);
        assert_eq!(a.bond.value(), 40_000.0);

        let b = p.account(&acct_b).expect("account b present");
        assert_eq!(b.balance(), 40_000.0);
        assert!(b.lots_iter().next().is_none());
    }

    #[test]
    fn from_holdings_routes_lots_to_sleeves_by_symbol() {
        // One equity lot (real ticker) + one SYNTH_BONDS lot. Synthetic
        // price-at-seed: market value = quantity · basis_per_unit, so
        // AAPL 600@1.0 → $600 equity, SYNTH_BONDS 400@1.0 → $400 bond.
        let h = AccountHoldings {
            cash: Currency::zero(),
            lots: vec![
                Lot {
                    id: LotId::new(),
                    symbol: Symbol::new("AAPL"),
                    quantity: Quantity::new(Decimal::new(600, 0)),
                    us_basis: Currency::new(Decimal::new(600, 0)),
                    ca_cost: Currency::new(
                        Decimal::new(600, 0) / domain::currency::REFERENCE_CAD_USD,
                    ),
                    market_unit_price: Currency::new(Decimal::new(1, 0)),
                    acquired_at: date(),
                    purchased_at: None,
                },
                Lot {
                    id: LotId::new(),
                    symbol: Symbol::new("SYNTH_BONDS"),
                    quantity: Quantity::new(Decimal::new(400, 0)),
                    us_basis: Currency::new(Decimal::new(400, 0)),
                    ca_cost: Currency::new(
                        Decimal::new(400, 0) / domain::currency::REFERENCE_CAD_USD,
                    ),
                    market_unit_price: Currency::new(Decimal::new(1, 0)),
                    acquired_at: date(),
                    purchased_at: None,
                },
            ],
        };
        let acct = RuntimeAccount::from_holdings(&h, AccountType::Taxable, CurrencyFacet::Usd);
        assert!((acct.equity.value() - 600.0).abs() < 1e-6);
        assert!((acct.bond.value() - 400.0).abs() < 1e-6);
        assert_eq!(acct.equity.lots.len(), 1);
        assert_eq!(acct.equity.lots[0].asset_class, AssetClass::Equity);
        assert_eq!(acct.bond.lots.len(), 1);
        assert_eq!(acct.bond.lots[0].asset_class, AssetClass::Bond);
        // The account is worth its lots at their quotes.
        assert!((acct.equity.value() + acct.bond.value() - 1000.0).abs() < 1e-6);
    }

    #[test]
    fn from_holdings_defaults_account_type_to_taxable() {
        // The bare `from_holdings` path (no AccountProjection) defaults
        // every RuntimeAccount to Taxable.
        let id = AccountId::new();
        let mut per_account = BTreeMap::new();
        per_account.insert(
            id,
            AccountHoldings {
                cash: Currency::new(Decimal::from(10_000)),
                lots: vec![],
            },
        );
        let p = PortfolioState::from_holdings(&Holdings { per_account });
        assert_eq!(p.account(&id).unwrap().account_type, AccountType::Taxable);
    }

    #[test]
    fn from_holdings_with_accounts_threads_account_type() {
        use domain::id::MemberId;
        use domain::tax_attribution::TaxAttribution;
        use portfolio::Account;
        use std::collections::BTreeSet;

        let id = AccountId::new();
        let mut per_account = BTreeMap::new();
        per_account.insert(
            id,
            AccountHoldings {
                cash: Currency::new(Decimal::from(10_000)),
                lots: vec![],
            },
        );
        let holdings = Holdings { per_account };

        let member = MemberId::new();
        let mut accounts_map = BTreeMap::new();
        accounts_map.insert(
            id,
            Account {
                id,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: AccountType::Rrsp,
                brokerage: None,
                opened_at: date(),
                closed_at: None,
                currency: CurrencyFacet::Usd,
            },
        );
        let p = PortfolioState::from_holdings_with_accounts(&holdings, &accounts_map);
        assert_eq!(p.account(&id).unwrap().account_type, AccountType::Rrsp);
    }

    #[test]
    fn usd_portfolio_is_byte_identical_under_any_fx_rate() {
        // ADR 0068 §2 byte-identity: an all-USD portfolio (every golden) values
        // the same in the USD numéraire regardless of the CAD→USD rate — the
        // conversion only touches CAD accounts. Setting a non-parity rate must
        // not move total_balance().
        let mut p = PortfolioState::new(100_000.0, 0.6);
        let before = p.total_balance();
        assert_eq!(before, 100_000.0);
        p.set_cad_to_usd(Some(cad_usd_080()));
        assert_eq!(
            p.total_balance(),
            before,
            "a USD account must be invariant to the FX rate"
        );
        // The per-account accessor agrees: a USD balance is identity at any rate.
        let (_id, acct) = p.accounts().next().unwrap();
        assert_eq!(
            acct.balance_in_numeraire(Some(cad_usd_080())),
            acct.balance()
        );
        assert_eq!(acct.balance_in_numeraire(None), acct.balance());
    }

    #[test]
    fn cad_account_converts_to_usd_numeraire_at_realized_rate() {
        // ADR 0068 §1/§2: a CAD-tagged account is valued in the USD numéraire at
        // the realized CAD→USD rate; with no rate (parity) it passes at face
        // value. Built through the public projection path
        // (from_holdings_with_accounts threads Account.currency → RuntimeAccount).
        use domain::id::MemberId;
        use domain::tax_attribution::TaxAttribution;
        use portfolio::Account;
        use std::collections::BTreeSet;

        let id = AccountId::new();
        let mut per_account = BTreeMap::new();
        per_account.insert(
            id,
            AccountHoldings {
                // 100k in the account's OWN currency (CAD); the US lot basis
                // type stays Currency<USD>, but the magnitude is CAD here.
                cash: Currency::new(Decimal::from(100_000)),
                lots: vec![],
            },
        );
        let member = MemberId::new();
        let mut accounts_map = BTreeMap::new();
        accounts_map.insert(
            id,
            Account {
                id,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: TaxAttribution::SoleOwner(member),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: date(),
                closed_at: None,
                currency: CurrencyFacet::Cad,
            },
        );
        let mut p =
            PortfolioState::from_holdings_with_accounts(&Holdings { per_account }, &accounts_map);
        // The currency tag is threaded onto the runtime account.
        assert_eq!(p.account(&id).unwrap().currency, CurrencyFacet::Cad);
        // At construction no path rate is known → parity (face value).
        assert_eq!(p.total_balance(), 100_000.0);
        // Once the runner supplies the realized rate, net worth is in USD.
        p.set_cad_to_usd(Some(cad_usd_080()));
        assert!(
            (p.total_balance() - 80_000.0).abs() < 1e-6,
            "100k CAD × 0.80 = 80k USD, got {}",
            p.total_balance()
        );
        // The per-account numéraire accessor matches; None is parity.
        let acct = p.account(&id).unwrap();
        assert!((acct.balance_in_numeraire(Some(cad_usd_080())) - 80_000.0).abs() < 1e-6);
        assert_eq!(acct.balance_in_numeraire(None), 100_000.0);
    }

    #[test]
    fn aggregate_stock_fraction_wealth_weights() {
        // Build a two-account state via the test helper, then assert the
        // wealth-weighted aggregate matches the manually-computed value.
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id_a,
            RuntimeAccount::from_scalar(100_000.0, 0.8, AccountType::Taxable),
        );
        accounts.insert(
            id_b,
            RuntimeAccount::from_scalar(100_000.0, 0.2, AccountType::Taxable),
        );
        // Compute the invariants manually and stash them in the cache —
        // this mirrors what `fold_portfolio` will do once strategies own
        // per-account writes.
        let balance: f64 = accounts.values().map(|a| a.balance()).sum();
        let stock_total: f64 = accounts
            .values()
            .map(|a| a.balance() * a.stock_fraction() as f64)
            .sum();
        let stock_fraction = if balance > 0.0 {
            (stock_total / balance) as f32
        } else {
            0.0
        };
        let p = PortfolioState {
            balance,
            stock_fraction,
            accounts,
            cad_to_usd: None,
            tax_fx_pinned: false,
            investment_income: Vec::new(),
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            sleeve_priority: SleevePriority::ProRata,
            unapplied_attribution: 0.0,
            consumption_withdrawals: None,
            charitable_inkind_remaining: 0.0,
            consumption_refund: None,
            cash_buffer: None,
            replacement_journal: ReplacementJournal::default(),
            usd_cash_book: None,
            cad_cash_book: None,
            housing: None,
            housing_receipt: None,
            housing_book: None,
            funding_policy: Default::default(),
            tax_arrears: Vec::new(),
            unpaid_premiums: 0.0,
            unpaid_spending: 0.0,
            proved: Default::default(),
        };
        assert_eq!(p.total_balance(), 200_000.0);
        assert!((p.aggregate_stock_fraction() - 0.5).abs() < 1e-6);
    }

    #[test]
    fn aggregate_stock_fraction_zero_balance_is_zero_not_nan() {
        let p = PortfolioState::default();
        assert_eq!(p.aggregate_stock_fraction(), 0.0);
        assert!(!p.aggregate_stock_fraction().is_nan());
    }

    #[test]
    fn account_accessor_returns_runtime_account() {
        let id = AccountId::new();
        let p = single_account_state_with_id(id, 50_000.0, 0.4);
        let acct = p.account(&id).expect("account present");
        assert_eq!(acct.balance(), 50_000.0);
        assert!((acct.stock_fraction() - 0.4).abs() < 1e-6);
        // Unknown id returns None.
        assert!(p.account(&AccountId::new()).is_none());
    }

    #[test]
    fn single_account_helper_round_trips_total_and_fraction() {
        let p = single_account_state(100_000.0, 0.6);
        assert_eq!(p.total_balance(), 100_000.0);
        assert!((p.aggregate_stock_fraction() - 0.6).abs() < 1e-6);
    }

    fn two_account(id_a: AccountId, bal_a: i64, id_b: AccountId, bal_b: i64) -> PortfolioState {
        let mut per_account = BTreeMap::new();
        per_account.insert(
            id_a,
            AccountHoldings {
                cash: Currency::new(Decimal::from(bal_a)),
                lots: Vec::new(),
            },
        );
        per_account.insert(
            id_b,
            AccountHoldings {
                cash: Currency::new(Decimal::from(bal_b)),
                lots: Vec::new(),
            },
        );
        PortfolioState::from_holdings(&Holdings { per_account })
    }

    /// Fold a pure net DRAW (no growth, no income) under `priority` and return
    /// the resulting `(equity, bond)` sleeve values. 100k at 90/10 is the house
    /// allocation, so these read directly as the Estrada arm's behavior.
    /// Returns `(equity_before, bond_before, equity_after, bond_after)`. The
    /// "before" pair is read from the constructed state rather than assumed:
    /// `from_holdings` round-trips through `Decimal`, so the 90/10 split lands
    /// a few milli-dollars off exact and every assertion below is stated
    /// RELATIVE to what the account actually held.
    fn draw_under(priority: SleevePriority, draw: f64) -> (f64, f64, f64, f64) {
        let mut p = single_account_state(100_000.0, 0.9);
        let (eq0, bd0) = {
            let a = p.accounts.values().next().expect("single account");
            (a.equity.value(), a.bond.value())
        };
        p.set_sleeve_priority(priority);
        let empty: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: (eq0 + bd0) - draw,
            stock_fraction: 0.9,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: draw,
            attribution: &empty,
            income: 0.0,
        });
        let a = p.accounts.values().next().expect("single account");
        (eq0, bd0, a.equity.value(), a.bond.value())
    }

    /// Tolerance for sleeve assertions: well under a cent, far above the
    /// `Decimal`→f64 construction noise.
    const SLEEVE_EPS: f64 = 1e-6;

    /// tk mj9r9k: Estrada's down-year leg must leave the equity sleeve ALONE
    /// and take the whole draw out of bonds. 90/10 of 100k = 10k of bonds, so a
    /// 4k draw fits inside the safe sleeve entirely.
    #[test]
    fn bond_first_sourcing_spares_the_equity_sleeve() {
        let draw = 4_000.0;
        let (eq0, bd0, eq, bd) = draw_under(SleevePriority::BondFirst, draw);
        assert!(
            (eq - eq0).abs() < SLEEVE_EPS,
            "equity must be untouched by a bond-funded draw: {eq0} -> {eq}"
        );
        assert!(
            (bd - (bd0 - draw)).abs() < SLEEVE_EPS,
            "bonds fund the whole draw: {bd0} -> {bd}"
        );
        assert!(
            (eq + bd - (eq0 + bd0 - draw)).abs() < SLEEVE_EPS,
            "total must conserve"
        );
    }

    /// The up-year leg is the mirror: equity funds it, bonds untouched.
    #[test]
    fn equity_first_sourcing_spares_the_bond_sleeve() {
        let draw = 4_000.0;
        let (eq0, bd0, eq, bd) = draw_under(SleevePriority::EquityFirst, draw);
        assert!(
            (eq - (eq0 - draw)).abs() < SLEEVE_EPS,
            "equity funds the whole draw: {eq0} -> {eq}"
        );
        assert!(
            (bd - bd0).abs() < SLEEVE_EPS,
            "bonds must be untouched: {bd0} -> {bd}"
        );
    }

    /// A draw larger than the safe sleeve spills to equity — and must never
    /// drive a sleeve negative (the floor in `reconcile_to_sourced`).
    #[test]
    fn bond_first_spills_to_equity_once_bonds_are_exhausted() {
        let draw = 25_000.0;
        let (eq0, bd0, eq, bd) = draw_under(SleevePriority::BondFirst, draw);
        assert!(
            bd.abs() < SLEEVE_EPS,
            "bonds must be fully drained, got {bd}"
        );
        let spill = draw - bd0;
        assert!(
            (eq - (eq0 - spill)).abs() < SLEEVE_EPS,
            "only the {spill} past the bond sleeve comes from equity: {eq0} -> {eq}"
        );
        assert!(eq >= 0.0 && bd >= 0.0, "no sleeve may go negative");
    }

    /// The default arm must keep the proportional split — the guard that the
    /// new seam did not perturb any golden.
    #[test]
    fn pro_rata_sourcing_scales_both_sleeves_equally() {
        let (eq0, bd0, eq, bd) = draw_under(SleevePriority::ProRata, 10_000.0);
        let scale = (eq0 + bd0 - 10_000.0) / (eq0 + bd0);
        assert!(
            (eq - eq0 * scale).abs() < SLEEVE_EPS,
            "equity must scale by {scale}: {eq0} -> {eq}"
        );
        assert!(
            (bd - bd0 * scale).abs() < SLEEVE_EPS,
            "bond must scale by the SAME factor: {bd0} -> {bd}"
        );
    }

    /// A net CREDIT has no "which sleeve funds it" question, so every arm must
    /// agree with pro-rata on inflows (see `reconcile_to_sourced`'s doc).
    #[test]
    fn inflows_are_pro_rata_under_every_priority() {
        let base = draw_under(SleevePriority::ProRata, -5_000.0);
        for p in [SleevePriority::BondFirst, SleevePriority::EquityFirst] {
            let got = draw_under(p, -5_000.0);
            assert!(
                (got.2 - base.2).abs() < SLEEVE_EPS && (got.3 - base.3).abs() < SLEEVE_EPS,
                "{p:?} must match pro-rata on a credit: {got:?} vs {base:?}"
            );
        }
    }

    #[test]
    fn fold_accounts_single_account_absorbs_aggregate_byte_identical() {
        let mut p = single_account_state(100_000.0, 0.3);
        let empty: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        let agg = 123_456.789_f64;
        let sf = 0.575_f32;
        p.fold_accounts(AccountFold {
            at: date(),
            // The strategy's monolithic math already bakes the withdrawal /
            // income into `agg`; the single-account path reconciles the grown
            // sleeves to it.
            aggregate_ending_balance: agg,
            stock_fraction: sf,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.01,
            returns_b: 0.002,
            withdrawal_total: 5_000.0,
            attribution: &empty,
            income: 1_000.0,
        });
        // ADR 0043 §5: the aggregate CACHE carries the strategy scalar +
        // target sf VERBATIM — this is what keeps the goldens byte-identical.
        assert_eq!(p.total_balance().to_bits(), agg.to_bits());
        assert_eq!(p.aggregate_stock_fraction().to_bits(), sf.to_bits());
        // The sleeve SUM reconciles to `agg` within f64 rounding (the bond
        // sleeve is anchored as `agg − equity`, so the residual is at most a
        // couple of ULP from the re-addition). Byte-identity is carried by the
        // CACHE (asserted above), NOT by an f64 sleeve-sum identity — exactly
        // the distinction ADR 0043 §5 draws.
        let (_, acct) = p.accounts().next().unwrap();
        assert!((acct.balance() - agg).abs() < 1e-6, "{}", acct.balance());
        // The EMERGENT sleeve fraction is the *drifted* value after per-sleeve
        // growth, NOT the target `sf`: fold does NOT rebalance (the post-fold
        // net-flow step in the runner does). Equity (0.3 initial) grew at 1%
        // vs bond at 0.2%, so the equity share drifts *up* from its 0.3
        // starting point. The cache sf (target 0.575) and the emergent sleeve
        // fraction differ here by design.
        let emergent = acct.equity.value() / acct.balance();
        assert!(
            emergent > 0.3,
            "equity sleeve should have drifted up from 0.3; got {emergent}"
        );
    }

    /// On several accounts, as on one, the month's spending is drawn at its
    /// opening, from the opening balances, and its returns follow: $10,000
    /// drawn from $60,000 and $40,000 in proportion, then 10%, leaves
    /// $59,400 and $39,600. (Grown first, the draw came from $66,000 and
    /// $44,000 and left $60,000 and $40,000.)
    #[test]
    fn fold_accounts_draws_before_the_months_returns() {
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let mut p = two_account(id_a, 60_000, id_b, 40_000);
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0, // ignored on the multi-account path
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.1,
            returns_b: 0.1,
            withdrawal_total: 10_000.0,
            attribution: &BTreeMap::new(),
            income: 0.0,
        });
        assert!((p.account(&id_a).unwrap().balance() - 59_400.0).abs() < 1e-6);
        assert!((p.account(&id_b).unwrap().balance() - 39_600.0).abs() < 1e-6);
        assert!((p.total_balance() - 99_000.0).abs() < 1e-6);
    }

    #[test]
    fn fold_accounts_attributed_unknown_id_reports_typed_receipt() {
        // t1zb: an attribution entry whose id is unknown to this state (the
        // hedge overlay's DETACHED bucket) lands on no account — it must be
        // reported in the typed receipt, not skipped silently.
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let ghost = AccountId::new(); // the detached hedge bucket
        let mut p = two_account(id_a, 60_000, id_b, 40_000);
        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        attribution.insert(id_a, Currency::new(Decimal::from(1_000)));
        attribution.insert(id_b, Currency::new(Decimal::from(2_000)));
        attribution.insert(ghost, Currency::new(Decimal::from(500)));
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0, // ignored on the multi-account path
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 3_500.0,
            attribution: &attribution,
            income: 0.0,
        });
        // Known ids debited per their slices…
        assert!((p.account(&id_a).unwrap().balance() - 59_000.0).abs() < 1e-6);
        assert!((p.account(&id_b).unwrap().balance() - 38_000.0).abs() < 1e-6);
        // …and the unknown slice is the receipt.
        assert!(
            (p.unapplied_attribution() - 500.0).abs() < 1e-9,
            "unknown-id slice must be reported: got {}",
            p.unapplied_attribution()
        );
        // An overlay's slice is not the household's unpaid spending.
        assert_eq!(p.unpaid_spending_usd(), 0.0);
    }

    /// The per-account fold TPAW, SPAW, Kaplan and DasDP call directly. An
    /// account asked for more than it holds gives all it holds, and the rest
    /// is reported unpaid, not dropped. Asked within what it holds, nothing is.
    #[test]
    fn fold_accounts_reports_what_an_account_cannot_give() {
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let mut p = two_account(id_a, 1_000, id_b, 1_000);
        let attribution = BTreeMap::from([
            (id_a, Currency::new(Decimal::from(1_500))),
            (id_b, Currency::new(Decimal::from(500))),
        ]);
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.begin_consumption_fold(&[]);
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 2_000.0,
            attribution: &attribution,
            income: 0.0,
        });
        assert_eq!(p.account(&id_a).unwrap().balance(), 0.0);
        assert!((p.account(&id_b).unwrap().balance() - 500.0).abs() < 1e-9);
        assert!((p.unpaid_spending_usd() - 500.0).abs() < 1e-9);
        assert_eq!(p.unapplied_attribution(), 0.0);
    }

    /// What an attribution names no account for is unpaid. Here $2,000 is
    /// due, and the attribution asks one account for nothing and the other
    /// for $500: the first keeps its $1,000, the second gives $500, and
    /// $1,500 is reported unpaid. A sequencer that ranks none of the accounts
    /// it is offered asks each for nothing.
    #[test]
    fn fold_accounts_reports_what_the_attribution_names_no_account_for() {
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let mut p = two_account(id_a, 1_000, id_b, 1_000);
        let attribution = BTreeMap::from([
            (id_a, Currency::zero()),
            (id_b, Currency::new(Decimal::from(500))),
        ]);
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.begin_consumption_fold(&[]);
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 2_000.0,
            attribution: &attribution,
            income: 0.0,
        });
        assert!((p.account(&id_a).unwrap().balance() - 1_000.0).abs() < 1e-9);
        assert!((p.account(&id_b).unwrap().balance() - 500.0).abs() < 1e-9);
        assert_eq!(p.unpaid_spending_usd(), 1_500.0);
        assert_eq!(p.unapplied_attribution(), 0.0);
    }

    #[test]
    fn fold_accounts_receipt_is_per_turn_scratch_not_accumulated() {
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let ghost = AccountId::new();
        let mut p = two_account(id_a, 60_000, id_b, 40_000);
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        let mut with_ghost: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        with_ghost.insert(ghost, Currency::new(Decimal::from(500)));
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 500.0,
            attribution: &with_ghost,
            income: 0.0,
        });
        assert!((p.unapplied_attribution() - 500.0).abs() < 1e-9);
        // A subsequent all-known fold RESETS the receipt.
        let mut known: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        known.insert(id_a, Currency::new(Decimal::from(100)));
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 100.0,
            attribution: &known,
            income: 0.0,
        });
        assert_eq!(p.unapplied_attribution(), 0.0);
    }

    #[test]
    fn fold_accounts_proportional_branch_reports_skipped_and_floored_residue() {
        // Review of d8f6b679, finding 2: the empty-attribution proportional
        // branch cannot debit empty accounts. Income pays consumption first;
        // income-covered consumption is funded and remains refundable if an
        // overlay also pays it, even on a depleted-but-earning path.
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let mut p = two_account(id_a, 0, id_b, 0);
        let empty: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 1_600.0,
            attribution: &empty,
            income: 10_000.0,
        });
        assert!(
            p.unapplied_attribution().abs() < 1e-9,
            "income-funded consumption must remain refundable: got {}",
            p.unapplied_attribution()
        );
        // Only unspent income remains.
        assert!((p.total_balance() - 8_400.0).abs() < 1e-6);

        // Partial depletion: the uniform proportional floor applies exactly
        // min(W, total_bal); the residue is the receipt.
        let mut p = two_account(id_a, 600, id_b, 400);
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 1_600.0,
            attribution: &empty,
            income: 0.0,
        });
        assert!(
            (p.unapplied_attribution() - 600.0).abs() < 1e-9,
            "floored residue (1,600 − 1,000) must be reported: got {}",
            p.unapplied_attribution()
        );
        assert!(p.total_balance().abs() < 1e-6, "accounts drained to zero");

        // Ample balance: fully applied, receipt zero.
        let mut p = two_account(id_a, 6_000, id_b, 4_000);
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 1_600.0,
            attribution: &empty,
            income: 0.0,
        });
        assert_eq!(p.unapplied_attribution(), 0.0);
    }

    #[test]
    fn fold_accounts_scalar_path_reports_zero_unapplied() {
        // Single-account scalar-absorb: the strategy's aggregate already bakes
        // the FULL withdrawal (covered slice included), so nothing is
        // "unapplied" even when the attribution carries an unknown id. The
        // attribution names the whole withdrawal, as an overlay's does: what
        // it named no account for would be unpaid.
        let id = AccountId::new();
        let mut p = single_account_state_with_id(id, 100_000.0, 0.3);
        let ghost = AccountId::new();
        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        attribution.insert(id, Currency::new(Decimal::from(3_400)));
        attribution.insert(ghost, Currency::new(Decimal::from(1_600)));
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 95_000.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 5_000.0,
            attribution: &attribution,
            income: 0.0,
        });
        assert_eq!(p.unapplied_attribution(), 0.0);
        assert_eq!(p.total_balance(), 95_000.0);
    }

    #[test]
    fn fold_accounts_multi_account_evolves_each_and_holds_invariant() {
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        // `two_account` seeds via `from_holdings` with no lots, so each
        // account starts 100% equity (lot-free balance routes to the equity
        // sleeve). ADR 0043 §5: growth is now genuinely PER-SLEEVE, so the
        // equity-only accounts grow at the full equity leg return.
        let mut p = two_account(id_a, 60_000, id_b, 40_000);
        let empty: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        let sf = 0.5_f32;
        p.fold_accounts(AccountFold {
            at: date(),
            // Ignored in the multi-account path — aggregate is the sum of
            // independently-evolved per-account balances.
            aggregate_ending_balance: 999_999.0,
            // `sf` is now a rebalance TARGET consumed post-fold by the runner,
            // not a reseed fraction; fold no longer rebalances here, so the
            // emergent sleeve fractions stay at their (100% equity) starting
            // point.
            stock_fraction: sf,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.10,
            returns_b: 0.00,
            withdrawal_total: 0.0,
            attribution: &empty,
            income: 0.0,
        });
        // Each (100%-equity) account grew at the full equity leg = 10%.
        let a = p.account(&id_a).unwrap();
        let b = p.account(&id_b).unwrap();
        assert!((a.balance() - 66_000.0).abs() < 1e-6, "{}", a.balance());
        assert!((b.balance() - 44_000.0).abs() < 1e-6, "{}", b.balance());
        // Emergent (not target) fraction: still 100% equity (no rebalance).
        assert!((a.stock_fraction() - 1.0).abs() < 1e-6);
        assert!((b.stock_fraction() - 1.0).abs() < 1e-6);
        // Aggregate is recomputed from parts (NOT the ignored 999_999).
        let sum: f64 = p.accounts().map(|(_, x)| x.balance()).sum();
        assert_eq!(p.total_balance(), sum);
        assert!((p.total_balance() - 110_000.0).abs() < 1e-6);
        assert!((p.aggregate_stock_fraction() - 1.0).abs() < 1e-6);
    }

    #[test]
    fn fold_accounts_insurance_cash_value_is_non_market() {
        // merrillfront-7iky Task 2: an `InsuranceCashValue` account must NOT
        // grow from the market sleeve returns during the fold (its balance is
        // driven solely by the life-insurance overlay in a later task). A
        // sibling `Taxable` account, seeded equal, DOES grow. Net cashflow
        // (reconcile) still applies to the CV account — only market growth is
        // skipped.
        let id_taxable = AccountId::new();
        let id_cv = AccountId::new();
        let mut accounts = BTreeMap::new();
        // Both seeded at 100% equity (single equity sleeve), $100k each.
        accounts.insert(
            id_taxable,
            RuntimeAccount::from_scalar(100_000.0, 1.0, AccountType::Taxable),
        );
        accounts.insert(
            id_cv,
            RuntimeAccount::from_scalar(100_000.0, 1.0, AccountType::InsuranceCashValue),
        );
        let balance: f64 = accounts.values().map(|a| a.balance()).sum();
        let mut p = PortfolioState {
            balance,
            stock_fraction: 1.0,
            accounts,
            cad_to_usd: None,
            tax_fx_pinned: false,
            investment_income: Vec::new(),
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            sleeve_priority: SleevePriority::ProRata,
            unapplied_attribution: 0.0,
            consumption_withdrawals: None,
            charitable_inkind_remaining: 0.0,
            consumption_refund: None,
            cash_buffer: None,
            replacement_journal: ReplacementJournal::default(),
            usd_cash_book: None,
            cad_cash_book: None,
            housing: None,
            housing_receipt: None,
            housing_book: None,
            funding_policy: Default::default(),
            tax_arrears: Vec::new(),
            unpaid_premiums: 0.0,
            unpaid_spending: 0.0,
            proved: Default::default(),
        };

        let empty: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 999_999.0, // ignored on multi-account path
            stock_fraction: 1.0,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.10,
            returns_b: 0.10,
            withdrawal_total: 0.0,
            attribution: &empty,
            income: 0.0,
        });

        // Taxable account grew at the 10% equity leg.
        let taxable = p.account(&id_taxable).unwrap();
        assert!(
            taxable.balance() > 100_000.0,
            "Taxable account must grow from market returns; got {}",
            taxable.balance()
        );
        assert!(
            (taxable.balance() - 110_000.0).abs() < 1e-6,
            "{}",
            taxable.balance()
        );

        // InsuranceCashValue account is unchanged — market growth skipped.
        let cv = p.account(&id_cv).unwrap();
        assert!(
            (cv.balance() - 100_000.0).abs() < 1e-6,
            "InsuranceCashValue account must NOT grow from market returns; got {}",
            cv.balance()
        );
    }

    #[test]
    fn fold_accounts_insurance_cash_value_still_takes_cashflow() {
        // merrillfront-7iky Task 2: skipping market growth must NOT block net
        // cashflow. A withdrawal attributed to the CV account still debits it
        // (reconcile applies) — proving only market growth is suppressed.
        let id_taxable = AccountId::new();
        let id_cv = AccountId::new();
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id_taxable,
            RuntimeAccount::from_scalar(100_000.0, 1.0, AccountType::Taxable),
        );
        accounts.insert(
            id_cv,
            RuntimeAccount::from_scalar(100_000.0, 1.0, AccountType::InsuranceCashValue),
        );
        let balance: f64 = accounts.values().map(|a| a.balance()).sum();
        let mut p = PortfolioState {
            balance,
            stock_fraction: 1.0,
            accounts,
            cad_to_usd: None,
            tax_fx_pinned: false,
            investment_income: Vec::new(),
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            sleeve_priority: SleevePriority::ProRata,
            unapplied_attribution: 0.0,
            consumption_withdrawals: None,
            charitable_inkind_remaining: 0.0,
            consumption_refund: None,
            cash_buffer: None,
            replacement_journal: ReplacementJournal::default(),
            usd_cash_book: None,
            cad_cash_book: None,
            housing: None,
            housing_receipt: None,
            housing_book: None,
            funding_policy: Default::default(),
            tax_arrears: Vec::new(),
            unpaid_premiums: 0.0,
            unpaid_spending: 0.0,
            proved: Default::default(),
        };

        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        attribution.insert(id_cv, Currency::new(Decimal::from(10_000)));
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 999_999.0,
            stock_fraction: 1.0,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.10,
            returns_b: 0.10,
            withdrawal_total: 10_000.0,
            attribution: &attribution,
            income: 0.0,
        });

        // CV account: no market growth, but the $10k withdrawal still landed.
        let cv = p.account(&id_cv).unwrap();
        assert!(
            (cv.balance() - 90_000.0).abs() < 1e-6,
            "CV withdrawal (reconcile) must still apply; got {}",
            cv.balance()
        );
    }

    #[test]
    fn fold_accounts_multi_account_debits_attribution_and_credits_income() {
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let mut p = two_account(id_a, 60_000, id_b, 40_000);
        // No returns, so we isolate cashflow effects.
        let mut attribution = BTreeMap::new();
        attribution.insert(id_b, Currency::<USD>::new(Decimal::from(10_000)));
        let empty_pa: BTreeMap<AccountId, f32> = BTreeMap::new();
        // Income funds half the consumption; only the remaining $5k is sold.
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 0.0,
            stock_fraction: 0.0,
            per_account_stock_fraction: &empty_pa,
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 10_000.0,
            attribution: &attribution,
            income: 5_000.0,
        });
        // Total: 60k + 40k − 10k (debit) + 5k (income) = 95k.
        assert!((p.total_balance() - 95_000.0).abs() < 1e-6);
        let expected_a = 60_000.0;
        let expected_b = 35_000.0;
        assert!((p.account(&id_a).unwrap().balance() - expected_a).abs() < 1e-6);
        assert!((p.account(&id_b).unwrap().balance() - expected_b).abs() < 1e-6);
    }

    #[test]
    fn apply_exogenous_debit_reduces_single_account_balance() {
        let mut ps = single_account_state(100_000.0, 0.6);
        let only_id = *ps.account_ids().next().unwrap();
        let mut attribution = BTreeMap::new();
        attribution.insert(only_id, Currency::<USD>::new(Decimal::new(7_000, 0)));
        ps.apply_exogenous_debit(&attribution, false);
        assert!((ps.total_balance() - 93_000.0).abs() < 1.0);
    }

    #[test]
    fn apply_exogenous_credit_raises_single_account_balance() {
        // zrxu / ADR 0058: a life-insurance death benefit adds to the estate.
        let mut ps = single_account_state(100_000.0, 0.6);
        let only_id = *ps.account_ids().next().unwrap();
        let mut attribution = BTreeMap::new();
        attribution.insert(only_id, Currency::<USD>::new(Decimal::new(1_000_000, 0)));
        ps.apply_exogenous_credit(&attribution, date());
        assert!((ps.total_balance() - 1_100_000.0).abs() < 1.0);
        // Allocation preserved (proceeds split the existing stock fraction).
        assert!((ps.aggregate_stock_fraction() - 0.6).abs() < 1e-6);
    }

    #[test]
    fn apply_exogenous_credit_empty_attribution_is_noop() {
        // The golden-safety bar: an empty ExogenousCredit leaves balance +
        // allocation unchanged. (Compared on the SAME instance — two separate
        // `single_account_state` calls mint distinct random Account/Lot ids, so
        // full `PartialEq` across constructions would never hold.)
        let mut ps = single_account_state(100_000.0, 0.6);
        let bal_before = ps.total_balance();
        let sf_before = ps.aggregate_stock_fraction();
        ps.apply_exogenous_credit(&BTreeMap::new(), date());
        assert_eq!(ps.total_balance().to_bits(), bal_before.to_bits());
        assert_eq!(ps.aggregate_stock_fraction().to_bits(), sf_before.to_bits());
    }

    #[test]
    fn apply_exogenous_credit_unknown_account_is_noop() {
        let mut ps = single_account_state(100_000.0, 0.6);
        let bal_before = ps.total_balance();
        let mut attribution = BTreeMap::new();
        attribution.insert(
            AccountId::new(),
            Currency::<USD>::new(Decimal::new(50_000, 0)),
        );
        ps.apply_exogenous_credit(&attribution, date());
        // An unknown account id credits nothing.
        assert_eq!(ps.total_balance().to_bits(), bal_before.to_bits());
    }

    #[test]
    fn apply_exogenous_credit_into_depleted_account_lands_in_full() {
        // The load-bearing robustness fix (zrxu): a death benefit must land even
        // into a FULLY-DRAWN-DOWN estate (the portfolio drained to $0 before
        // death). Deplete the account, then credit the coverage — the balance
        // must become ≈ coverage (the proceeds are never silently dropped). The
        // life component's `deposit_account` picker (`require_positive = false`)
        // is what guarantees a target exists even at $0; this asserts the
        // portfolio-level credit then deposits it in full.
        let mut ps = single_account_state(100_000.0, 0.6);
        let only_id = *ps.account_ids().next().unwrap();
        // Drain the account to $0 (a large debit floors at zero).
        let mut drain = BTreeMap::new();
        drain.insert(only_id, Currency::<USD>::new(Decimal::new(100_000, 0)));
        ps.apply_exogenous_debit(&drain, false);
        assert!(ps.total_balance() < 1.0, "account drained to ~0");
        // Now the death benefit lands into the depleted account.
        let mut proceeds = BTreeMap::new();
        proceeds.insert(only_id, Currency::<USD>::new(Decimal::new(1_000_000, 0)));
        ps.apply_exogenous_credit(&proceeds, date());
        assert!(
            (ps.total_balance() - 1_000_000.0).abs() < 1.0,
            "proceeds must land in full into a depleted estate: balance={}",
            ps.total_balance()
        );
    }

    // ---- c5dw2x / ADR 0075: exogenous debits/credits preserve lot state ----

    /// One account with APPRECIATED lots: equity sleeve $3,000 backed by
    /// 1,000 shares at basis 1.0 (embedded gain $2,000; price 3.0), bond
    /// sleeve $600 backed by 500 shares at basis 1.0 (gain $100; price 1.2).
    fn appreciated_state(account_type: AccountType) -> (PortfolioState, AccountId) {
        let id = AccountId::new();
        let lot = |qty: f64, sym: &str, ac: AssetClass| RuntimeLot {
            fund_history: None,
            price_weight: 1.0,
            id: LotId::new(),
            symbol: Symbol::new(sym),
            quantity: qty,
            basis: LotBasis::uniform(1.0),
            acquired_at: Date::from_ymd(2000, 1, 1).unwrap(),
            purchased_at: None,
            asset_class: ac,
        };
        let mut accounts = BTreeMap::new();
        accounts.insert(
            id,
            RuntimeAccount {
                equity: Sleeve::new(
                    3_000.0,
                    vec![lot(1_000.0, "SYNTH_STOCKS", AssetClass::Equity)],
                ),
                bond: Sleeve::new(600.0, vec![lot(500.0, "SYNTH_BONDS", AssetClass::Bond)]),
                currency: CurrencyFacet::Usd,
                account_type,
                overlay_managed: false,
                purchase_policy: None,
                cash_growth: Default::default(),
                lot_selection: Default::default(),
            },
        );
        let mut ps = PortfolioState {
            balance: 0.0,
            stock_fraction: 0.0,
            accounts,
            cad_to_usd: None,
            tax_fx_pinned: false,
            investment_income: Vec::new(),
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            sleeve_priority: SleevePriority::ProRata,
            unapplied_attribution: 0.0,
            consumption_withdrawals: None,
            charitable_inkind_remaining: 0.0,
            consumption_refund: None,
            cash_buffer: None,
            replacement_journal: ReplacementJournal::default(),
            usd_cash_book: None,
            cad_cash_book: None,
            housing: None,
            housing_receipt: None,
            housing_book: None,
            funding_policy: Default::default(),
            tax_arrears: Vec::new(),
            unpaid_premiums: 0.0,
            unpaid_spending: 0.0,
            proved: Default::default(),
        };
        ps.recompute_aggregate_cache();
        (ps, id)
    }

    fn embedded_gain(s: &Sleeve) -> f64 {
        s.value()
            - s.lots
                .iter()
                .map(|l| l.quantity * l.basis.us_per_unit)
                .sum::<f64>()
    }

    /// Economic check, including an eventual sale: saved pay must add cost,
    /// not capital gain. Exercise scalar, multi-account and buffer overflow.
    #[test]
    fn saved_income_acquires_basis_at_current_fx_and_date() {
        for buffer in [None, Some(0.0_f64), Some(200.0)] {
            let (mut p, id) = appreciated_state(AccountType::Taxable);
            p.set_cad_to_usd(Some(cad_usd_080()));
            if let Some(target) = buffer {
                p.install_cash_buffer(target.max(0.01), CurrencyFacet::Usd);
            }
            let at = Date::from_ymd(2026, 9, 7).unwrap();
            p.fold_accounts(AccountFold {
                at,
                aggregate_ending_balance: 4_320.0,
                stock_fraction: p.aggregate_stock_fraction(),
                per_account_stock_fraction: &BTreeMap::new(),
                returns_a: 0.0,
                returns_b: 0.0,
                withdrawal_total: 280.0,
                attribution: &BTreeMap::new(),
                income: 1_000.0,
            });
            assert!((p.total_balance() - 4_320.0).abs() < 1e-8);
            let acct = p.account(&id).unwrap();
            let new_lots: Vec<_> = acct
                .equity
                .lots
                .iter()
                .chain(&acct.bond.lots)
                .filter(|l| l.acquired_at == at)
                .collect();
            let invested = 720.0 - buffer.map(|x| x.max(0.01)).unwrap_or(0.0);
            assert!(
                (new_lots
                    .iter()
                    .map(|l| l.quantity * l.basis.us_per_unit)
                    .sum::<f64>()
                    - invested)
                    .abs()
                    < 1e-8
            );
            assert!(
                (new_lots
                    .iter()
                    .map(|l| l.quantity * l.basis.ca_per_unit)
                    .sum::<f64>()
                    - invested / 0.8)
                    .abs()
                    < 1e-8
            );
            let gains = [&acct.equity, &acct.bond]
                .into_iter()
                .flat_map(|s| {
                    crate::realization::realize_taxable_withdrawal_at_fx(s, s.value(), at, 0.8)
                        .income
                })
                .filter(|l| {
                    matches!(
                        l.facet,
                        cashflow::TaxFacet::RealizedLTCGUS | cashflow::TaxFacet::RealizedSTCGUS
                    )
                })
                .map(|l| l.amount)
                .sum::<f64>();
            assert!(
                (gains - 2_100.0).abs() < 1e-7,
                "saved pay became a gain: {gains}"
            );
        }
    }

    #[test]
    fn spent_income_does_not_mint_basis_or_move_assets_between_accounts() {
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        p.install_cash_buffer(200.0, CurrencyFacet::Usd);
        let before = p.account(&id).unwrap().clone();
        p.fold_accounts(AccountFold {
            at: date(),
            aggregate_ending_balance: 3_600.0,
            stock_fraction: 0.5,
            per_account_stock_fraction: &BTreeMap::new(),
            returns_a: 0.0,
            returns_b: 0.0,
            withdrawal_total: 1_000.0,
            attribution: &BTreeMap::new(),
            income: 1_000.0,
        });
        assert_eq!(*p.account(&id).unwrap(), before);
        assert_eq!(p.total_balance(), 3_600.0);
    }

    fn dividend_yields() -> crate::foreign_dividend::DividendYields {
        crate::foreign_dividend::DividendYields {
            us_qualified: 0.0,
            ca_eligible: 0.0,
            foreign_qualified: 0.01,
            foreign_ordinary: 0.0,
            withholding_qualified: 0.0015,
            withholding_ordinary: 0.0,
        }
    }

    #[test]
    fn dividends_preserve_account_ownership_and_pension_boundary() {
        use crate::foreign_dividend::AccountDividendTax;
        let (mut p, taxable) = appreciated_state(AccountType::Taxable);
        let pension = AccountId::new();
        let mut reserved = p.accounts[&taxable].clone();
        reserved.account_type = AccountType::RothIra;
        p.accounts.insert(pension, reserved);
        p.set_funding_policy(funding::FundingPolicy::UnrestrictedOnly);
        p.recompute_aggregate_cache();
        p.install_cash_buffer(10_000., CurrencyFacet::Usd);
        let buffer = p.cash_buffer().unwrap().account_id;
        let before = p.total_balance();
        let base = p.accounts[&pension].equity.value();
        let pension_bond = p.accounts[&pension].bond.clone();
        let receipts = p.emit_account_dividends(&dividend_yields(), date());
        assert_eq!(receipts.len(), 2);
        let sheltered = receipts.iter().find(|r| r.account == pension).unwrap();
        assert_eq!(sheltered.tax, AccountDividendTax::Deferred);
        assert!((p.accounts[&pension].equity.value() - base * 0.9985).abs() < 1e-8);
        assert_eq!(p.accounts[&pension].bond, pension_bond);
        // Only taxable net dividends (not the pension's) fund the buffer.
        assert!((p.accounts[&buffer].balance() - base * 0.0085).abs() < 1e-8);
        assert!((before - p.total_balance() - base * 0.003).abs() < 1e-8);
        assert!(!p.can_fund(&pension));
    }

    #[test]
    fn dividends_reinvest_in_each_owner_account_without_buffer() {
        let (mut p, a) = appreciated_state(AccountType::Taxable);
        let b = AccountId::new();
        p.accounts.insert(b, p.accounts[&a].clone());
        p.recompute_aggregate_cache();
        let before = p.accounts[&a].clone();
        p.emit_account_dividends(&dividend_yields(), date());
        for id in [a, b] {
            assert!((p.accounts[&id].equity.value() - before.equity.value() * 0.9985).abs() < 1e-8);
            assert_eq!(p.accounts[&id].bond, before.bond);
        }
    }

    #[test]
    fn cad_dividend_receipts_and_reinvestment_basis_are_in_correct_units() {
        let (mut p, id) = appreciated_state(AccountType::CaNonRegistered);
        p.accounts.get_mut(&id).unwrap().currency = CurrencyFacet::Cad;
        p.set_cad_to_usd(Some(cad_usd_080()));
        p.recompute_aggregate_cache();
        let before = p.total_balance();
        let native_equity = p.accounts[&id].equity.value();
        let at = Date::from_ymd(2026, 9, 7).unwrap();
        let receipt = p.emit_account_dividends(&dividend_yields(), at)[0];
        assert!((receipt.emission.total_gross() - native_equity * 0.8 * 0.01).abs() < 1e-8);
        assert!((before - p.total_balance() - receipt.emission.total_withholding()).abs() < 1e-8);
        let lot = p.accounts[&id].equity.lots.last().unwrap();
        assert!((lot.quantity * lot.basis.us_per_unit - receipt.emission.net_cash()).abs() < 1e-8);
        assert!(
            (lot.quantity * lot.basis.ca_per_unit - receipt.emission.net_cash() / 0.8).abs() < 1e-8
        );
    }

    #[test]
    fn reinvested_net_dividend_adds_only_net_basis() {
        let (mut p, id) = appreciated_state(AccountType::Taxable);
        p.set_cad_to_usd(Some(cad_usd_080()));
        let at = Date::from_ymd(2026, 9, 7).unwrap();
        p.apply_foreign_dividend(100.0, 15.0, at);
        assert!((p.total_balance() - 3_585.0).abs() < 1e-8);
        let acct = p.account(&id).unwrap();
        let lots: Vec<_> = acct
            .equity
            .lots
            .iter()
            .chain(&acct.bond.lots)
            .filter(|l| l.acquired_at == at)
            .collect();
        assert!(
            (lots
                .iter()
                .map(|l| l.quantity * l.basis.us_per_unit)
                .sum::<f64>()
                - 85.0)
                .abs()
                < 1e-8
        );
        assert!(
            (lots
                .iter()
                .map(|l| l.quantity * l.basis.ca_per_unit)
                .sum::<f64>()
                - 106.25)
                .abs()
                < 1e-8
        );
        // The gross dividend left the holding; net reinvestment adds no gain.
        assert!((embedded_gain(&acct.equity) + embedded_gain(&acct.bond) - 2_000.0).abs() < 1e-7);
    }

    #[test]
    fn exogenous_debit_unrealized_kind_is_price_preserving_pro_rata() {
        // The c5dw2x regression: a premium-style debit (no realization step)
        // must NOT step up basis. Pre-fix, reseed_sleeves replaced the lot
        // ledger with basis==value lots — embedded gain $2,100 → $0 on a
        // $0.008 debit. Now both values and quantities scale by the same
        // factor: price and per-share basis unchanged, gain scales pro-rata.
        let (mut ps, id) = appreciated_state(AccountType::Taxable);
        let mut attribution = BTreeMap::new();
        attribution.insert(id, Currency::<USD>::new(Decimal::new(360, 0))); // 10%
        ps.apply_exogenous_debit(&attribution, false);
        let acct = ps.account(&id).unwrap();
        assert!((ps.total_balance() - 3_240.0).abs() < 1e-9);
        // Price preserved on both sleeves.
        assert!((acct.equity.value() / acct.equity.lots[0].quantity - 3.0).abs() < 1e-12);
        assert!((acct.bond.value() / acct.bond.lots[0].quantity - 1.2).abs() < 1e-12);
        // Per-share basis untouched; quantities scaled ×0.9.
        assert!((acct.equity.lots[0].basis.us_per_unit - 1.0).abs() < 1e-12);
        assert!((acct.equity.lots[0].quantity - 900.0).abs() < 1e-9);
        assert!((acct.bond.lots[0].quantity - 450.0).abs() < 1e-9);
        // Embedded gain survives (scaled, NOT erased).
        assert!((embedded_gain(&acct.equity) - 1_800.0).abs() < 1e-9);
        assert!((embedded_gain(&acct.bond) - 90.0).abs() < 1e-9);
    }

    #[test]
    fn exogenous_debit_realized_tax_kind_scales_values_only_on_taxable() {
        // A Tax debit whose lot sells the runner already realized + drained
        // (realize_attribution) must not drain quantities a second time:
        // values scale, quantities stay (the runner's drain_lots is the
        // single quantity-reduction site for that seam).
        let (mut ps, id) = appreciated_state(AccountType::Taxable);
        let mut attribution = BTreeMap::new();
        attribution.insert(id, Currency::<USD>::new(Decimal::new(360, 0)));
        ps.apply_exogenous_debit(&attribution, true);
        let acct = ps.account(&id).unwrap();
        assert!((ps.total_balance() - 3_240.0).abs() < 1e-9);
        assert!((acct.equity.lots[0].quantity - 1_000.0).abs() < 1e-12);
        assert!((acct.bond.lots[0].quantity - 500.0).abs() < 1e-12);
        assert!((acct.equity.lots[0].basis.us_per_unit - 1.0).abs() < 1e-12);
    }

    #[test]
    fn exogenous_debit_realized_flag_still_pro_rata_on_non_taxable() {
        // realize_attribution drains lots ONLY for Taxable/CaNonRegistered;
        // a Tax debit attributed to a deferred account had no step-1 drain,
        // so it takes the pro-rata branch even with the flag set.
        let (mut ps, id) = appreciated_state(AccountType::TraditionalIra);
        let mut attribution = BTreeMap::new();
        attribution.insert(id, Currency::<USD>::new(Decimal::new(360, 0)));
        ps.apply_exogenous_debit(&attribution, true);
        let acct = ps.account(&id).unwrap();
        assert!((acct.equity.lots[0].quantity - 900.0).abs() < 1e-9);
        assert!((acct.bond.lots[0].quantity - 450.0).abs() < 1e-9);
    }

    #[test]
    fn exogenous_debit_full_drain_empties_sleeves_without_husks() {
        // Draining to $0 clears the lot ledgers (no zero-value lot husks for
        // a later credit to misprice).
        let (mut ps, id) = appreciated_state(AccountType::Taxable);
        let mut attribution = BTreeMap::new();
        attribution.insert(id, Currency::<USD>::new(Decimal::new(10_000, 0)));
        ps.apply_exogenous_debit(&attribution, false);
        let acct = ps.account(&id).unwrap();
        assert!(ps.total_balance() < 1e-9);
        assert!(acct.equity.lots.is_empty() && acct.bond.lots.is_empty());
    }

    #[test]
    fn exogenous_credit_mints_zero_gain_lot_and_preserves_existing_gain() {
        // The credit-side twin: a tax-free inflow mints a fresh basis==value
        // lot at the sleeve's current price and leaves the existing lots'
        // unrealized gain untouched. Pre-fix the whole account was reseeded
        // basis==value — a full step-up on every benefit month.
        let (mut ps, id) = appreciated_state(AccountType::Taxable);
        let mut attribution = BTreeMap::new();
        attribution.insert(id, Currency::<USD>::new(Decimal::new(720, 0)));
        ps.apply_exogenous_credit(&attribution, date());
        let acct = ps.account(&id).unwrap();
        assert!((ps.total_balance() - 4_320.0).abs() < 1e-9);
        // Split at the prior stock fraction (3000/3600): equity +600, bond
        // +120 (stock_fraction() is f32, so the split is exact only to ~1e-4).
        assert!((acct.equity.value() - 3_600.0).abs() < 1e-3);
        assert!((acct.bond.value() - 720.0).abs() < 1e-3);
        // Existing lots untouched; one new lot per sleeve at current price.
        assert_eq!(acct.equity.lots.len(), 2);
        assert_eq!(acct.bond.lots.len(), 2);
        assert!((acct.equity.lots[0].quantity - 1_000.0).abs() < 1e-12);
        assert!((acct.equity.lots[1].quantity - 200.0).abs() < 1e-3); // 600 / price 3.0
        assert!((acct.equity.lots[1].basis.us_per_unit - 3.0).abs() < 1e-12);
        assert_eq!(acct.equity.lots[1].acquired_at, date());
        // Embedded gain unchanged in BOTH sleeves — the credit carries none.
        assert!((embedded_gain(&acct.equity) - 2_000.0).abs() < 1e-3);
        assert!((embedded_gain(&acct.bond) - 100.0).abs() < 1e-3);
        // Aggregate stock fraction preserved (proceeds follow the allocation).
        assert!((ps.aggregate_stock_fraction() - 3_600.0 / 4_320.0).abs() < 1e-6);
    }

    #[test]
    fn single_account_state_preserves_given_fraction() {
        let p = single_account_state(1_000.0, 0.6);
        assert!((p.balance - 1_000.0).abs() < 1e-9);
        assert!((p.stock_fraction - 0.6).abs() < 1e-6);
        let (_, acct) = p.accounts().next().unwrap();
        assert!((acct.stock_fraction() - 0.6).abs() < 1e-6);
        assert!((acct.equity.value() - 600.0).abs() < 600.0 * 1e-6);
        assert!((acct.bond.value() - 400.0).abs() < 400.0 * 1e-6);
    }

    #[test]
    fn sleeve_value_and_emergent_fraction() {
        use domain::asset_class::AssetClass;
        let eq = Sleeve::new(75.0, vec![]);
        let bd = Sleeve::new(25.0, vec![]);
        let acct = RuntimeAccount {
            equity: eq,
            bond: bd,
            currency: CurrencyFacet::Usd,
            account_type: AccountType::Taxable,
            overlay_managed: false,
            purchase_policy: None,
            cash_growth: Default::default(),
            lot_selection: Default::default(),
        };
        assert!((acct.balance() - 100.0).abs() < 1e-12);
        assert!((acct.stock_fraction() - 0.75).abs() < 1e-9);
        // Zero-balance account: emergent fraction is 0.0 (no equity / no total).
        let empty = RuntimeAccount {
            equity: Sleeve::new(0.0, vec![]),
            bond: Sleeve::new(0.0, vec![]),
            currency: CurrencyFacet::Usd,
            account_type: AccountType::Taxable,
            overlay_managed: false,
            purchase_policy: None,
            cash_growth: Default::default(),
            lot_selection: Default::default(),
        };
        assert_eq!(empty.stock_fraction(), 0.0);
        let _ = AssetClass::Equity; // ensure import is exercised
    }

    // --- pre-fold Trade application site (ADR 0051 step 4a, i4ug; n4fo) ------

    /// Drive both phases of a pre-fold premium `Sell` the way the runner does
    /// (n4fo / ADR 0062 §1): compute the pure plan, drain the realized lots
    /// (the work `MCRunner::emit_taxable_realization` does live, minus event
    /// emission — irrelevant to these state-level assertions), then debit the
    /// sleeve value. A `None` plan (Buy / unknown account / degenerate sleeve)
    /// leaves state untouched — the no-op the seam guarantees.
    fn apply_pre_fold_sale(ps: &mut PortfolioState, trade: &crate::action::TradeDecision) {
        if let Some(sale) = ps.pre_fold_sale_plan(trade, date()) {
            ps.drain_lots(&sale.account, &sale.realization.decrements);
            ps.apply_pre_fold_sale_debit(&sale.account, sale.asset_class, sale.proceeds);
        }
    }

    #[test]
    fn apply_pre_fold_trade_sell_reduces_balance() {
        use crate::action::{TradeDecision, TradeSide};
        // Single account, $100k @ 60% equity → equity sleeve $60k, one synthetic
        // lot of 60k shares @ basis 1.0 → synthetic price 1.0. Sell 10,000
        // shares → proceeds $10,000 out of the equity sleeve.
        let mut ps = single_account_state(100_000.0, 0.6);
        let id = *ps.account_ids().next().unwrap();
        // Equity sleeve starts at bal·sf (f32 round-trip on 0.6, so use the
        // actual seeded values as the baseline rather than nominal 60k/40k).
        let eq0 = ps.account(&id).unwrap().equity.value();
        let bd0 = ps.account(&id).unwrap().bond.value();
        let bal0 = ps.total_balance();
        // Equity lot is one synthetic share-pool at price 1.0 (basis 1.0,
        // quantity == value), so 10,000 shares == $10,000 proceeds.
        let trade = TradeDecision {
            account: id,
            symbol: Symbol::new("SYNTH_STOCKS"),
            side: TradeSide::Sell,
            quantity: 10_000.0,
            lot_id: None,
        };
        apply_pre_fold_sale(&mut ps, &trade);
        // Balance drops by the $10,000 proceeds.
        assert!(
            (ps.total_balance() - (bal0 - 10_000.0)).abs() < 1e-3,
            "{}",
            ps.total_balance()
        );
        // Equity sleeve drained by $10k; bond sleeve untouched.
        let acct = ps.account(&id).unwrap();
        assert!(
            (acct.equity.value() - (eq0 - 10_000.0)).abs() < 1e-3,
            "{}",
            acct.equity.value()
        );
        assert!(
            (acct.bond.value() - bd0).abs() < 1e-6,
            "{}",
            acct.bond.value()
        );
    }

    #[test]
    fn full_sale_round_trip_leaves_no_units_to_reprice_the_next_purchase() {
        use crate::action::{TradeDecision, TradeSide};
        let mut ps = single_account_state(100_000., 0.6);
        let id = *ps.account_ids().next().unwrap();
        let sleeve = &ps.accounts[&id].bond;
        let price = sleeve.purchase_quote("SYNTH_BONDS").0;
        let trade = TradeDecision {
            account: id,
            symbol: Symbol::new("SYNTH_BONDS"),
            side: TradeSide::Sell,
            quantity: sleeve.pricing_units().next_down(),
            lot_id: None,
        };
        apply_pre_fold_sale(&mut ps, &trade);
        let sleeve = &ps.accounts[&id].bond;
        assert_eq!(sleeve.value(), 0.);
        assert_eq!(sleeve.pricing_units(), 0.);
        assert_eq!(sleeve.purchase_quote("SYNTH_BONDS").0, price);
    }

    #[test]
    fn apply_pre_fold_trade_buy_is_noop() {
        use crate::action::{TradeDecision, TradeSide};
        // A Buy is NOT a wealth-out conversion at this seam — ignored.
        let mut ps = single_account_state(100_000.0, 0.6);
        let before = ps.clone();
        let id = *ps.account_ids().next().unwrap();
        let trade = TradeDecision {
            account: id,
            symbol: Symbol::new("SYNTH_STOCKS"),
            side: TradeSide::Buy,
            quantity: 5_000.0,
            lot_id: None,
        };
        apply_pre_fold_sale(&mut ps, &trade);
        assert_eq!(ps, before, "Buy must be a no-op at the pre-fold seam");
    }

    #[test]
    fn apply_pre_fold_trade_unknown_account_is_noop() {
        use crate::action::{TradeDecision, TradeSide};
        let mut ps = single_account_state(100_000.0, 0.6);
        let before = ps.clone();
        let trade = TradeDecision {
            account: AccountId::new(), // not in the state
            symbol: Symbol::new("SYNTH_STOCKS"),
            side: TradeSide::Sell,
            quantity: 1_000.0,
            lot_id: None,
        };
        apply_pre_fold_sale(&mut ps, &trade);
        assert_eq!(ps, before, "unknown account id must leave state untouched");
    }

    #[test]
    fn apply_pre_fold_trade_routes_bond_symbol_to_bond_sleeve() {
        use crate::action::{TradeDecision, TradeSide};
        let mut ps = single_account_state(100_000.0, 0.6); // eq ~$60k, bond ~$40k
        let id = *ps.account_ids().next().unwrap();
        let eq0 = ps.account(&id).unwrap().equity.value();
        let bd0 = ps.account(&id).unwrap().bond.value();
        let bal0 = ps.total_balance();
        let trade = TradeDecision {
            account: id,
            symbol: Symbol::new("SYNTH_BONDS"),
            side: TradeSide::Sell,
            quantity: 8_000.0, // bond price 1.0 → $8,000 proceeds
            lot_id: None,
        };
        apply_pre_fold_sale(&mut ps, &trade);
        let acct = ps.account(&id).unwrap();
        assert!(
            (acct.bond.value() - (bd0 - 8_000.0)).abs() < 1e-3,
            "{}",
            acct.bond.value()
        );
        assert!(
            (acct.equity.value() - eq0).abs() < 1e-6,
            "{}",
            acct.equity.value()
        );
        assert!((ps.total_balance() - (bal0 - 8_000.0)).abs() < 1e-3);
    }

    #[test]
    fn apply_pre_fold_trade_clamps_to_sleeve_value() {
        use crate::action::{TradeDecision, TradeSide};
        // Selling more shares than the sleeve holds drains it to zero (clamped),
        // never negative — mirrors the realization clamp.
        let mut ps = single_account_state(100_000.0, 0.6); // eq ~$60k, bond ~$40k
        let id = *ps.account_ids().next().unwrap();
        let bd0 = ps.account(&id).unwrap().bond.value();
        let trade = TradeDecision {
            account: id,
            symbol: Symbol::new("SYNTH_STOCKS"),
            side: TradeSide::Sell,
            quantity: 999_999.0,
            lot_id: None,
        };
        apply_pre_fold_sale(&mut ps, &trade);
        let acct = ps.account(&id).unwrap();
        assert!(
            (acct.equity.value() - 0.0).abs() < 1e-6,
            "{}",
            acct.equity.value()
        );
        // Only the equity sleeve is sold; bond remains untouched.
        assert!(
            (ps.total_balance() - bd0).abs() < 1e-6,
            "{}",
            ps.total_balance()
        );
    }

    #[test]
    fn apply_exogenous_debit_reduces_named_accounts_multi() {
        let cash = AccountId::new();
        let taxable = AccountId::new();
        let mut ps = two_account(cash, 20_000, taxable, 80_000);
        let mut attribution = BTreeMap::new();
        attribution.insert(cash, Currency::<USD>::new(Decimal::new(5_000, 0)));
        ps.apply_exogenous_debit(&attribution, false);
        assert!((ps.total_balance() - 95_000.0).abs() < 1.0);
        assert!((ps.account(&cash).unwrap().balance() - 15_000.0).abs() < 1.0);
        assert!((ps.account(&taxable).unwrap().balance() - 80_000.0).abs() < 1.0);
    }
}

/// Scalar-reference properties and supported cohort regressions. The old
/// weighted reference tests cover linear realization identities only; the
/// production cases additionally pin order, replacement capacity, exact holding
/// cohorts and source pricing. Scalar gain equality alone is insufficient.
#[cfg(test)]
mod coalesce_tests {
    use super::test_helpers::{single_account_state, single_account_state_with_id};
    use super::*;
    use crate::realization::{Realization, is_long_term, realize_taxable_withdrawal};
    use cashflow::TaxFacet;
    use proptest::prelude::*;

    use test_support::ymd;

    /// The fixed coalesce date: 2030-06-15. A 2029-06-15 acquisition is
    /// still short-term on that anniversary; earlier acquisitions are LT.
    fn today() -> Date {
        ymd(2030, 6, 15)
    }

    fn mklot(q: f64, b: f64, acquired: Date) -> RuntimeLot {
        RuntimeLot {
            fund_history: None,
            price_weight: 1.0,
            id: LotId::new(),
            symbol: Symbol::new("STOCKS"),
            quantity: q,
            basis: LotBasis::uniform(b),
            acquired_at: acquired,
            purchased_at: None,
            asset_class: AssetClass::Equity,
        }
    }

    #[test]
    fn exact_short_term_cohorts_merge_only_after_replacement_window() {
        let mut original = single_account_state(100., 1.);
        let id = *original.account_ids().next().unwrap();
        let mut first = mklot(10., 1., ymd(2030, 2, 1));
        first.purchased_at = Some(ymd(2030, 5, 15));
        let mut same = first.clone();
        same.id = LotId::new();
        let mut later = first.clone();
        later.id = LotId::new();
        later.acquired_at = ymd(2030, 1, 1);
        let sleeve = &mut original.accounts.get_mut(&id).unwrap().equity;
        sleeve.lots = vec![first.clone(), same.clone(), later.clone()];
        sleeve.set_value(60.);
        let mut inside = original.clone();
        inside.coalesce_long_term_lots(ymd(2030, 6, 14));
        assert_eq!(inside.account(&id).unwrap().equity.lots.len(), 3);
        let mut merged = original.clone();
        merged.coalesce_long_term_lots(today());
        let after = &merged.account(&id).unwrap().equity;
        assert_eq!(after.lots.len(), 2);
        assert_eq!(after.value(), 60.);
        assert_eq!(after.lots[0].quantity, 20.);
        assert_eq!(after.lots[0].acquired_at, ymd(2030, 2, 1));
        assert_eq!(after.lots[1].acquired_at, ymd(2030, 1, 1));
        // The two surviving holding dates cross into LT in different months.
        for at in [today(), ymd(2031, 1, 1), ymd(2031, 1, 2), ymd(2031, 2, 2)] {
            let before =
                realize_taxable_withdrawal(&original.account(&id).unwrap().equity, 12., at);
            let after = realize_taxable_withdrawal(after, 12., at);
            assert_eq!(before.income, after.income);
        }
        let mut interleaved = original.clone();
        interleaved.accounts.get_mut(&id).unwrap().equity.lots = vec![first, later, same];
        let order: Vec<_> = interleaved
            .account(&id)
            .unwrap()
            .equity
            .lots
            .iter()
            .map(|l| l.id)
            .collect();
        interleaved.coalesce_long_term_lots(today());
        assert_eq!(
            interleaved
                .account(&id)
                .unwrap()
                .equity
                .lots
                .iter()
                .map(|l| l.id)
                .collect::<Vec<_>>(),
            order
        );
        for lot in &mut original.accounts.get_mut(&id).unwrap().equity.lots {
            lot.purchased_at = None;
        }
        original.coalesce_long_term_lots(today());
        assert_eq!(
            original.account(&id).unwrap().equity.lots.len(),
            3,
            "unknown purchase dates do not establish expired replacement capacity"
        );
        for lot in &mut original.accounts.get_mut(&id).unwrap().equity.lots {
            lot.acquired_at = ymd(2020, 1, 1);
            lot.purchased_at = Some(ymd(2031, 1, 1));
        }
        original.coalesce_long_term_lots(today());
        assert_eq!(
            original.account(&id).unwrap().equity.lots.len(),
            3,
            "a future purchase is not an expired replacement window"
        );
    }

    #[test]
    fn compaction_preserves_the_tax_bucket_of_a_limited_repurchase() {
        let mut original = single_account_state(10., 1.);
        let id = *original.account_ids().next().unwrap();
        let owner = domain::id::MemberId::new();
        let mut short = mklot(10., 2., ymd(2030, 1, 1));
        short.purchased_at = Some(short.acquired_at);
        let mut long = mklot(10., 1., ymd(2020, 1, 1));
        long.purchased_at = Some(long.acquired_at);
        original.accounts.get_mut(&id).unwrap().equity.lots = vec![short, long];
        let run = |mut state: PortfolioState, compact| {
            if compact {
                state.coalesce_long_term_lots(today());
            }
            let sale = realize_taxable_withdrawal(&state.account(&id).unwrap().equity, 5., today());
            state.record_sales(
                id,
                owner,
                &sale.sells,
                today(),
                state.accounting_valuation(),
            );
            let mut replacement = mklot(5., 0.5, today());
            replacement.purchased_at = Some(today());
            state
                .accounts
                .get_mut(&id)
                .unwrap()
                .equity
                .lots
                .push(replacement);
            let replacement = state.accounts[&id].equity.lots.last().unwrap().id;
            state.capture_rebalance_acquisitions(id, AssetClass::Equity, [replacement], today());
            state
                .take_acquisition_reversals()
                .into_iter()
                .filter(|r| r.facet != TaxFacet::RealizedGainCA)
                .map(|r| {
                    (
                        domain::TaxAttribution::SoleOwner(r.member),
                        r.facet,
                        r.amount,
                    )
                })
                .collect::<Vec<_>>()
        };
        let reference = run(original.clone(), false);
        let owner = domain::TaxAttribution::SoleOwner(owner);
        assert_eq!(
            reference,
            vec![(owner.clone(), TaxFacet::RealizedSTCGUS, 7.5)]
        );
        assert_eq!(run(original.clone(), true), reference);
        // The old grouping sorted the lower basis first. A quantity-limited
        // replacement then reversed a different amount and a different bucket.
        original
            .accounts
            .get_mut(&id)
            .unwrap()
            .equity
            .lots
            .reverse();
        assert_eq!(
            run(original, false),
            vec![(owner, TaxFacet::RealizedLTCGUS, 2.5)]
        );
    }

    #[test]
    fn cohort_compaction_never_erases_sub_ulp_shares_or_reprices_remaining_units() {
        for (left, right) in [(1., 1e-20), (0.1, 0.2), (10., 20.)] {
            let mut state = single_account_state(10., 1.);
            let id = *state.account_ids().next().unwrap();
            let sleeve = &mut state.accounts.get_mut(&id).unwrap().equity;
            let a = mklot(left, 1., ymd(2020, 1, 1));
            let b = mklot(right, 1., ymd(2020, 1, 1));
            sleeve.lots = vec![a, b];
            let units = sleeve.pricing_units();
            let quote = sleeve.common_quote();
            state.coalesce_long_term_lots(today());
            let sleeve = &state.account(&id).unwrap().equity;
            assert_eq!(sleeve.pricing_units(), units);
            assert_eq!(sleeve.common_quote(), quote);
            if left + right - left != right || left + right - right != left {
                assert_eq!(sleeve.lots.len(), 2);
                assert_eq!(sleeve.lots[1].quantity, right);
            } else {
                assert_eq!(sleeve.lots.len(), 1);
            }
        }
    }

    /// Acquisition dates straddling the 1y boundary for [`today`], including
    /// the EXACT boundary day (2029-06-15 → short-term), one day
    /// short of it (2029-06-16 → short-term), and a leap day.
    fn acquired_dates() -> Vec<Date> {
        vec![
            ymd(2020, 1, 1),
            ymd(2024, 2, 29),
            ymd(2028, 12, 31),
            ymd(2029, 6, 14),
            ymd(2029, 6, 15), // exact anniversary — short-term
            ymd(2029, 6, 16), // one day short — short-term
            ymd(2029, 12, 1),
            ymd(2030, 5, 31),
            ymd(2030, 6, 15), // acquired on the coalesce date
        ]
    }

    /// Sale dates ≥ the coalesce date (the §3.3 contract: the earliest
    /// realization after a turn-end coalesce at t is at t+1; t itself is the
    /// degenerate bound), including a leap day and the far horizon.
    fn sale_dates() -> Vec<Date> {
        vec![
            ymd(2030, 6, 15),
            ymd(2030, 6, 16),
            ymd(2030, 12, 1),
            ymd(2031, 6, 14),
            ymd(2031, 6, 15),
            ymd(2032, 2, 29),
            ymd(2035, 1, 1),
            ymd(2090, 1, 1),
        ]
    }

    /// (quantity, basis, acquired-date index, is-zero-quantity-husk).
    type LotSpec = (f64, f64, usize, bool);

    fn arb_ledger() -> impl Strategy<Value = Vec<RuntimeLot>> {
        prop::collection::vec(
            (
                0.001f64..1_000.0,
                0.0f64..500.0,
                0usize..9,
                prop::bool::weighted(0.15),
            ),
            1..200,
        )
        .prop_map(|specs: Vec<LotSpec>| {
            let dates = acquired_dates();
            specs
                .into_iter()
                .map(|(q, b, di, husk)| mklot(if husk { 0.0 } else { q }, b, dates[di]))
                .collect()
        })
    }

    /// Sleeve from a ledger at a synthetic per-share price. `Q == 0` (all
    /// husks) gets a positive value — the ADR 0041 §1 priceless regime.
    fn sleeve_at_price(lots: Vec<RuntimeLot>, price: f64) -> Sleeve {
        let q: f64 = lots.iter().map(|l| l.quantity).sum();
        let value = if q > 0.0 { price * q } else { 100.0 };
        Sleeve::new(value, lots)
    }

    fn q_sum(s: &Sleeve) -> f64 {
        s.lots.iter().map(|l| l.quantity).sum()
    }

    fn b_sum(s: &Sleeve) -> f64 {
        s.lots
            .iter()
            .map(|l| l.quantity * l.basis.us_per_unit)
            .sum()
    }

    /// (Q_lt, B_lt, Q_st, B_st) at `at` — the LT/ST partition functionals.
    fn bucket_sums(s: &Sleeve, at: Date) -> (f64, f64, f64, f64) {
        let mut out = (0.0, 0.0, 0.0, 0.0);
        for l in &s.lots {
            if is_long_term(l.acquired_at, at) {
                out.0 += l.quantity;
                out.1 += l.quantity * l.basis.us_per_unit;
            } else {
                out.2 += l.quantity;
                out.3 += l.quantity * l.basis.us_per_unit;
            }
        }
        out
    }

    fn facet_sum(r: &Realization, facet: TaxFacet) -> f64 {
        r.income
            .iter()
            .filter(|i| i.facet == facet)
            .map(|i| i.amount)
            .sum()
    }

    /// Relative closeness at the design's 1e-9 bar (absolute floor 1e-9 for
    /// near-zero magnitudes).
    fn close(a: f64, b: f64) -> bool {
        (a - b).abs() <= 1e-9 * a.abs().max(b.abs()).max(1.0)
    }

    proptest! {
        /// Design §6 test 1 — read-equivalence: coalescing changes NO
        /// functional read. LTCG and STCG bucket sums (character, not just
        /// total), total sold/decremented shares, total proceeds, Q, B (the
        /// deemed-disposition ACB sum is exactly B) all within 1e-9 relative;
        /// sleeve value bitwise.
        #[test]
        fn coalesce_read_equivalence(
            lots in arb_ledger(),
            price in 0.5f64..1_000.0,
            sale_idx in 0usize..8,
            frac in 0.0f64..1.5,
        ) {
            let orig = sleeve_at_price(lots, price);
            let mut co = orig.clone();
            co.coalesce_long_term(today());

            // Sleeve value is never touched — bitwise.
            prop_assert_eq!(co.value().to_bits(), orig.value().to_bits());

            // Q / B (B == the deemed-disposition ACB sum).
            prop_assert!(close(q_sum(&co), q_sum(&orig)),
                "Q: {} vs {}", q_sum(&co), q_sum(&orig));
            prop_assert!(close(b_sum(&co), b_sum(&orig)),
                "B: {} vs {}", b_sum(&co), b_sum(&orig));

            // Realization at a sale date ≥ the coalesce date.
            let sale = sale_dates()[sale_idx];
            let amount = frac * orig.value();
            let r_orig = realize_taxable_withdrawal(&orig, amount, sale);
            let r_co = realize_taxable_withdrawal(&co, amount, sale);

            for facet in [TaxFacet::RealizedLTCGUS, TaxFacet::RealizedSTCGUS, TaxFacet::RealizedGainCA] {
                let (a, b) = (facet_sum(&r_orig, facet), facet_sum(&r_co, facet));
                prop_assert!(close(a, b), "{:?}: {} vs {}", facet, a, b);
            }
            let shares = |r: &Realization| -> f64 {
                r.sells.iter().map(|s| s.quantity).sum()
            };
            let dec_shares = |r: &Realization| -> f64 {
                r.decrements.iter().map(|d| d.shares).sum()
            };
            let proceeds = |r: &Realization| -> f64 {
                r.sells.iter().map(|s| s.quantity * s.unit_proceeds).sum()
            };
            prop_assert!(close(shares(&r_orig), shares(&r_co)),
                "sell shares: {} vs {}", shares(&r_orig), shares(&r_co));
            prop_assert!(close(dec_shares(&r_orig), dec_shares(&r_co)),
                "decrement shares: {} vs {}", dec_shares(&r_orig), dec_shares(&r_co));
            prop_assert!(close(proceeds(&r_orig), proceeds(&r_co)),
                "proceeds: {} vs {}", proceeds(&r_orig), proceeds(&r_co));
        }

        /// Design §6 test 2a — coalesce ∘ drain_pro_rata ≡ drain_pro_rata ∘
        /// coalesce on the functional reads (uniform scaling commutes with
        /// merging); sleeve values bitwise (neither order touches the value
        /// math differently).
        #[test]
        fn coalesce_commutes_with_drain_pro_rata(
            eq_lots in arb_ledger(),
            bond_lots in arb_ledger(),
            price in 0.5f64..1_000.0,
            target_frac in 0.0f64..1.2,
            sale_idx in 0usize..8,
        ) {
            let mut base = RuntimeAccount::from_scalar(0.0, 0.5, AccountType::Taxable);
            base.equity = sleeve_at_price(eq_lots, price);
            base.bond = sleeve_at_price(bond_lots, price * 0.5);
            let target = target_frac * base.balance();

            let mut a = base.clone(); // drain, then coalesce
            a.drain_pro_rata(target);
            a.equity.coalesce_long_term(today());
            a.bond.coalesce_long_term(today());

            let mut b = base.clone(); // coalesce, then drain
            b.equity.coalesce_long_term(today());
            b.bond.coalesce_long_term(today());
            b.drain_pro_rata(target);

            let sale = sale_dates()[sale_idx];
            for (sa, sb, label) in [(&a.equity, &b.equity, "equity"), (&a.bond, &b.bond, "bond")] {
                prop_assert_eq!(sa.value().to_bits(), sb.value().to_bits(), "{} value", label);
                prop_assert!(close(q_sum(sa), q_sum(sb)), "{} Q", label);
                prop_assert!(close(b_sum(sa), b_sum(sb)), "{} B", label);
                let (qa_lt, ba_lt, qa_st, ba_st) = bucket_sums(sa, sale);
                let (qb_lt, bb_lt, qb_st, bb_st) = bucket_sums(sb, sale);
                prop_assert!(close(qa_lt, qb_lt), "{} Q_lt", label);
                prop_assert!(close(ba_lt, bb_lt), "{} B_lt", label);
                prop_assert!(close(qa_st, qb_st), "{} Q_st", label);
                prop_assert!(close(ba_st, bb_st), "{} B_st", label);
            }
        }

        /// Design §6 test 2b — coalesce ∘ (realize + drain_lots) ≡
        /// (realize + drain_lots) ∘ coalesce: same realized buckets, and the
        /// post-drain ledgers agree on every functional read.
        #[test]
        fn coalesce_commutes_with_realize_and_drain_lots(
            lots in arb_ledger(),
            price in 0.5f64..1_000.0,
            frac in 0.0f64..1.2,
            sale_idx in 0usize..8,
        ) {
            let id = AccountId::new();
            let mut base = single_account_state_with_id(id, 0.0, 1.0);
            base.accounts.get_mut(&id).unwrap().equity = sleeve_at_price(lots, price);
            let sale = sale_dates()[sale_idx];
            let amount = frac * base.account(&id).unwrap().equity.value();

            // Arm A: realize + drain on the raw ledger, then coalesce.
            let mut a = base.clone();
            let r_a = realize_taxable_withdrawal(&a.account(&id).unwrap().equity, amount, sale);
            a.drain_lots(&id, &r_a.decrements);
            a.coalesce_long_term_lots(today());

            // Arm B: coalesce first (the prior turn's end), then realize + drain.
            let mut b = base.clone();
            b.coalesce_long_term_lots(today());
            let r_b = realize_taxable_withdrawal(&b.account(&id).unwrap().equity, amount, sale);
            b.drain_lots(&id, &r_b.decrements);

            for facet in [TaxFacet::RealizedLTCGUS, TaxFacet::RealizedSTCGUS, TaxFacet::RealizedGainCA] {
                prop_assert!(
                    close(facet_sum(&r_a, facet), facet_sum(&r_b, facet)),
                    "{:?}: {} vs {}", facet, facet_sum(&r_a, facet), facet_sum(&r_b, facet)
                );
            }
            let sa = &a.account(&id).unwrap().equity;
            let sb = &b.account(&id).unwrap().equity;
            prop_assert!(close(q_sum(sa), q_sum(sb)), "Q: {} vs {}", q_sum(sa), q_sum(sb));
            prop_assert!(close(b_sum(sa), b_sum(sb)), "B: {} vs {}", b_sum(sa), b_sum(sb));
            let (qa_lt, ba_lt, qa_st, ba_st) = bucket_sums(sa, sale);
            let (qb_lt, bb_lt, qb_st, bb_st) = bucket_sums(sb, sale);
            prop_assert!(close(qa_lt, qb_lt) && close(ba_lt, bb_lt), "LT bucket");
            prop_assert!(close(qa_st, qb_st) && close(ba_st, bb_st), "ST bucket");
        }

        /// Design §6 test 3 — idempotence (coalesce twice ≡ once, BITWISE)
        /// and purity (equal inputs ⇒ bitwise-equal outputs — the CRN /
        /// replay-determinism guarantee).
        #[test]
        fn coalesce_idempotent_and_pure(
            lots in arb_ledger(),
            price in 0.5f64..1_000.0,
        ) {
            let base = sleeve_at_price(lots, price);

            let mut once = base.clone();
            once.coalesce_long_term(today());
            let mut twice = once.clone();
            twice.coalesce_long_term(today());
            prop_assert_eq!(&once, &twice, "coalesce must be idempotent");

            let mut again = base.clone();
            again.coalesce_long_term(today());
            prop_assert_eq!(&once, &again, "coalesce must be a pure function of state");
        }

        /// Design §6 test 4 — once-LT-always-LT: after coalescing at t, every
        /// surviving lot that classifies long-term at t (the accumulator
        /// included — its `acquired_at` is the max over merged candidates)
        /// classifies long-term under `is_long_term` at EVERY t' ≥ t,
        /// including Feb-29 sale dates (the shared tax rule's fixed anniversary).
        #[test]
        fn once_long_term_always_long_term(
            lots in arb_ledger(),
            price in 0.5f64..1_000.0,
        ) {
            let mut s = sleeve_at_price(lots, price);
            s.coalesce_long_term(today());
            for lot in &s.lots {
                if is_long_term(lot.acquired_at, today()) {
                    for t in sale_dates() {
                        prop_assert!(
                            is_long_term(lot.acquired_at, t),
                            "lot acquired {:?} was LT at {:?} but not at {:?}",
                            lot.acquired_at, today(), t
                        );
                    }
                }
            }
        }
    }

    /// Design §6 test 5 — boundedness: 720 turn-end cycles of (mint one ST
    /// lot → coalesce) keep the ledger at a small constant (≤ ~13 ST lots
    /// aging toward the boundary + 1 LT accumulator). The
    /// regression-can't-return guard.
    #[test]
    fn lot_count_bounded_under_monthly_mints() {
        let mut s = sleeve_at_price(vec![mklot(100.0, 10.0, ymd(2020, 1, 1))], 50.0);
        for i in 0u32..720 {
            let date = ymd(2026 + (i / 12) as i32, (i % 12) + 1, 1);
            s.credit_minting_lot(
                100.0,
                date,
                AssetClass::Equity,
                "STOCKS",
                reference_cad_usd(),
            );
            s.coalesce_long_term(date);
            assert!(
                s.lots.len() <= 16,
                "ledger must stay bounded; {} lots at cycle {}",
                s.lots.len(),
                i
            );
        }
        assert!(s.value() > 0.0);
    }

    /// Merge shape: the accumulator sits at the FIRST candidate's slot with
    /// its id/symbol/asset_class, quantity = Σq, basis = Σ(q·b)/Σq,
    /// acquired_at = the YOUNGEST candidate date; ST lots and their order are
    /// untouched; zero-quantity husks are dropped.
    #[test]
    fn merge_shape_and_husk_drop() {
        let lt_a = mklot(10.0, 5.0, ymd(2020, 3, 1));
        let lt_b = mklot(30.0, 15.0, ymd(2029, 6, 14)); // youngest LT date
        let st = mklot(7.0, 2.0, ymd(2030, 1, 10));
        let husk = mklot(0.0, 9.0, ymd(2019, 1, 1));
        let first_id = lt_a.id;
        let st_id = st.id;
        let mut s = Sleeve::new(1_000.0, vec![husk, lt_a, st.clone(), lt_b]);
        s.coalesce_long_term(today());

        assert_eq!(s.lots.len(), 2, "{:?}", s.lots);
        let acc = &s.lots[0];
        assert_eq!(
            acc.id, first_id,
            "accumulator keeps the first candidate's id"
        );
        assert_eq!(acc.asset_class, AssetClass::Equity);
        assert!((acc.quantity - 40.0).abs() < 1e-12);
        // basis = (10·5 + 30·15) / 40 = 500/40 = 12.5 (equal-init: same in
        // both jurisdictions, ADR 0096).
        assert!((acc.basis.us_per_unit - 12.5).abs() < 1e-12);
        assert!((acc.basis.ca_per_unit - 12.5).abs() < 1e-12);
        assert_eq!(acc.acquired_at, ymd(2029, 6, 14), "youngest merged date");
        assert_eq!(s.lots[1].id, st_id, "ST lot untouched");
        assert!((s.lots[1].quantity - st.quantity).abs() < 1e-12);
        assert_eq!(s.value(), 1_000.0, "value untouched");
    }

    /// Fewer than two candidates: no merge (the single LT lot keeps its exact
    /// quantity/basis bits) — but husks are still dropped.
    #[test]
    fn no_merge_below_two_candidates() {
        let lt = mklot(10.0, 5.0, ymd(2020, 3, 1));
        let st = mklot(7.0, 2.0, ymd(2030, 1, 10));
        let husk = mklot(0.0, 9.0, ymd(2019, 1, 1));
        let mut s = Sleeve::new(500.0, vec![husk, lt.clone(), st.clone()]);
        s.coalesce_long_term(today());
        assert_eq!(s.lots, vec![lt, st]);
    }

    #[test]
    fn anniversary_lot_stays_separate_until_long_term() {
        let old = mklot(10.0, 5.0, ymd(2020, 3, 1));
        let anniversary = mklot(20.0, 5.0, ymd(2029, 6, 15));
        let mut sleeve = Sleeve::new(300.0, vec![old.clone(), anniversary.clone()]);
        sleeve.coalesce_long_term(today());
        assert_eq!(sleeve.lots, vec![old, anniversary]);
        let sale = realize_taxable_withdrawal(&sleeve, 300.0, today());
        assert!(sale.income.iter().any(|line| {
            line.facet == TaxFacet::RealizedSTCGUS && (line.amount - 100.0).abs() < 1e-9
        }));
        sleeve.coalesce_long_term(ymd(2030, 6, 16));
        assert_eq!(sleeve.lots.len(), 1);
        assert_eq!(sleeve.lots[0].quantity, 30.0);
    }

    /// On Feb 29, a prior Feb-28 acquisition has passed its anniversary.
    /// Its accumulator stays long-term at all later sale dates.
    #[test]
    fn feb_29_merge_date_clamps_safely() {
        let leap_today = ymd(2032, 2, 29);
        let a = mklot(1.0, 1.0, ymd(2031, 2, 27));
        let b = mklot(2.0, 2.0, ymd(2031, 2, 28)); // day after anniversary — LT
        let st = mklot(3.0, 3.0, ymd(2031, 3, 1)); // one day past — ST
        let mut s = Sleeve::new(600.0, vec![a, b, st]);
        s.coalesce_long_term(leap_today);
        assert_eq!(s.lots.len(), 2);
        assert_eq!(s.lots[0].acquired_at, ymd(2031, 2, 28));
        assert!(is_long_term(s.lots[0].acquired_at, leap_today));
        for t in [
            ymd(2032, 3, 1),
            ymd(2033, 2, 28),
            ymd(2036, 2, 29),
            ymd(2090, 1, 1),
        ] {
            assert!(is_long_term(s.lots[0].acquired_at, t));
        }
        assert!(!is_long_term(s.lots[1].acquired_at, leap_today));
    }

    // ============ Foreign-dividend emission (ADR 0098 inc3) ==================

    /// A single-account ($1M, 60% equity) state with a $1M cash buffer
    /// installed — the ADR 0087 tax-aware shape the foreign-dividend path runs
    /// under. Equity base = $600k, buffer starts empty.
    fn state_with_buffer() -> (PortfolioState, AccountId, AccountId) {
        let mut p = single_account_state(1_000_000.0, 0.6);
        let market_id = *p.account_ids().next().unwrap();
        p.install_cash_buffer(1_000_000.0, CurrencyFacet::Usd);
        let buffer_id = p.cash_buffer().unwrap().account_id;
        (p, market_id, buffer_id)
    }

    #[test]
    fn dividend_equity_base_excludes_the_buffer() {
        let (p, market, _buffer) = state_with_buffer();
        // The base is exactly the market account's equity sleeve; the empty
        // buffer contributes nothing (≈ 60% of $1M, modulo the f32 fraction).
        assert_eq!(
            p.dividend_equity_base(),
            p.account(&market).unwrap().equity.value()
        );
        assert!((p.dividend_equity_base() - 600_000.0).abs() < 1.0);
    }

    /// Wealth-conservation (ADR 0098 §4, the no-double-count invariant): with
    /// ALL taxes zero — domestic brackets AND foreign withholding — the
    /// dividend is pure reshuffling. GROSS leaves the equity holding, GROSS
    /// arrives as cash in the buffer, total wealth is unchanged.
    #[test]
    fn zero_withholding_conserves_total_wealth() {
        let (mut p, market, buffer) = state_with_buffer();
        let before = p.total_balance();
        let base = p.dividend_equity_base();
        let gross = 0.01 * base; // a 1%-of-equity dividend
        p.apply_foreign_dividend(gross, 0.0, Date::from_ymd(2026, 1, 1).unwrap());
        // Total wealth unchanged (the dividend moved equity → cash, net zero).
        assert!(
            (p.total_balance() - before).abs() < 1e-6,
            "wealth must be conserved when withholding is zero: {} vs {}",
            p.total_balance(),
            before
        );
        // The equity holding lost exactly the GROSS dividend...
        assert!((p.account(&market).unwrap().equity.value() - (base - gross)).abs() < 1e-6);
        // ...and the buffer received exactly the GROSS (net == gross when wht 0).
        assert!((p.account(&buffer).unwrap().balance() - gross).abs() < 1e-6);
    }

    /// Accounting balance (ADR 0098 §4): the holding loses GROSS, the buffer
    /// receives NET (gross − withholding), the withholding leaves the system.
    /// The three figures sum: gross = net + withholding, and wealth falls by
    /// exactly the withholding paid at source.
    #[test]
    fn withholding_leaves_the_system_and_the_three_figures_sum() {
        let (mut p, market, buffer) = state_with_buffer();
        let before = p.total_balance();
        let base = p.dividend_equity_base();
        let gross = 0.01 * base;
        let withholding = 0.15 * gross; // 15% on the foreign slice
        let net = gross - withholding;
        p.apply_foreign_dividend(gross, withholding, Date::from_ymd(2026, 1, 1).unwrap());
        // Holding loses the full GROSS.
        assert!((p.account(&market).unwrap().equity.value() - (base - gross)).abs() < 1e-6);
        // Buffer receives the NET.
        assert!((p.account(&buffer).unwrap().balance() - net).abs() < 1e-6);
        // Wealth falls by exactly the withholding (the one true friction).
        assert!(
            (p.total_balance() - (before - withholding)).abs() < 1e-6,
            "wealth must fall by exactly the withholding"
        );
        // gross = net + withholding (no value created or lost in the split).
        assert!((gross - (net + withholding)).abs() < 1e-9);
    }

    /// A zero (or no-equity) emission is a strict no-op — the byte-identical
    /// guard for the tax-off / pre-tax path, where the runner passes nothing.
    #[test]
    fn zero_gross_is_a_strict_no_op() {
        let (mut p, _market, _buffer) = state_with_buffer();
        let snapshot = p.clone();
        p.apply_foreign_dividend(0.0, 0.0, Date::from_ymd(2026, 1, 1).unwrap());
        assert_eq!(p, snapshot, "zero gross must not perturb any account");
    }

    /// Without a buffer the NET cash reconciles into the (sole) market account,
    /// so wealth still falls by exactly the withholding — the buffer-absent
    /// fallback path of the income routing.
    #[test]
    fn no_buffer_credits_the_market_account_and_still_conserves_modulo_withholding() {
        let mut p = single_account_state(1_000_000.0, 0.6);
        let before = p.total_balance();
        p.apply_foreign_dividend(6_000.0, 900.0, Date::from_ymd(2026, 1, 1).unwrap());
        assert!((p.total_balance() - (before - 900.0)).abs() < 1e-6);
    }
}
