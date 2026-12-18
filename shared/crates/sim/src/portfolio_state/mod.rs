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
pub(crate) mod archive;
mod bound;
pub mod cad_cash;
pub mod cash;
pub(crate) mod consumption;
mod currency_cash;
mod fund_history;
pub(crate) mod funding;
mod hedge_bucket;
pub(crate) mod investment_income;
mod ownership;
pub mod purchases;
mod quotes;
mod sleeve;
pub(crate) use quotes::PricingUnits;
pub use sleeve::Sleeve;
mod premiums;
pub(crate) mod proved;
pub(crate) use proved::ProvedStats;
mod tax_arrears;
pub(crate) mod wash_sale;
use wash_sale::ReplacementJournal;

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
}

impl PortfolioState {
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

    /// Look up one [`RuntimeAccount`] by id.
    pub fn account(&self, id: &AccountId) -> Option<&RuntimeAccount> {
        self.accounts.get(id)
    }

    /// Iterate `(AccountId, RuntimeAccount)` pairs in `AccountId` order.
    pub fn accounts(&self) -> impl Iterator<Item = (&AccountId, &RuntimeAccount)> {
        self.accounts.iter()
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
        self.grow_account_markets(stocks, bonds, inflation, annual_credits);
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
        self.independent_market_accounts = annual_credits.keys().copied().collect();
        self.bind_fund_routes(&crate::account_market::FundRoutes::new(
            annual_credits.keys().copied(),
            std::iter::empty(),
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
                account.grow_sleeves(stocks, bonds);
            }
        }
        self.recompute_aggregate_cache();
    }

    /// The runner-owned cash buffer handle, if a buffer is installed (ADR 0087).
    pub fn cash_buffer(&self) -> Option<CashBufferState> {
        self.cash_buffer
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

    /// A non-parity realized CAD→USD rate (0.80 = SYNTH_CADUSD level 1.25) for
    /// the ADR 0068 numéraire-conversion tests.
    fn cad_usd_080() -> ExchangeRate<CAD, USD> {
        ExchangeRate::new(Decimal::new(8, 1), Timestamp::from_date(date()))
    }

    proptest::proptest! {}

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

    // ---- Housing net-worth position (ADR 0074 Decision 3, inc3 Step B) -------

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
    fn account_accessor_returns_runtime_account() {
        let id = AccountId::new();
        let p = single_account_state_with_id(id, 50_000.0, 0.4);
        let acct = p.account(&id).expect("account present");
        assert_eq!(acct.balance(), 50_000.0);
        assert!((acct.stock_fraction() - 0.4).abs() < 1e-6);
        // Unknown id returns None.
        assert!(p.account(&AccountId::new()).is_none());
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
