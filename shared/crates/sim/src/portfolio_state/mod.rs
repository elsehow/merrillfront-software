//! `PortfolioState` — the live per-account holdings: a map of
//! [`RuntimeAccount`]s keyed by [`AccountId`], each with an equity and a bond
//! sleeve of lots. Construction at the opening is via
//! [`PortfolioState::from_holdings`], projecting from the canonical
//! [`portfolio::Holdings`] snapshot.
//!
//! `self.balance` and `self.stock_fraction` are cached aggregates over the
//! accounts, kept in sync with [`Self::accounts`] by every mutator.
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
//! Runtime form uses f64 + f32 + f64 lot quantities (hot-path carve-out;
//! Decimal-roundtripped at the boundaries).

use domain::account_type::AccountType;
use domain::asset_class::AssetClass;
use domain::currency::{CAD, Currency, CurrencyFacet, ExchangeRate, USD, convert};
use domain::id::{AccountId, LotId};
use domain::symbol::Symbol;
use domain::time::Date;
use portfolio::{Account, AccountHoldings, Holdings, LotBasis};
use rust_decimal::prelude::ToPrimitive;
use std::collections::BTreeMap;

pub mod cad_cash;
pub mod cash;
mod currency_cash;
mod fund_history;
pub(crate) mod funding;
mod investment_income;
pub mod purchases;
mod quotes;
mod sleeve;
pub use sleeve::Sleeve;
pub(crate) mod proved;
pub(crate) use proved::ProvedStats;
pub(crate) mod wash_sale;
use wash_sale::ReplacementJournal;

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
/// that mutations keep the cache in sync.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct PortfolioState {
    /// Cached total balance across all accounts, kept in sync with
    /// [`Self::accounts`] by every mutator.
    pub(crate) balance: f64,
    /// Cached wealth-weighted total-portfolio stock fraction (0..1).
    pub(crate) stock_fraction: f32,
    /// Per-account live state, built by [`Self::from_holdings`].
    accounts: BTreeMap<AccountId, RuntimeAccount>,
    /// Realized CAD→USD path rate used to value `CurrencyFacet::Cad` accounts
    /// in the USD numéraire (ADR 0068 §2). `None` ⇒ parity (1 CAD = 1 USD) —
    /// the pre-ADR behavior, so an all-`Usd` portfolio (every golden) sums
    /// byte-identically regardless of this field. Mirrors
    /// [`cashflow::CashflowView`]'s `cad_to_usd: Option<ExchangeRate<CAD, USD>>`:
    /// when `Some`, it is the path-realized CAD→USD multiplier derived from
    /// `SYNTH_CADUSD` (`cad_to_usd_rate_from_level`, i.e. `1 / cad_usd_level`).
    /// The aggregate cache ([`Self::balance`]) is recomputed in this numéraire,
    /// so [`Self::total_balance`] reads it back already converted. The rate is
    /// set via [`Self::set_cad_to_usd`] when a CAD account exists; USD-only
    /// households never set it.
    cad_to_usd: Option<ExchangeRate<CAD, USD>>,
    tax_fx_pinned: bool,
    /// Whole funds and credited contracts already include their own complete
    /// return. Exclude generic dividends/residuals and preserve their internal
    /// allocation on withdrawal. Installed before the native cashflow fold.
    independent_market_accounts: std::collections::BTreeSet<AccountId>,
    basis_price_level: crate::inflation::AccountingPriceLevel,
    /// Cash buffer sleeve. `None` ⇒ no buffer is held. `Some` ⇒
    /// [`Self::accounts`] holds a `Cash` account (`account_id`) of bound
    /// currency custody preserving its owner and historical cost. Installed by
    /// [`Self::install_bound_cash_reserve`].
    cash_buffer: Option<CashBufferState>,
    /// Per-lot losses and consumed acquisition quantities. Still gated pending
    /// complete household history, property identity and tax-basis treatment.
    replacement_journal: ReplacementJournal,
    usd_cash_book: Option<tax::ca::currency::usd_cash::Book>,
    cad_cash_book: Option<cad_cash::InvestmentCash>,
    funding_policy: funding::FundingPolicy,
    /// The proved books, when a runner asks for them, and the census of the
    /// path's lots: measurement only (`proved`). Nothing reads them back.
    proved: proved::Beside,
}

/// Cash reserve policy and refill destination. Native household coverage counts
/// existing eligible currency accounts without moving their custody. The legacy
/// policy uses only its designated sleeve. `None` means no reserve policy.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct CashBufferState {
    /// The refill destination in [`PortfolioState::accounts`].
    pub(crate) account_id: AccountId,
    /// Buffer target in USD numéraire (resolved by the caller from `N months ×
    /// monthly essential spend`, the blunt static form of ADR 0087).
    pub(crate) target: f64,
    /// Target and refill currency, always USD on the native route. Existing
    /// CAD cash can satisfy household coverage at the current shared FX.
    pub(crate) currency: CurrencyFacet,
    #[serde(default)]
    pub(crate) coverage: CashReserveCoverage,
}

/// Which existing balances satisfy a reserve; this never transfers custody.
#[derive(Debug, Default, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CashReserveCoverage {
    #[default]
    DesignatedAccount,
    EligibleHouseholdCash,
}

impl Sleeve {
    /// Weighted units backing this sleeve's current common price scale.
    /// Security-specific returns change price weights, never share counts.
    pub(crate) fn pricing_units(&self) -> f64 {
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
    /// numéraire) unless the account is opened in CAD. A `Cad` account's [`Self::balance`] is its market value in CAD;
    /// [`Self::balance_in_numeraire`] converts it to USD at the realized rate.
    pub currency: CurrencyFacet,
    /// Tax-treatment category of this account, projected from
    /// `portfolio::Account::account_type` (via `AccountProjection`). Drives
    /// the per-account-type realization dispatch in
    /// [`crate::realization`] when a withdrawal is materialized.
    /// Test constructors that carry no account structure use
    /// [`AccountType::Taxable`].
    pub(crate) account_type: AccountType,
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
    /// until a §1014 step-up or FX/PFIC write diverges them.
    pub basis: LotBasis<f64>,
    /// Tax holding-period start used by the shared gain classifier.
    pub acquired_at: Date,
    /// Actual purchase date, when known; never substitute the tax holding date.
    pub purchased_at: Option<Date>,
    /// Asset class of this lot's sleeve (ADR 0043). Classified at the
    /// seeding boundary from the lot's symbol; defaults to Equity.
    pub asset_class: AssetClass,
}

impl PortfolioState {
    /// Give this path proved books of its own, holding its lots as they open,
    /// each account with the owners the replacement journal binds (`proved`).
    /// `realize`: a sale's gains become the books'; otherwise the books only
    /// watch.
    pub(crate) fn open_proved_books(&mut self, realize: bool) {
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
    pub(crate) fn opened_from_custody(&self) -> bool {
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
    /// Current rate for acquisition/disposition; same reference as tax when
    /// no market FX leg is present.
    pub(crate) fn tax_cad_to_usd(&self) -> f64 {
        if self.tax_fx_pinned {
            return reference_cad_usd();
        }
        self.cad_to_usd
            .map(|rate| rate.rate().to_f64().unwrap())
            .unwrap_or_else(reference_cad_usd)
    }

    /// Pin acquisition and disposition FX for the spending-only diagnostic.
    pub(crate) fn set_tax_fx_pinned(&mut self, pinned: bool) {
        self.tax_fx_pinned = pinned;
    }

    pub(crate) fn set_cad_to_usd(&mut self, rate: Option<ExchangeRate<CAD, USD>>) {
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
    pub(crate) fn cad_to_usd(&self) -> Option<ExchangeRate<CAD, USD>> {
        self.cad_to_usd
    }

    /// Sole canonical sim-start production constructor — projects from a
    /// [`Holdings`] snapshot. Sim start:
    /// `Holdings = project(log, HoldingsProjection)` then
    /// `PortfolioState::from_holdings(&h)`.
    pub fn from_holdings(h: &Holdings) -> Self {
        Self::from_holdings_with_accounts(h, &BTreeMap::new())
    }

    /// Like [`Self::from_holdings`] but threads per-account structural state
    /// (from [`portfolio::AccountProjection`]) so each [`RuntimeAccount`]
    /// carries its real [`AccountType`]. This is the realization-aware
    /// sim-start path: the runner projects both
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
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            cash_buffer: None,
            replacement_journal: ReplacementJournal::with_owners(
                accounts_map
                    .iter()
                    .map(|(id, account)| (*id, account.tax_attribution.clone())),
            ),
            usd_cash_book: None,
            cad_cash_book: None,
            funding_policy: Default::default(),
            proved: Default::default(),
        }
    }

    /// Cached aggregate balance across all accounts. Equivalent to
    /// `self.balance`, exposed as a method so new code can move off
    /// direct field access without changing semantics.
    pub fn total_balance(&self) -> f64 {
        self.balance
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
    pub(crate) fn bind_fund_routes(&mut self, routes: &crate::account_market::FundRoutes) {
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

    pub fn account_ids(&self) -> impl Iterator<Item = &AccountId> {
        self.accounts.keys()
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
    pub(crate) fn balance_in_numeraire(&self, rate: Option<ExchangeRate<CAD, USD>>) -> f64 {
        match (self.currency, rate) {
            (CurrencyFacet::Cad, Some(rate)) => {
                let cad = Currency::<CAD>::from_f64(self.balance());
                convert(cad, rate).to_f64_lossy()
            }
            _ => self.balance(),
        }
    }
    /// Emergent equity fraction (ADR 0043); 0.0 when the account is empty.
    pub(crate) fn stock_fraction(&self) -> f32 {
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

    // `reseed_sleeves` (overwrite both sleeves with fresh basis==value lots)
    // is GONE: on an account holding appreciated lots it was a full
    // basis step-up — the artifact class. Every caller migrated to the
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
        // Task 2: `InsuranceCashValue` accounts are
        // NON-MARKET — their balance is driven solely by the life-insurance
        // premium credits / declared accumulation, never by the market sleeve
        // returns. Skip growth here.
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
    pub(crate) fn single_account_state(balance: f64, stock_fraction: f32) -> PortfolioState {
        single_account_state_with_id(AccountId::new(), balance, stock_fraction)
    }

    /// Like [`single_account_state`] but the caller picks the
    /// [`AccountId`] (useful when a test needs to round-trip through
    /// `PortfolioState::account(&id)`).
    pub(crate) fn single_account_state_with_id(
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
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            cash_buffer: None,
            replacement_journal: ReplacementJournal::default(),
            usd_cash_book: None,
            cad_cash_book: None,
            funding_policy: Default::default(),
            proved: Default::default(),
        }
    }
}

#[cfg(test)]
pub(crate) fn acquired_basis(price_usd: f64, cad_to_usd: f64) -> LotBasis<f64> {
    LotBasis {
        us_per_unit: price_usd,
        ca_per_unit: price_usd / cad_to_usd,
    }
}

#[cfg(test)]
impl PortfolioState {
    /// A single taxable account holding `balance` at `stock_fraction` equities,
    /// for test fixtures.
    pub(crate) fn new(balance: f64, stock_fraction: f32) -> Self {
        let mut accounts = BTreeMap::new();
        // No account structure to draw from, so default to Taxable. The
        // opening uses `from_holdings_with_accounts`, which carries real types.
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
            independent_market_accounts: Default::default(),
            basis_price_level: Default::default(),
            cash_buffer: None,
            replacement_journal: ReplacementJournal::default(),
            usd_cash_book: None,
            cad_cash_book: None,
            funding_policy: Default::default(),
            proved: Default::default(),
        }
    }
}

#[cfg(test)]
impl RuntimeAccount {
    /// Test seed: split `balance` into Equity/Bond sleeves at
    /// `stock_fraction`, each with one synthetic lot (basis == value, so
    /// zero embedded gain — matches the prior scalar shim's behavior).
    pub(crate) fn from_scalar(
        balance: f64,
        stock_fraction: f32,
        account_type: AccountType,
    ) -> Self {
        let (equity, bond) = Self::synth_sleeves(balance, stock_fraction, account_type);
        Self {
            equity,
            bond,
            currency: CurrencyFacet::Usd,
            account_type,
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

    // ---- ADR 0075: exogenous debits/credits preserve lot state ----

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
            purchase_policy: None,
            cash_growth: Default::default(),
            lot_selection: Default::default(),
        };
        assert_eq!(empty.stock_fraction(), 0.0);
        let _ = AssetClass::Equity; // ensure import is exercised
    }
}
