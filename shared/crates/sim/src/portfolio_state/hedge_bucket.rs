//! Overlay-managed bucket-sleeve facade on [`PortfolioState`] (ADR 0068
//! §3/§4, sa3m — built for the since-retired CAD-essential FX hedge, ADR 0087
//! phase 2, whose bucket mechanics live on): a FIXED, overlay-managed `Cash`
//! bucket account that is resized, replenished, first-drawn, and
//! detached/reattached around the base fold. Consumed by the flex-defense
//! sleeve overlay (`strategy::flex_sleeve`, kptq3a) and the overlay-aware
//! funding/deposit pickers (`strategy::funding`); core per-account state and
//! sleeve mechanics live in the parent module.

use domain::account_type::AccountType;
use domain::asset_class::AssetClass;
use domain::currency::CurrencyFacet;
use domain::id::{AccountId, LotId};
use domain::symbol::Symbol;
use domain::time::Date;
use rust_decimal::prelude::ToPrimitive;

use super::{LotBasis, PortfolioState, RuntimeAccount, RuntimeLot, Sleeve};

/// Outcome of one [`PortfolioState::draw_essential_from_hedge_bucket`] call
/// (sa3m, ADR 0068 §3). All amounts are this-turn quantities; the default is the
/// no-op (nothing drawn).
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct EssentialFirstDraw {
    /// The CAD essential the bucket COVERED this turn (native CAD). For the CAD
    /// arm == `bucket_native_debited`; for the USD arm == `bucket_native_debited
    /// / rate` (the CAD the USD draw bought at the draw rate). The portion of the
    /// essential the bucket did NOT cover (`essential_cad_due − this`) falls
    /// through to USD assets via the base withdrawal.
    pub essential_cad_covered: f64,
    /// The amount debited from the bucket in ITS OWN currency (CAD for the CAD
    /// arm, USD for the USD control arm).
    pub bucket_native_debited: f64,
    /// The USD value released back to the investable portfolio: the USD the base
    /// fold drew for the essential that the bucket instead funded. For the CAD arm
    /// `= covered_cad · rate`; for the USD arm `= drawn_usd` (the USD the bucket
    /// spent). The overlay fold credits this back to the USD funding account so
    /// the bucket — not USD assets — paid the covered essential.
    pub usd_value_released: f64,
}

impl PortfolioState {
    /// Resize the FX-hedge CAD-cash bucket (ADR 0068 §3/§4, sa3m) to hold
    /// `target_cad` CANADIAN dollars, funding (or releasing) the difference as a
    /// USD→CAD currency swap against `funding_account` at the realized CAD→USD
    /// `rate` currently set on this state ([`Self::set_cad_to_usd`]).
    ///
    /// The bucket is a FIXED CAD-cash sleeve (`AccountType::Cash`,
    /// `CurrencyFacet::Cad`) under the caller-supplied `bucket_id` (the hedge
    /// overlay mints one stable id per path). It is held entirely in the BOND
    /// sleeve (cash is bond-like; stock_fraction 0) and is EXCLUDED from the
    /// rebalancer's equity/bond reconciliation (see the runner's §4 skip), so the
    /// Merton stock-fraction target never moves it.
    ///
    /// Mechanics (a pure within-portfolio swap — no realization here; the caller
    /// emits the funding sale's taxable realization separately via the pre-fold
    /// `Trade` seam):
    /// - **Top-up** (`target_cad > current`): mint the bucket (if absent),
    ///   credit it `Δcad` CAD, and debit `funding_account` the USD cost
    ///   `Δcad · rate` (USD→CAD at the realized rate — ADR 0068 §3). Funds beyond
    ///   the safe budget therefore reduce investable USD wealth; within it they
    ///   swap USD-bond → CAD-cash (cost endogenous to γ, ADR 0068 §4).
    /// - **Release** (`target_cad < current`): debit the bucket `Δcad` CAD and
    ///   credit `funding_account` the USD value `Δcad · rate` (CAD→USD).
    ///
    /// The bucket's `balance()` is its CAD market value; its USD-numéraire
    /// contribution to [`Self::total_balance`] is `balance() · rate` (handled by
    /// [`RuntimeAccount::balance_in_numeraire`]). Recomputes the aggregate cache.
    ///
    /// **Byte-identity / no-op cases:** `rate == None` (parity) or
    /// `funding_account` absent ⇒ no swap (returns early). `target_cad <= 0` with
    /// no existing bucket ⇒ no bucket created. So a USD-only household / a hedge
    /// with `N == 0` never touches the portfolio.
    pub fn resize_cad_cash_bucket(
        &mut self,
        bucket_id: AccountId,
        funding_account: AccountId,
        target_cad: f64,
        at: Date,
    ) {
        self.require_unpooled("resize_cad_cash_bucket");
        let cad_to_usd = self.tax_cad_to_usd();
        // A swap needs a realized FX rate; at parity there is no FX to hedge and
        // converting at 1.0 would silently double-count CAD as USD. The runner
        // only sets a rate when a `SYNTH_CADUSD` leg exists, which is exactly when
        // the hedge has anything to defend.
        let Some(rate) = self.cad_to_usd else {
            return;
        };
        let rate_f64 = rate.rate().to_f64().unwrap_or(0.0);
        if rate_f64 <= 0.0 {
            return;
        }
        let target_cad = target_cad.max(0.0);
        let current_cad = self
            .accounts
            .get(&bucket_id)
            .map(|a| a.balance())
            .unwrap_or(0.0);
        let delta_cad = target_cad - current_cad;
        // Nothing to move (and no bucket to create).
        if delta_cad.abs() <= f64::EPSILON && self.accounts.contains_key(&bucket_id) {
            return;
        }
        if delta_cad.abs() <= f64::EPSILON && target_cad <= 0.0 {
            return;
        }
        let delta_usd = delta_cad * rate_f64;

        // Move the USD leg against the funding account FIRST (debit on top-up,
        // credit on release). Floored at zero — an over-large top-up can't drive
        // the funding account negative; the bucket is sized to whatever USD was
        // actually available (the honest "the portfolio couldn't fully fund the
        // target this turn" outcome).
        //
        // Lot state survives the swap (3m8gmf, ADR 0075): a top-up drains the
        // funding account price-preservingly (values AND lot quantities scale
        // together — per-share basis and the embedded-gain ratio unchanged); a
        // release credits fresh basis==value lots at the account's current
        // allocation. Pre-3m8gmf both directions `reseed_sleeves`-ed the whole
        // account — a full basis step-up on every resize.
        let funded_usd = if let Some(funding) = self.accounts.get_mut(&funding_account) {
            let before = funding.balance();
            let after = (before - delta_usd).max(0.0);
            if after < before {
                funding.drain_pro_rata(after);
            } else if after > before {
                let credit = after - before;
                let sf = funding.stock_fraction() as f64;
                let eq_amt = credit * sf;
                funding.equity.credit_minting_lot(
                    eq_amt,
                    at,
                    AssetClass::Equity,
                    "SYNTH_STOCKS",
                    cad_to_usd,
                );
                funding.bond.credit_minting_lot(
                    credit - eq_amt,
                    at,
                    AssetClass::Bond,
                    "SYNTH_BONDS",
                    cad_to_usd,
                );
            }
            // The USD actually moved (may be < delta_usd if the account ran dry).
            before - after
        } else {
            // Unknown funding account ⇒ no swap (keeps the method total).
            return;
        };
        // The CAD actually swapped is the funded USD reconverted at the same rate
        // (so the swap is value-neutral in USD even when the funding account is
        // partially dry). On a release, `funded_usd` is negative, so this credits
        // CAD back symmetrically.
        let new_cad = (current_cad + funded_usd / rate_f64).max(0.0);

        match self.accounts.get_mut(&bucket_id) {
            Some(bucket) => bucket.set_cad_cash(new_cad),
            None if new_cad > 0.0 => {
                self.accounts
                    .insert(bucket_id, RuntimeAccount::cad_cash(new_cad));
            }
            None => {}
        }
        self.recompute_aggregate_cache();
    }

    /// Credit the FX-hedge CAD-cash bucket (ADR 0068 §3, sa3m) by converting
    /// `usd_in` US dollars into CAD at the realized CAD→USD `rate`
    /// ([`Self::set_cad_to_usd`]) and adding it to the bucket under `bucket_id`
    /// (minting the bucket if absent). This is the **CAD-in leg only** of the
    /// yearly replenishment: the matching USD-out leg (the funding sale that
    /// realizes US/CA gains + debits the USD sleeve) is emitted SEPARATELY by the
    /// hedge overlay as a pre-fold `Action::Trade` `Sell` and applied by the
    /// runner's `apply_pre_fold_trades` BEFORE the fold — so this method must NOT
    /// debit any USD account (that would double-count the funding). The split
    /// mirrors the annuity premium (USD-out via the pre-fold sale; the CAD payout
    /// registered separately) and routes the FX leg through the tax-aware
    /// sequencer at the contemporary realized rate (ADR 0068 §3).
    ///
    /// No-op when `rate == None` (parity — nothing to hedge) or `usd_in <= 0`.
    /// Recomputes the aggregate cache.
    ///
    /// `bucket_currency` selects the arm (sa3m Part B): [`CurrencyFacet::Cad`]
    /// converts `usd_in` to CAD at the realized rate and holds it as a CAD bucket
    /// (the hedge arm); [`CurrencyFacet::Usd`] holds `usd_in` directly as a USD
    /// bucket (the control arm — the funding sale's USD proceeds stay USD, so the
    /// bucket carries FX exposure until the draw).
    pub fn credit_cad_cash_bucket(
        &mut self,
        bucket_id: AccountId,
        usd_in: f64,
        bucket_currency: CurrencyFacet,
    ) {
        if usd_in <= 0.0 {
            return;
        }
        self.require_unbound_currency_cash("credit_cad_cash_bucket");
        let native_in = match bucket_currency {
            CurrencyFacet::Cad => {
                let Some(rate) = self.cad_to_usd else {
                    return;
                };
                let rate_f64 = rate.rate().to_f64().unwrap_or(0.0);
                if rate_f64 <= 0.0 {
                    return;
                }
                usd_in / rate_f64
            }
            // USD control arm: hold the funding-sale proceeds directly as USD (no
            // conversion — the FX exposure is realized at draw, not at fill).
            CurrencyFacet::Usd => usd_in,
        };
        let new_native = self
            .accounts
            .get(&bucket_id)
            .map(|a| a.balance())
            .unwrap_or(0.0)
            + native_in;
        match self.accounts.get_mut(&bucket_id) {
            Some(bucket) => bucket.set_cad_cash(new_native),
            None => {
                self.accounts.insert(
                    bucket_id,
                    RuntimeAccount::hedge_cash(new_native, bucket_currency),
                );
            }
        }
        self.recompute_aggregate_cache();
    }

    /// The CAD market value of the FX-hedge bucket under `bucket_id`, or `0.0` if
    /// absent. Read by the hedge overlay's tests / replenishment sizing.
    pub fn cad_cash_bucket_balance(&self, bucket_id: &AccountId) -> f64 {
        self.accounts
            .get(bucket_id)
            .filter(|a| a.account_type == AccountType::Cash && a.currency == CurrencyFacet::Cad)
            .map(|a| a.balance())
            .unwrap_or(0.0)
    }

    /// The market value of the FX-hedge bucket under `bucket_id` in ITS OWN
    /// currency (CAD for the CAD arm, USD for the USD control arm), or `0.0` if
    /// absent. Currency-agnostic generalization of [`Self::cad_cash_bucket_balance`]
    /// (sa3m §3 first-draw — Part B's USD control arm holds the bucket in USD).
    pub fn hedge_bucket_native_balance(&self, bucket_id: &AccountId) -> f64 {
        self.accounts
            .get(bucket_id)
            .filter(|a| a.account_type == AccountType::Cash)
            .map(|a| a.balance())
            .unwrap_or(0.0)
    }

    /// §3 CAD→CAD essential FIRST-DRAW (sa3m, ADR 0068 §3). Pays this turn's CAD
    /// essential need from the FX-hedge bucket FIRST, BEFORE any USD asset is
    /// tapped — the core of the hedge: a CAD bucket pays CAD→CAD with NO FX
    /// conversion, so its CAD purchasing power is defended against the draw-month
    /// rate; a USD control bucket converts USD→CAD at the draw-month rate (FX
    /// exposure at draw). Returns the [`EssentialFirstDraw`] outcome the overlay's
    /// fold uses to keep the rest of the portfolio consistent.
    ///
    /// `essential_cad_due` is the NATIVE-CAD essential to fund this turn (the
    /// amount the bucket defends). `bucket_currency` selects the arm:
    ///
    /// - [`CurrencyFacet::Cad`] (CAD arm): `drawn_cad = min(essential_cad_due,
    ///   bucket_cad_balance)`. The bucket is debited `drawn_cad` in NATIVE CAD (no
    ///   FX). The hedge covers `drawn_cad` CAD of the essential at zero conversion
    ///   spread, so its CAD purchasing power is preserved across the path.
    /// - [`CurrencyFacet::Usd`] (USD control arm): the bucket holds USD, so it must
    ///   convert USD→CAD at the DRAW-month realized `rate` to cover a CAD essential.
    ///   `need_usd = essential_cad_due · rate`; `drawn_usd = min(need_usd,
    ///   bucket_usd_balance)`; the CAD it actually covers is `drawn_usd / rate`. On
    ///   an adverse-FX path (CAD appreciated since the bucket was filled) the same
    ///   USD covers FEWER CAD, so the USD arm covers LESS of the essential than the
    ///   CAD arm — the isolated FX cost the currency match avoids.
    ///
    /// **No-op / byte-identity cases:** absent bucket, `essential_cad_due <= 0`,
    /// `rate == None` (parity — nothing to hedge), or a degenerate `rate`. So an
    /// `N == 0` hedge (no bucket) / a USD-only household never touches the
    /// portfolio. Recomputes the aggregate cache when the bucket moved.
    ///
    /// This method ONLY debits the bucket — it does NOT credit the USD portfolio
    /// (that is the overlay fold's concern: it nets the bucket-funded essential
    /// against what the base fold drew from USD — the credit-back bound pattern
    /// the flex-defense sleeve's `post_base_fold` carries forward from the
    /// retired FX-hedge overlay, ADR 0087 phase 2).
    pub fn draw_essential_from_hedge_bucket(
        &mut self,
        bucket_id: AccountId,
        essential_cad_due: f64,
        bucket_currency: CurrencyFacet,
    ) -> EssentialFirstDraw {
        let outcome =
            self.preview_essential_from_hedge_bucket(bucket_id, essential_cad_due, bucket_currency);
        if outcome.bucket_native_debited <= 0.0 {
            return EssentialFirstDraw::default();
        }
        self.require_unbound_currency_cash("draw_essential_from_hedge_bucket");
        // Apply: debit the bucket in its native currency.
        if let Some(bucket) = self.accounts.get_mut(&bucket_id) {
            let new_native = (bucket.balance() - outcome.bucket_native_debited).max(0.0);
            bucket.set_cad_cash(new_native);
        }
        self.recompute_aggregate_cache();
        outcome
    }

    /// PURE preview of [`Self::draw_essential_from_hedge_bucket`] — computes the
    /// same [`EssentialFirstDraw`] WITHOUT mutating the portfolio (sa3m §3). The
    /// overlay's `act` calls this at turn START to size the per-account withdrawal
    /// attribution so the runner's step-4a taxable realization (`realize_net_flow`)
    /// fires only on the UNCOVERED (USD-funded) essential — the bucket-covered CAD
    /// essential is paid CAD→CAD from the `Cash` bucket and realizes NO US/CA
    /// capital gain. `act` (turn start) and `fold` (after the base fold) read the
    /// SAME pre-draw bucket balance, so the preview and the apply agree on the
    /// cover. No-op (`default()`) at parity / absent bucket / zero essential.
    pub fn preview_essential_from_hedge_bucket(
        &self,
        bucket_id: AccountId,
        essential_cad_due: f64,
        bucket_currency: CurrencyFacet,
    ) -> EssentialFirstDraw {
        let none = EssentialFirstDraw::default();
        if essential_cad_due <= 0.0 {
            return none;
        }
        let Some(rate) = self.cad_to_usd else {
            return none;
        };
        let rate_f64 = rate.rate().to_f64().unwrap_or(0.0);
        if rate_f64 <= 0.0 {
            return none;
        }
        let Some(bucket) = self.accounts.get(&bucket_id) else {
            return none;
        };
        // Defensive: a bucket of the wrong type/currency is never first-drawn.
        if bucket.account_type != AccountType::Cash || bucket.currency != bucket_currency {
            return none;
        }
        let bucket_native = bucket.balance();
        if bucket_native <= 0.0 {
            return none;
        }

        match bucket_currency {
            CurrencyFacet::Cad => {
                // CAD→CAD: no FX. Cover `drawn_cad` of the essential at zero spread.
                let drawn_cad = essential_cad_due.min(bucket_native);
                EssentialFirstDraw {
                    essential_cad_covered: drawn_cad,
                    bucket_native_debited: drawn_cad,
                    usd_value_released: drawn_cad * rate_f64,
                }
            }
            CurrencyFacet::Usd => {
                // USD→CAD at the DRAW rate (FX exposure at draw). The USD bucket
                // covers `drawn_usd / rate` CAD of the essential.
                let need_usd = essential_cad_due * rate_f64;
                let drawn_usd = need_usd.min(bucket_native);
                EssentialFirstDraw {
                    essential_cad_covered: drawn_usd / rate_f64,
                    bucket_native_debited: drawn_usd,
                    usd_value_released: drawn_usd,
                }
            }
        }
    }

    /// PURE preview of [`Self::draw_usd_from_hedge_bucket`] (kptq3a flex-defense
    /// sleeve): the USD a `Cash`+`Usd` bucket under `bucket_id` would cover of a
    /// USD-denominated `usd_due`, WITHOUT mutating the portfolio. Unlike the
    /// essential first-draw pair above, this is a pure USD→USD draw — NO FX leg,
    /// NO realized-rate requirement — so it works on FX-free households too.
    /// `0.0` when the bucket is absent / wrong type / wrong currency /
    /// `usd_due <= 0`.
    pub fn preview_usd_from_hedge_bucket(&self, bucket_id: &AccountId, usd_due: f64) -> f64 {
        if usd_due <= 0.0 {
            return 0.0;
        }
        let Some(bucket) = self.accounts.get(bucket_id) else {
            return 0.0;
        };
        if bucket.account_type != AccountType::Cash || bucket.currency != CurrencyFacet::Usd {
            return 0.0;
        }
        usd_due.min(bucket.balance().max(0.0))
    }

    /// USD→USD FIRST-DRAW from a `Cash`+`Usd` overlay bucket (kptq3a flex-defense
    /// sleeve): debit `min(usd_due, bucket_balance)` from the bucket and return
    /// the USD drawn. The USD sibling of
    /// [`Self::draw_essential_from_hedge_bucket`], minus the FX machinery: the
    /// bucket holds USD and pays a USD-denominated due, so there is no rate to
    /// convert at and no parity no-op. Like the essential first-draw, this method
    /// ONLY debits the bucket — crediting the released USD back to the investable
    /// portfolio is the overlay fold's concern. Recomputes the aggregate cache
    /// when the bucket moved.
    pub fn draw_usd_from_hedge_bucket(&mut self, bucket_id: AccountId, usd_due: f64) -> f64 {
        let drawn = self.preview_usd_from_hedge_bucket(&bucket_id, usd_due);
        if drawn <= 0.0 {
            return 0.0;
        }
        self.require_unbound_currency_cash("draw_usd_from_hedge_bucket");
        if let Some(bucket) = self.accounts.get_mut(&bucket_id) {
            let new_native = (bucket.balance() - drawn).max(0.0);
            bucket.set_cad_cash(new_native);
        }
        self.recompute_aggregate_cache();
        drawn
    }

    /// DETACH the FX-hedge bucket from the portfolio (sa3m §3/§4 isolation),
    /// returning its native balance + currency if present, so the overlay can run
    /// the base strategy's `fold_portfolio` on the bucket-FREE portfolio. This
    /// preserves the base fold's account structure without the overlay and keeps the fixed CAD-cash sleeve out of the rebalancer's per-account growth /
    /// proportional withdrawal (ADR 0068 §4: the bucket is NOT a spend-down asset;
    /// it defends essentials only via the first-draw). The overlay reattaches it
    /// afterward via [`Self::reattach_hedge_bucket`]. Recomputes the aggregate
    /// cache. `None` ⇒ no bucket (an `N == 0` hedge): no detach, no reattach, so
    /// the base fold runs on the original state and the path is byte-identical.
    pub fn detach_hedge_bucket(&mut self, bucket_id: &AccountId) -> Option<(f64, CurrencyFacet)> {
        // Guard BEFORE removing: only a `Cash` account is a hedge bucket. A
        // non-Cash `bucket_id` (never happens in practice) is left in place rather
        // than silently dropped.
        let is_bucket = self
            .accounts
            .get(bucket_id)
            .is_some_and(|a| a.account_type == AccountType::Cash);
        if !is_bucket {
            return None;
        }
        self.require_unbound_currency_cash("detach_hedge_bucket");
        let removed = self
            .accounts
            .remove(bucket_id)
            .map(|a| (a.balance(), a.currency));
        if removed.is_some() {
            self.recompute_aggregate_cache();
        }
        removed
    }

    /// REATTACH a detached FX-hedge bucket (sa3m §3/§4) holding `native` units of
    /// `currency` under `bucket_id`, after the base fold ran on the bucket-free
    /// portfolio. The CAD-cash sleeve is restored verbatim (no market growth — it
    /// is a FIXED sleeve, ADR 0068 §4). Recomputes the aggregate cache (so the
    /// bucket's USD-numéraire value re-enters `total_balance`). A `native <= 0`
    /// reattach drops the bucket (a fully-drawn-down bucket needn't persist).
    pub fn reattach_hedge_bucket(
        &mut self,
        bucket_id: AccountId,
        native: f64,
        currency: CurrencyFacet,
    ) {
        if native > 0.0 {
            self.require_unbound_currency_cash("reattach_hedge_bucket");
            self.accounts
                .insert(bucket_id, RuntimeAccount::hedge_cash(native, currency));
            self.recompute_aggregate_cache();
        }
    }

    /// Credit `usd_in` US dollars back to `account_id` (sa3m §3) — the USD the base
    /// fold drew for the essential/flex that the overlay bucket instead funded.
    /// First restores any recorded value-only duplicate outlay, preserving its
    /// original lots/bases. The remainder (e.g. pay freed by the bucket) splits
    /// at the CURRENT stock fraction and mints fresh basis==value lots at the
    /// sleeve's current synthetic price — the credited dollars carry zero
    /// embedded gain, and the account's EXISTING lots (and their unrealized
    /// gain) survive, exactly mirroring [`Self::apply_exogenous_credit`]: each
    /// minted lot is captured as a purchase that may replace a loss, and taken
    /// onto the proved books as it is made. `at` stamps the minted lots'
    /// `acquired_at` so future growth on the credit gets a faithful LTCG/STCG
    /// split. No-op for an unknown account or
    /// `usd_in <= 0`. Recomputes the aggregate cache.
    ///
    /// Pre-3m8gmf this `reseed_sleeves`-ed the whole account — a FULL BASIS
    /// STEP-UP of every previously-held lot on every bucket-covered month
    /// (monthly under an active hedge/sleeve): the overlay-credit twin of the
    /// c5dw2x exogenous-debit artifact retired by ADR 0075.
    pub fn credit_usd_to_account(&mut self, account_id: &AccountId, usd_in: f64, at: Date) {
        self.require_unpooled("credit_usd_to_account");
        if usd_in <= 0.0 {
            return;
        }
        let cad_to_usd = self.tax_cad_to_usd();
        if let Some(acct) = self.accounts.get_mut(account_id) {
            let mut usd_in = usd_in;
            if let Some((id, equity, bond)) = self.consumption_refund.as_mut()
                && id == account_id
                && *equity + *bond > 0.0
            {
                let refund = usd_in.min(*equity + *bond);
                let eq_refund = refund * *equity / (*equity + *bond);
                let bd_refund = refund - eq_refund;
                acct.equity.set_value(acct.equity.value() + eq_refund);
                acct.bond.set_value(acct.bond.value() + bd_refund);
                *equity -= eq_refund;
                *bond -= bd_refund;
                usd_in -= refund;
            }
            let sf = acct.stock_fraction() as f64;
            let eq_amt = usd_in * sf;
            let bd_amt = usd_in - eq_amt;
            let before = [acct.equity.lots.len(), acct.bond.lots.len()];
            acct.equity.credit_minting_lot(
                eq_amt,
                at,
                AssetClass::Equity,
                "SYNTH_STOCKS",
                cad_to_usd,
            );
            acct.bond
                .credit_minting_lot(bd_amt, at, AssetClass::Bond, "SYNTH_BONDS", cad_to_usd);
            // Each lot minted is a purchase, as an exogenous credit's: it may
            // replace a loss, and reaches the proved books as it is made.
            let acquired: Vec<(AssetClass, domain::id::LotId)> = acct.equity.lots[before[0]..]
                .iter()
                .map(|lot| (AssetClass::Equity, lot.id))
                .chain(
                    acct.bond.lots[before[1]..]
                        .iter()
                        .map(|lot| (AssetClass::Bond, lot.id)),
                )
                .collect();
            let valuation = self.accounting_valuation();
            let acct = self.accounts.get_mut(account_id).expect("credited account");
            self.replacement_journal
                .capture_staged(*account_id, acct, acquired, at, valuation)
                .expect("valid original acquisition capture");
            self.settle_unbound_us(at);
            self.recompute_aggregate_cache();
        }
    }
}

impl RuntimeAccount {
    /// Build a fresh FX-hedge CAD-cash bucket account (ADR 0068 §3/§4, sa3m)
    /// holding `cad` Canadian dollars. CAD-arm shorthand for
    /// [`Self::hedge_cash`]`(cad, CurrencyFacet::Cad)`.
    fn cad_cash(cad: f64) -> Self {
        Self::hedge_cash(cad, CurrencyFacet::Cad)
    }

    /// Build a fresh FX-hedge bucket account holding `native` units of `currency`
    /// (ADR 0068 §3/§4, sa3m + Part B). `AccountType::Cash` + the given currency,
    /// held entirely in the BOND sleeve (cash is bond-like) so its emergent
    /// stock_fraction is 0 — the runner's §4 rebalance skip keeps it fixed. The
    /// lot's `basis_per_unit == value` (zero embedded gain): cash holds no capital
    /// gain (the §988 FX gain on disposition is a deferred tax-engine follow-on,
    /// ADR 0068 §6 / Resolutions (e)). `CurrencyFacet::Usd` = the control arm (a
    /// USD-cash bucket that carries FX exposure until the draw); `CurrencyFacet::Cad`
    /// = the hedge arm.
    pub(crate) fn hedge_cash(native: f64, currency: CurrencyFacet) -> Self {
        let mut acct = Self {
            equity: Sleeve::default(),
            bond: Sleeve::default(),
            currency,
            account_type: AccountType::Cash,
            overlay_managed: true,
            purchase_policy: None,
            cash_growth: Default::default(),
            lot_selection: Default::default(),
        };
        acct.set_cad_cash(native);
        acct
    }

    /// Credit `amount` (in this account's native units) of cash into the buffer
    /// as zero-embedded-gain dollars (ADR 0087 income inflow). Cash is bond-like,
    /// so it lands in the bond sleeve minting a basis-==-value lot — a later draw
    /// (consumption or the tax settlement) realizes NO capital gain. No-op for a
    /// non-positive amount.
    pub(crate) fn credit_cash(&mut self, amount: f64) {
        self.bond.credit_minting_lot(
            amount,
            Date::from_ymd(2000, 1, 1).expect("valid"),
            AssetClass::Bond,
            "SYNTH_BONDS",
            super::reference_cad_usd(),
        );
    }

    /// Set this CAD-cash bucket's balance to `cad` Canadian dollars, held as a
    /// single bond-sleeve synthetic lot (basis == value). Used to resize the
    /// FX-hedge bucket (sa3m). The equity sleeve stays empty (cash is bond-like).
    fn set_cad_cash(&mut self, cad: f64) {
        let cad = cad.max(0.0);
        self.equity = Sleeve::default();
        self.bond = if cad > 0.0 {
            Sleeve::new(
                cad,
                vec![RuntimeLot {
                    fund_history: None,
                    price_weight: 1.0,
                    id: LotId::new(),
                    symbol: Symbol::new("SYNTH_BONDS"),
                    quantity: cad,
                    basis: LotBasis::uniform(1.0),
                    acquired_at: Date::from_ymd(2000, 1, 1).expect("valid"),
                    purchased_at: None,
                    asset_class: AssetClass::Bond,
                }],
            )
        } else {
            Sleeve::default()
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::test_helpers::single_account_state_with_id;
    use domain::currency::{CAD, ExchangeRate, USD};
    use domain::time::Timestamp;
    use rust_decimal::Decimal;

    fn date() -> Date {
        Date::from_ymd(2026, 1, 1).unwrap()
    }

    /// A non-parity realized CAD→USD rate (0.80 = SYNTH_CADUSD level 1.25) for
    /// the ADR 0068 numéraire-conversion tests.
    fn cad_usd_080() -> ExchangeRate<CAD, USD> {
        ExchangeRate::new(Decimal::new(8, 1), Timestamp::from_date(date()))
    }

    // ---- ADR 0068 §3/§4 (sa3m): FX-hedge CAD-cash bucket ----------------------

    /// `resize_cad_cash_bucket` is a no-op at parity (no realized FX rate): there
    /// is nothing to hedge and a 1.0 conversion would silently double-count CAD.
    #[test]
    fn cad_bucket_resize_is_noop_at_parity() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 1_000_000.0, 0.6);
        // No `set_cad_to_usd` ⇒ parity ⇒ no swap, no bucket.
        ps.resize_cad_cash_bucket(bucket, funding, 100_000.0, date());
        assert_eq!(ps.cad_cash_bucket_balance(&bucket), 0.0);
        assert!((ps.total_balance() - 1_000_000.0).abs() < 1e-6);
    }

    /// Topping up the bucket to a CAD target debits the USD funding account by the
    /// USD cost (CAD × rate) and the bucket holds the CAD target. The bucket is a
    /// `Cash`+`Cad` account held entirely in the bond sleeve (stock_fraction 0).
    #[test]
    fn cad_bucket_topup_swaps_usd_for_cad_at_realized_rate() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 1_000_000.0, 0.6);
        // 1 CAD = 0.80 USD (SYNTH_CADUSD level 1.25).
        ps.set_cad_to_usd(Some(cad_usd_080()));
        // Target 100k CAD ⇒ costs 80k USD.
        ps.resize_cad_cash_bucket(bucket, funding, 100_000.0, date());
        let b = ps.account(&bucket).expect("bucket created");
        assert_eq!(b.account_type, AccountType::Cash);
        assert_eq!(b.currency, CurrencyFacet::Cad);
        assert!((b.balance() - 100_000.0).abs() < 1e-6, "CAD balance");
        assert_eq!(b.stock_fraction(), 0.0, "cash is bond-like");
        // Funding account debited 80k USD.
        assert!((ps.account(&funding).unwrap().balance() - 920_000.0).abs() < 1e-6);
        // Total in USD numéraire: 920k USD + 100k CAD × 0.80 = 1,000,000 (swap is
        // USD-value-neutral).
        assert!((ps.total_balance() - 1_000_000.0).abs() < 1e-3);
    }

    /// The bucket's USD-numéraire value FALLS when CAD depreciates (the bucket
    /// holds stable CAD purchasing power — the ALM hedge, ADR 0068 §2). Its CAD
    /// balance is unchanged; only its USD valuation moves with the path rate.
    #[test]
    fn cad_bucket_usd_value_tracks_fx_cad_balance_fixed() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 1_000_000.0, 0.6);
        ps.set_cad_to_usd(Some(cad_usd_080())); // 1 CAD = 0.80 USD
        ps.resize_cad_cash_bucket(bucket, funding, 100_000.0, date());
        let usd_value_before = ps
            .account(&bucket)
            .unwrap()
            .balance_in_numeraire(ps.cad_to_usd());
        assert!((usd_value_before - 80_000.0).abs() < 1e-6);
        // CAD depreciates to 1 CAD = 0.60 USD (level ≈ 1.667).
        let weaker = ExchangeRate::new(Decimal::new(6, 1), Timestamp::from_date(date()));
        ps.set_cad_to_usd(Some(weaker));
        // CAD balance unchanged (no FX on a CAD→CAD hold).
        assert!((ps.cad_cash_bucket_balance(&bucket) - 100_000.0).abs() < 1e-6);
        // USD value FALLS to 100k CAD × 0.60 = 60k.
        let usd_value_after = ps
            .account(&bucket)
            .unwrap()
            .balance_in_numeraire(ps.cad_to_usd());
        assert!(
            (usd_value_after - 60_000.0).abs() < 1e-6,
            "usd_value_after={usd_value_after}"
        );
    }

    /// `credit_cad_cash_bucket` adds the CAD-in leg ONLY (no USD debit — the
    /// funding sale already debited the USD sleeve via the pre-fold seam). The
    /// USD-in is converted to CAD at the realized rate.
    #[test]
    fn cad_bucket_credit_adds_cad_without_debiting_usd() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 920_000.0, 0.6);
        ps.set_cad_to_usd(Some(cad_usd_080())); // 1 CAD = 0.80 USD
        // Credit 80k USD-worth → 100k CAD into the bucket. Funding untouched.
        ps.credit_cad_cash_bucket(bucket, 80_000.0, CurrencyFacet::Cad);
        assert!((ps.cad_cash_bucket_balance(&bucket) - 100_000.0).abs() < 1e-6);
        assert!((ps.account(&funding).unwrap().balance() - 920_000.0).abs() < 1e-6);
    }

    /// USD control arm: `credit_cad_cash_bucket(.., Usd)` holds the funding-sale
    /// proceeds DIRECTLY as USD (no conversion). The bucket is a `Cash`+`Usd`
    /// account; its native balance == the USD credited.
    #[test]
    fn usd_control_bucket_credit_holds_usd_directly() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 920_000.0, 0.6);
        ps.set_cad_to_usd(Some(cad_usd_080())); // 1 CAD = 0.80 USD
        ps.credit_cad_cash_bucket(bucket, 80_000.0, CurrencyFacet::Usd);
        let b = ps.account(&bucket).expect("bucket created");
        assert_eq!(b.currency, CurrencyFacet::Usd);
        assert_eq!(b.account_type, AccountType::Cash);
        // Held as USD directly — no conversion.
        assert!((b.balance() - 80_000.0).abs() < 1e-6, "{}", b.balance());
        // A USD bucket is NOT a CAD bucket, so `cad_cash_bucket_balance` skips it.
        assert_eq!(ps.cad_cash_bucket_balance(&bucket), 0.0);
        assert!((ps.hedge_bucket_native_balance(&bucket) - 80_000.0).abs() < 1e-6);
    }

    /// An over-large top-up can't drive the funding account negative; the bucket
    /// is sized to whatever USD was actually available (the honest "couldn't fully
    /// fund this turn" outcome).
    #[test]
    fn cad_bucket_topup_caps_at_funding_balance() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 50_000.0, 0.6);
        ps.set_cad_to_usd(Some(cad_usd_080())); // 1 CAD = 0.80 USD
        // Want 100k CAD (80k USD) but only 50k USD on hand → bucket = 62.5k CAD.
        ps.resize_cad_cash_bucket(bucket, funding, 100_000.0, date());
        assert!((ps.account(&funding).unwrap().balance() - 0.0).abs() < 1e-6);
        assert!((ps.cad_cash_bucket_balance(&bucket) - 62_500.0).abs() < 1e-3);
    }

    // ---- sa3m §3: CAD→CAD essential first-draw + USD control arm --------------

    /// Build a single-account portfolio with a pre-filled hedge bucket of the
    /// given native balance + currency, and the rate set.
    fn portfolio_with_bucket(
        bucket: AccountId,
        native: f64,
        currency: CurrencyFacet,
        rate: ExchangeRate<CAD, USD>,
    ) -> PortfolioState {
        let funding = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 1_000_000.0, 0.6);
        ps.set_cad_to_usd(Some(rate));
        ps.credit_cad_cash_bucket(bucket, native * rate.rate().to_f64().unwrap(), currency);
        ps
    }

    /// CAD arm: the first-draw debits the bucket in NATIVE CAD (no FX conversion)
    /// and covers `min(essential_cad, bucket_cad)` CAD of the essential.
    #[test]
    fn first_draw_cad_arm_is_cad_to_cad_no_fx() {
        let bucket = AccountId::new();
        // Bucket holds 50k CAD. Rate 0.80 (1 CAD = 0.80 USD).
        let mut ps = portfolio_with_bucket(bucket, 50_000.0, CurrencyFacet::Cad, cad_usd_080());
        assert!((ps.cad_cash_bucket_balance(&bucket) - 50_000.0).abs() < 1e-3);
        // Essential due: 30k CAD. Bucket covers it fully, CAD→CAD.
        let out = ps.draw_essential_from_hedge_bucket(bucket, 30_000.0, CurrencyFacet::Cad);
        assert!((out.essential_cad_covered - 30_000.0).abs() < 1e-6);
        // Debited in NATIVE CAD — exactly the CAD covered (no FX spread).
        assert!((out.bucket_native_debited - 30_000.0).abs() < 1e-6);
        // USD released to the portfolio = covered CAD × rate.
        assert!((out.usd_value_released - 30_000.0 * 0.80).abs() < 1e-6);
        // Bucket retains 20k CAD.
        assert!((ps.cad_cash_bucket_balance(&bucket) - 20_000.0).abs() < 1e-3);
    }

    /// USD control arm: the first-draw converts USD→CAD at the DRAW rate. On an
    /// adverse-FX path (CAD appreciated since fill), the same USD covers FEWER CAD
    /// than the CAD arm — the isolated FX cost the currency match avoids.
    #[test]
    fn first_draw_usd_arm_converts_at_draw_rate_and_covers_less_on_adverse_fx() {
        // Fill BOTH buckets to the SAME CAD purchasing power at the fill rate 0.80:
        //   CAD bucket: 50k CAD.
        //   USD bucket: 50k CAD × 0.80 = 40k USD.
        let fill_rate = cad_usd_080();
        let cad_bucket = AccountId::new();
        let usd_bucket = AccountId::new();
        let mut cad_ps = portfolio_with_bucket(cad_bucket, 50_000.0, CurrencyFacet::Cad, fill_rate);
        let mut usd_ps = portfolio_with_bucket(usd_bucket, 50_000.0, CurrencyFacet::Usd, fill_rate);
        assert!((cad_ps.cad_cash_bucket_balance(&cad_bucket) - 50_000.0).abs() < 1e-3);
        assert!((usd_ps.hedge_bucket_native_balance(&usd_bucket) - 40_000.0).abs() < 1e-3);

        // ADVERSE FX: CAD appreciates to 1 CAD = 1.00 USD (level 1.0). CAD essentials
        // now cost MORE USD; the USD bucket's CAD purchasing power has eroded.
        let draw_rate = ExchangeRate::new(Decimal::ONE, Timestamp::from_date(date()));
        cad_ps.set_cad_to_usd(Some(draw_rate));
        usd_ps.set_cad_to_usd(Some(draw_rate));

        // Essential due: 50k CAD (= the full bucket's fill-time CAD purchasing power).
        let essential_cad = 50_000.0;
        let cad_out =
            cad_ps.draw_essential_from_hedge_bucket(cad_bucket, essential_cad, CurrencyFacet::Cad);
        let usd_out =
            usd_ps.draw_essential_from_hedge_bucket(usd_bucket, essential_cad, CurrencyFacet::Usd);

        // CAD arm: covers the full 50k CAD essential (CAD→CAD, no FX).
        assert!(
            (cad_out.essential_cad_covered - 50_000.0).abs() < 1e-6,
            "CAD arm should cover the full essential: {}",
            cad_out.essential_cad_covered
        );
        // USD arm: 40k USD ÷ 1.00 = only 40k CAD covered (the FX shortfall).
        assert!(
            (usd_out.essential_cad_covered - 40_000.0).abs() < 1e-6,
            "USD arm covers less on adverse FX: {}",
            usd_out.essential_cad_covered
        );
        // DECISIVE: the CAD arm's essential shortfall is STRICTLY LESS than the
        // USD control arm's — the currency match isolated positive FX value.
        let cad_shortfall = essential_cad - cad_out.essential_cad_covered;
        let usd_shortfall = essential_cad - usd_out.essential_cad_covered;
        assert!(
            cad_shortfall < usd_shortfall,
            "CAD shortfall ({cad_shortfall}) must be < USD shortfall ({usd_shortfall})"
        );
        assert!((cad_shortfall - 0.0).abs() < 1e-6);
        assert!((usd_shortfall - 10_000.0).abs() < 1e-6);
    }

    /// First-draw is a no-op at parity / absent bucket / zero essential — the
    /// byte-identity bar (an N=0 hedge has no bucket; a USD-only household has no
    /// rate).
    #[test]
    fn first_draw_is_noop_when_inapplicable() {
        let bucket = AccountId::new();
        // No bucket at all.
        let mut ps = single_account_state_with_id(AccountId::new(), 1_000_000.0, 0.6);
        ps.set_cad_to_usd(Some(cad_usd_080()));
        let out = ps.draw_essential_from_hedge_bucket(bucket, 10_000.0, CurrencyFacet::Cad);
        assert_eq!(out, EssentialFirstDraw::default());
        // Bucket present but parity (no rate) → no FX, no draw.
        let mut ps2 = portfolio_with_bucket(bucket, 50_000.0, CurrencyFacet::Cad, cad_usd_080());
        ps2.set_cad_to_usd(None);
        let out2 = ps2.draw_essential_from_hedge_bucket(bucket, 10_000.0, CurrencyFacet::Cad);
        assert_eq!(out2, EssentialFirstDraw::default());
        assert!((ps2.cad_cash_bucket_balance(&bucket) - 50_000.0).abs() < 1e-3);
        // Zero essential due → no draw.
        let mut ps3 = portfolio_with_bucket(bucket, 50_000.0, CurrencyFacet::Cad, cad_usd_080());
        let out3 = ps3.draw_essential_from_hedge_bucket(bucket, 0.0, CurrencyFacet::Cad);
        assert_eq!(out3, EssentialFirstDraw::default());
    }

    // ---- 3m8gmf (ADR 0075 follow-up): overlay legs preserve lot state ---------

    /// The credit-back MINTS a fresh basis==value lot and leaves the account's
    /// existing lots (and their embedded gain) untouched. Pre-3m8gmf it
    /// `reseed_sleeves`-ed the whole account — basis==value for EVERY lot, a
    /// full step-up on every bucket-covered month.
    #[test]
    fn credit_usd_to_account_preserves_existing_lot_basis() {
        let funding = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 1_000_000.0, 0.6);
        // Zero out the seeded lots' basis so the account carries pure embedded
        // gain — the state the pre-fix reseed erased.
        if let Some(acct) = ps.accounts.get_mut(&funding) {
            for lot in acct.equity.lots.iter_mut().chain(acct.bond.lots.iter_mut()) {
                lot.basis = LotBasis::uniform(0.0);
            }
        }
        let lots_before: usize = {
            let a = ps.accounts.get(&funding).unwrap();
            a.equity.lots.len() + a.bond.lots.len()
        };

        ps.credit_usd_to_account(&funding, 10_000.0, date());

        let acct = ps.accounts.get(&funding).unwrap();
        assert!(
            (acct.balance() - 1_010_000.0).abs() < 1e-6,
            "value credited"
        );
        // The original zero-basis lots SURVIVE…
        let zero_basis: usize = acct
            .equity
            .lots
            .iter()
            .chain(acct.bond.lots.iter())
            .filter(|l| l.basis.us_per_unit == 0.0)
            .count();
        assert_eq!(
            zero_basis, lots_before,
            "existing lots keep their basis (no step-up)"
        );
        // …and the credit arrives as NEW minted lots stamped `at`.
        let minted: Vec<_> = acct
            .equity
            .lots
            .iter()
            .chain(acct.bond.lots.iter())
            .filter(|l| l.acquired_at == date())
            .collect();
        assert!(!minted.is_empty(), "credit minted fresh lots");
        let minted_value: f64 = minted
            .iter()
            .map(|l| l.quantity * l.basis.us_per_unit)
            .sum();
        assert!(
            (minted_value - 10_000.0).abs() < 1e-6,
            "minted lots carry basis==value (zero embedded gain): {minted_value}"
        );
    }

    /// A resize TOP-UP drains the funding account price-preservingly: per-share
    /// basis (and so the embedded-gain ratio) is unchanged. Pre-3m8gmf the
    /// reseed stepped basis up to value.
    #[test]
    fn resize_topup_preserves_funding_embedded_gain_ratio() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 1_000_000.0, 0.6);
        if let Some(acct) = ps.accounts.get_mut(&funding) {
            for lot in acct.equity.lots.iter_mut().chain(acct.bond.lots.iter_mut()) {
                lot.basis = LotBasis::uniform(0.0);
            }
        }
        ps.set_cad_to_usd(Some(cad_usd_080()));
        ps.resize_cad_cash_bucket(bucket, funding, 100_000.0, date());
        let acct = ps.accounts.get(&funding).unwrap();
        assert!((acct.balance() - 920_000.0).abs() < 1e-6);
        // Every surviving lot still has zero basis — the drain carried the
        // gain ratio through instead of stepping it up.
        assert!(
            acct.equity
                .lots
                .iter()
                .chain(acct.bond.lots.iter())
                .all(|l| l.basis.us_per_unit == 0.0),
            "pro-rata drain must not step up basis"
        );
    }

    // ---- kptq3a: USD→USD flex-sleeve draw (no FX leg) -------------------------

    /// The USD draw pair needs NO realized FX rate: a `Cash`+`Usd` bucket created
    /// and drawn on an FX-free portfolio (no `set_cad_to_usd`) covers
    /// `min(due, balance)` USD→USD.
    #[test]
    fn usd_draw_works_without_fx_rate() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 1_000_000.0, 0.6);
        // No rate set — the USD credit path doesn't need one.
        ps.credit_cad_cash_bucket(bucket, 30_000.0, CurrencyFacet::Usd);
        assert!((ps.hedge_bucket_native_balance(&bucket) - 30_000.0).abs() < 1e-6);
        assert!((ps.preview_usd_from_hedge_bucket(&bucket, 10_000.0) - 10_000.0).abs() < 1e-9);
        let drawn = ps.draw_usd_from_hedge_bucket(bucket, 10_000.0);
        assert!((drawn - 10_000.0).abs() < 1e-9);
        assert!((ps.hedge_bucket_native_balance(&bucket) - 20_000.0).abs() < 1e-6);
        // Over-draw caps at the remaining balance and drains the bucket.
        let drained = ps.draw_usd_from_hedge_bucket(bucket, 50_000.0);
        assert!((drained - 20_000.0).abs() < 1e-9);
        assert!(ps.hedge_bucket_native_balance(&bucket).abs() < 1e-9);
    }

    /// USD draw is a no-op on an absent bucket, a zero due, and a CAD bucket
    /// (wrong currency — the FX hedge's bucket must never be raided by the USD
    /// pair).
    #[test]
    fn usd_draw_is_noop_when_inapplicable() {
        let funding = AccountId::new();
        let bucket = AccountId::new();
        let mut ps = single_account_state_with_id(funding, 1_000_000.0, 0.6);
        // Absent bucket.
        assert_eq!(ps.draw_usd_from_hedge_bucket(bucket, 10_000.0), 0.0);
        // CAD bucket: wrong currency for the USD pair.
        ps.set_cad_to_usd(Some(cad_usd_080()));
        ps.credit_cad_cash_bucket(bucket, 8_000.0, CurrencyFacet::Cad);
        assert_eq!(ps.preview_usd_from_hedge_bucket(&bucket, 5_000.0), 0.0);
        assert_eq!(ps.draw_usd_from_hedge_bucket(bucket, 5_000.0), 0.0);
        assert!((ps.cad_cash_bucket_balance(&bucket) - 10_000.0).abs() < 1e-6);
        // Zero due.
        let usd_bucket = AccountId::new();
        ps.credit_cad_cash_bucket(usd_bucket, 1_000.0, CurrencyFacet::Usd);
        assert_eq!(ps.draw_usd_from_hedge_bucket(usd_bucket, 0.0), 0.0);
    }

    /// First-draw caps at the bucket balance (CAD arm): an essential larger than
    /// the bucket drains it to zero and covers only the bucket's CAD.
    #[test]
    fn first_draw_cad_arm_caps_at_bucket_balance() {
        let bucket = AccountId::new();
        let mut ps = portfolio_with_bucket(bucket, 20_000.0, CurrencyFacet::Cad, cad_usd_080());
        let out = ps.draw_essential_from_hedge_bucket(bucket, 50_000.0, CurrencyFacet::Cad);
        assert!((out.essential_cad_covered - 20_000.0).abs() < 1e-3);
        assert!((ps.cad_cash_bucket_balance(&bucket) - 0.0).abs() < 1e-3);
    }
}
