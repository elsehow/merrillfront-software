//! `HousingPolicy` — the buy-side cash-mechanics + net-worth overlay component
//! (ADR 0074, v4 inc3 Step C1).
//!
//! A `Strategy` component (NEVER folds — composed under
//! [`WithOverlay`](crate::overlay::WithOverlay), the base owns the single fold).
//! Mirrors [`AnnuityPolicy`](crate::annuity::AnnuityPolicy): at the purchase month
//! `t*` it pays the **down payment** as pre-fold `Action::Trade` `Sell`s (the L2
//! seam, exactly like the annuity premium), and EACH turn at/after `t*` it pushes
//! the owned-home **net-worth position** — the home value (its CAD price
//! compounded by realized `SYNTH_HOUSE_CAPGAIN`) and the outstanding mortgage
//! balance (the realized-rate amortization schedule) — via
//! `Action::SetHousingPosition`. The runner records both into
//! [`PortfolioState`]'s net-worth ledger (inc3 Step B), so terminal wealth /
//! bequest / the net-worth snapshot count home equity, while the spendable
//! balance TPAW plans against is reduced only by the down payment.
//!
//! It also registers the ongoing housing cashflow streams (ADR 0074 Decision 2):
//! the imputed-rent dividend (`In`/`TaxFree`, offsets the universal-rent debit),
//! carrying costs (`Out`/essential), the one-time purchase transaction cost, and
//! the mortgage payment (`Out`/essential) — the payment laid down once per
//! amortization term, re-struck at each renewal from the realized rate (the
//! financing-side sequence-risk channel). Buy-and-hold: sale-time tenure
//! transitions + their tax stack are inc5.
//!
//! With no home configured the composition holds zero components, so no `Action`
//! is emitted and the path is byte-identical to the bare base (the all-rent arm).

use std::cell::{Cell, RefCell};

use cashflow::Condition;
use domain::currency::{CAD, Currency, CurrencyFacet, USD};
use domain::id::{MemberId, RecurringId};
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::StrategyId;
use sim::action::{
    Action, ActionKind, CashflowDirection, CashflowStreamRegistration, ExogenousCreditKind,
    TradeDecision, TradeSide,
};
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;

use super::mortgage::Mortgage;
use super::product::HomePurchase;
use sim::StrategyView;

/// Legacy housing contract assumes a fully qualified MFJ principal residence.
/// Eligibility for the conditional owner adapter is checked separately from
/// dated occupancy/ownership; both call the one shared tax arithmetic.
fn section_121_taxable_excess(usd_amount_realized: f64, usd_basis: f64) -> f64 {
    tax::us::home_sale::taxable_gain(
        usd_amount_realized,
        usd_basis,
        tax::us::home_sale::Exclusion::QualifiedJointOrSurvivingSpouse,
    )
}

/// Per-path state for the housing component (interior mutability, mirroring
/// [`AnnuityPathState`](crate::annuity::AnnuityPathState): the `PathState` stays
/// `&`-immutable for the path).
#[derive(Debug)]
pub struct HousingPathState {
    /// One-shot guard: the down payment fires EXACTLY once, at the first turn
    /// at/after `t*`.
    purchased: Cell<bool>,
    /// The REALIZED buy month, as an offset from `start_at`, captured when the
    /// purchase fires (ADR 0074 Stage B). Anchors every per-path hold span and
    /// `mm`. A fixed buy keeps `purchase_month_offset`; a flexible-start buy dates
    /// at its realized (possibly later) affordable turn. `0` until purchased (never
    /// read before `purchased` is set).
    bought_offset: Cell<u32>,
    /// Home-value multiplier since purchase: `Π (1 + SYNTH_HOUSE_CAPGAIN)` over
    /// the months from `t*` marked so far, each at its close. `1.0` at the
    /// purchase month's opening (you buy at price), so `home_value = price ×
    /// capgain_factor`.
    capgain_factor: Cell<f64>,
    /// Realized annual mortgage rates, one per term seen so far: index 0 is the
    /// origination rate, index k the rate locked at renewal k. Grows as the path
    /// crosses renewal boundaries (the financing-side sequence risk realizes over
    /// time, never clairvoyant).
    term_rates: RefCell<Vec<f64>>,
    /// Highest term index whose rate is already in `term_rates` (so a renewal is
    /// recorded once).
    last_term_idx: Cell<usize>,
    /// One-shot guard: the sale fires EXACTLY once, at the first turn at/after the
    /// sale month (ADR 0074 inc5). `false` for a home held to horizon (no sale).
    sold: Cell<bool>,
    /// USD cost basis of the home, captured at purchase: `price_cad ×
    /// usd_per_cad(t*)`. The lifetime-sale US gain (IRC §121) is
    /// `usd_amount_realized(sale) − this`, FX-inclusive on the asset — the §988
    /// debt-side FX is a separate, deferred channel (ADR 0074 inc5).
    usd_basis_home: Cell<f64>,
    /// The universal-rent debit's t=0 anchor (CAD magnitude), captured at
    /// purchase (ADR 0074 inc6). The owned home's market rent at any later month
    /// is `imputed_anchor × (current debit / this)` — the debit's realized market
    /// factor applied to the owned home's anchor. `0.0` ⇒ no debit found (the
    /// mirror is inert).
    debit_anchor: Cell<f64>,
    /// The imputed dividend's current paid level (CAD magnitude) — tracked so the
    /// re-strike fires only when the mirrored target actually changes.
    dividend_level: Cell<f64>,
}

impl Default for HousingPathState {
    fn default() -> Self {
        Self {
            purchased: Cell::new(false),
            bought_offset: Cell::new(0),
            capgain_factor: Cell::new(1.0),
            term_rates: RefCell::new(Vec::new()),
            last_term_idx: Cell::new(0),
            sold: Cell::new(false),
            usd_basis_home: Cell::new(0.0),
            debit_anchor: Cell::new(0.0),
            dividend_level: Cell::new(0.0),
        }
    }
}

/// The buy-side cash-mechanics + net-worth overlay component.
pub struct HousingPolicy {
    purchase: HomePurchase,
    /// The mortgage this purchase finances (origination = `t*`), built once at
    /// construction; its schedule is evaluated per turn against the realized
    /// term rates.
    mortgage: Mortgage,
    /// Strategy path anchor — `act` computes `m = t.months_since(start_at)`.
    start_at: Timestamp,
    /// Home-price capital-gain symbol (default `SYNTH_HOUSE_CAPGAIN`).
    capgain_symbol: Symbol,
    /// `SYNTH_CADUSD` level leg, to convert the CAD down payment to the USD the
    /// household actually sells.
    fx_symbol: Symbol,
    /// Adult members whose aliveness gates the housing streams (the imputed-rent
    /// dividend + carrying costs run while ANY of them is alive — the same
    /// condition the universal-rent debit carries, so they net per occupied turn).
    members: Vec<MemberId>,
    /// Sim horizon in months — caps the held-stream durations (buy-and-hold ⇒ the
    /// home is held to horizon, death truncates earlier via the member condition).
    horizon_months: u32,
    /// The `housing_<phase>` universal-rent debit category this owned phase
    /// offsets (ADR 0074 inc6) — read each turn so the imputed dividend mirrors
    /// the (forced-move re-struck) debit and the owner stays net-hedged.
    rent_category: String,
    /// Stable id for the imputed-rent dividend stream, so the re-strike
    /// (`ModifyCashflowStream`) names the same stream the purchase registered.
    dividend_id: RecurringId,
    id: StrategyId,
    emits: Vec<ActionKind>,
}

impl HousingPolicy {
    /// Construct the component for one configured home purchase. `start_at` is the
    /// strategy path anchor; `t*` = `start_at + purchase_month_offset`. `members`
    /// are the adults whose aliveness gates the housing streams; `horizon_months`
    /// caps the held-stream durations.
    pub fn new(
        purchase: HomePurchase,
        start_at: Timestamp,
        horizon_months: u32,
        members: Vec<MemberId>,
    ) -> Self {
        let origination = offset_date(start_at, purchase.purchase_month_offset);
        let mortgage = purchase.mortgage(origination);
        let rent_category = format!("housing_{}", purchase.phase);
        Self {
            purchase,
            mortgage,
            start_at,
            rent_category,
            dividend_id: RecurringId::new(),
            capgain_symbol: Symbol::new("SYNTH_HOUSE_CAPGAIN"),
            fx_symbol: Symbol::new("SYNTH_CADUSD"),
            members,
            horizon_months,
            id: StrategyId("housing_policy".into()),
            emits: vec![
                ActionKind::Trade,
                ActionKind::RegisterCashflowStream,
                ActionKind::SetHousingPosition,
                ActionKind::RealizeHomeSaleGain,
                ActionKind::ExogenousCredit,
                ActionKind::ModifyCashflowStream,
            ],
        }
    }

    /// The number of months the home is held from purchase to its END — the SALE
    /// month for a non-terminal owned phase (ADR 0074 inc5), else the horizon
    /// (held to death). Caps the imputed-rent / carrying / mortgage-payment stream
    /// durations; death truncates earlier via the member condition. `None` sale ⇒
    /// horizon, reproducing inc4 buy-and-hold byte-identically.
    fn hold_months(&self) -> u32 {
        self.hold_months_from(self.purchase.purchase_month_offset)
    }

    /// Held months from a REALIZED buy month `bought` to the home's END — the SALE
    /// month (`Some`) or the horizon (`None`), capped at the horizon. A flexible-
    /// start buy that fires later than `purchase_month_offset` holds for fewer
    /// months (the sale month is calendar-fixed). `bought == purchase_month_offset`
    /// reproduces [`Self::hold_months`].
    fn hold_months_from(&self, bought: u32) -> u32 {
        let end = match self.purchase.sale_month_offset {
            Some(sale) => sale.min(self.horizon_months),
            None => self.horizon_months,
        };
        end.saturating_sub(bought)
    }

    /// Build a CAD cashflow-stream registration at `t*` (ADR 0074 Decision 2). The
    /// CAD magnitude rides in the USD-typed `nominal_at_purchase` field tagged
    /// `Cad` (the annuity's denomination convention, ADR 0068 §5): the runner
    /// re-prices it CAD→USD at the realized FX at the read boundary. Flat-real
    /// (no escalator / inflation index) — the projection defers inflation
    /// engine-wide, so flat-real ≡ flat-nominal today. `TaxFree` (the synthesis
    /// hard-codes it): the imputed rent is genuinely untaxed, and mortgage /
    /// carrying costs are treated as non-deductible in this policy (ADR Decision 5).
    #[allow(clippy::too_many_arguments)]
    fn register_cad_stream(
        &self,
        t_star: Date,
        direction: CashflowDirection,
        essential: bool,
        amount_cad: Currency<CAD>,
        category: &str,
        payout_months: u32,
        stream_id: Option<RecurringId>,
    ) -> Option<Action> {
        if amount_cad.to_f64_lossy() <= 0.0 || payout_months == 0 || self.members.is_empty() {
            return None;
        }
        let tagged = self.members[0];
        let condition = if self.members.len() <= 1 {
            Condition::MemberAlive(tagged)
        } else {
            Condition::AnyMemberAlive(self.members.clone())
        };
        Some(Action::RegisterCashflowStream(CashflowStreamRegistration {
            direction,
            essential,
            member: tagged,
            condition,
            purchase_month: t_star,
            // CAD magnitude in the USD-typed field, reinterpreted via `currency`.
            nominal_at_purchase: Currency::<USD>::new(amount_cad.amount()),
            escalator_annual: 0.0,
            expected_inflation_annual: 0.0,
            payout_months,
            category: category.to_string(),
            investment_in_contract: Currency::<USD>::zero(),
            exclusion_fraction: 0.0,
            currency: CurrencyFacet::Cad,
            stream_id,
        }))
    }

    /// The housing streams registered ONCE at purchase (ADR 0074 Decision 2):
    /// imputed-rent dividend (`In`/`TaxFree`, offsets the universal-rent debit),
    /// carrying costs (`Out`/essential), and the one-time purchase transaction
    /// cost (`Out`/essential, a single month). The mortgage PAYMENT is a separate
    /// per-term stream (Step C3).
    fn purchase_streams(&self, t_star: Date, hold: u32) -> Vec<Action> {
        let mut out = Vec::new();
        // The imputed-rent dividend carries the stable `dividend_id` so the inc6
        // owner-hedge can re-strike it (`ModifyCashflowStream`) to mirror the
        // re-struck universal-rent debit.
        out.extend(self.register_cad_stream(
            t_star,
            CashflowDirection::In,
            false,
            self.purchase.imputed_rent_monthly,
            // Phase- and rung-suffixed so the scorer can read WHICH phase's
            // home was bought at WHICH rung (ADR 0118/0120: one purchase per
            // graded phase; each phase's goals read only their own purchase);
            // dividend consumers prefix-match `housing_imputed_rent`.
            &format!(
                "housing_imputed_rent_{}_r{}",
                self.purchase.phase.as_str(),
                self.purchase.rung
            ),
            hold,
            Some(self.dividend_id),
        ));
        out.extend(self.register_cad_stream(
            t_star,
            CashflowDirection::Out,
            true,
            self.purchase.carrying_cost_monthly,
            "housing_carrying",
            hold,
            None,
        ));
        out.extend(self.register_cad_stream(
            t_star,
            CashflowDirection::Out,
            true,
            self.purchase.transaction_cost(),
            "housing_transaction_cost",
            1,
            None,
        ));
        out
    }

    /// Register the mortgage PAYMENT stream for one amortization term (ADR 0074
    /// Decision 3) — `Out`/essential, CAD. The payment is FLAT within a term and
    /// re-strikes at each renewal, so each term is its own non-overlapping segment
    /// at that term's realized-rate payment (read from the amortization schedule
    /// at the term's first month). `None` once the loan is paid off (the term
    /// starts at/after the amortization end) or for an all-cash purchase (zero
    /// payment). `term_rates` must already include the realized rate for this term.
    fn register_payment_for_term(
        &self,
        t_star: Date,
        term_idx: usize,
        term_rates: &[f64],
    ) -> Option<Action> {
        let term = self.mortgage.term_months();
        let amort = self.mortgage.amortization_months();
        let term_start = (term_idx as u32).checked_mul(term).unwrap_or(amort);
        if term_start >= amort {
            return None; // loan fully amortized — no further payments
        }
        let schedule = self.mortgage.schedule(term_rates);
        let payment = schedule.payment_at(term_start);
        // The payment runs for the rest of THIS term, capped at the amortization
        // end (the final term may be short) AND at the hold (the mortgage is
        // discharged from the sale proceeds at a downsize — payments stop, ADR
        // 0074 inc5; `hold_months` is the horizon for a held-to-death home).
        let months = term
            .min(amort - term_start)
            .min(self.hold_months().saturating_sub(term_start));
        self.register_cad_stream(
            t_star,
            CashflowDirection::Out,
            true,
            payment,
            "housing_mortgage_payment",
            months,
            None,
        )
    }

    /// The path's annual MORTGAGE rate = govt rate + the product's empirical
    /// spread.
    ///
    /// **Global deck** (ADR 0098 inc5b follow-up): when the realized REAL
    /// Canadian long-rate leg `SYNTH_CA_RATE` is present, the CAD mortgage is
    /// priced at that realized Canadian rate (path-varying), + spread — a REAL
    /// rate on a real-USD deck whose mortgage payment is held flat-real
    /// ([`Self::register_cad_stream`]), so the units are consistent. This
    /// replaces the prior degenerate fallback (no rate leg ⇒ a fixed 1.5% real
    /// mortgage on every path), and prices the Canadian home off Canadian — not
    /// US — rates.
    ///
    /// **V7 / fixtures**: no `SYNTH_CA_RATE` leg ⇒ reconstruct a US govt nominal
    /// rate (`real + annualize(inflation)`); absent both ⇒ the spread alone over
    /// a `0` govt rate (degenerate but total, like the annuity's fallback).
    fn path_mortgage_rate<V: StrategyView>(&self, view: &V) -> f64 {
        sim::mortgage::observed_government_rate(&view.market()) + self.purchase.rate_spread_annual
    }

    /// Convert a CAD magnitude to USD at the path-realized `SYNTH_CADUSD` level
    /// (mirrors the annuity's purchase-month conversion, inverted CAD→USD). When
    /// the FX leg is absent (a fixture with no FX series) the magnitude passes
    /// through unchanged (parity) — the documented degenerate fallback.
    fn cad_to_usd<V: StrategyView>(&self, view: &V, cad: Currency<CAD>) -> f64 {
        let Some(level) = view.market().latest_return_f64(&self.fx_symbol) else {
            return cad.to_f64_lossy();
        };
        let level_dec =
            rust_decimal::Decimal::from_f64_retain(level).unwrap_or(rust_decimal::Decimal::ZERO);
        let rate = tax::fx::cad_to_usd_rate_from_level(level_dec);
        tax::fx::cad_to_usd_at(cad, rate).to_f64_lossy()
    }

    /// Emit the down-payment `Sell` trades for `amount_usd` from the household's
    /// chosen funding account, proportionally across its equity + bond sleeves —
    /// IDENTICAL in shape to the annuity premium (yq8k.4 funding discipline,
    /// shared [`crate::funding::premium_funding_account`] picker, which excludes
    /// overlay-managed / non-USD accounts). Returns empty when nothing is fundable.
    /// Whether the down payment can be funded from the liquid premium-funding
    /// account THIS turn (ADR 0074 Stage B affordability gate): the account
    /// balance covers the USD down payment. A zero down payment (all-cash with no
    /// price, degenerate) is trivially affordable; no funding account ⇒ not
    /// affordable. The flexible-start purchase waits on this predicate within its
    /// window, and never buys if the window closes unaffordable.
    fn down_payment_affordable<V: StrategyView>(&self, view: &V) -> bool {
        let dp_usd = self.cad_to_usd(view, self.purchase.down_payment());
        if dp_usd <= 0.0 {
            return true;
        }
        let pf = view.portfolio();
        let portfolio = pf.state();
        let Some(account_id) = crate::funding::premium_funding_account(portfolio) else {
            return false;
        };
        let Some(account) = portfolio.account(&account_id) else {
            return false;
        };
        account.balance() >= dp_usd
    }

    fn down_payment_trades(&self, portfolio: &PortfolioState, amount_usd: f64) -> Vec<Action> {
        if amount_usd <= 0.0 {
            return Vec::new();
        }
        let Some(account_id) = crate::funding::premium_funding_account(portfolio) else {
            return Vec::new();
        };
        let Some(account) = portfolio.account(&account_id) else {
            return Vec::new();
        };
        let bal = account.balance();
        let funded = amount_usd.min(bal);
        if funded <= 0.0 {
            return Vec::new();
        }
        let eq_frac = if bal > 0.0 {
            account.equity.value() / bal
        } else {
            0.0
        };
        let eq_dollars = funded * eq_frac;
        let bd_dollars = funded - eq_dollars;

        let mut trades = Vec::new();
        if eq_dollars > 0.0 {
            let eq_shares: f64 = account.equity.pricing_units();
            if eq_shares > 0.0 && account.equity.value() > 0.0 {
                let price = account.equity.value() / eq_shares;
                trades.push(Action::Trade(TradeDecision {
                    account: account_id,
                    symbol: Symbol::new("SYNTH_STOCKS"),
                    side: TradeSide::Sell,
                    quantity: eq_dollars / price,
                    lot_id: None,
                }));
            }
        }
        if bd_dollars > 0.0 {
            let bd_shares: f64 = account.bond.pricing_units();
            if bd_shares > 0.0 && account.bond.value() > 0.0 {
                let price = account.bond.value() / bd_shares;
                trades.push(Action::Trade(TradeDecision {
                    account: account_id,
                    symbol: Symbol::new("SYNTH_BONDS"),
                    side: TradeSide::Sell,
                    quantity: bd_dollars / price,
                    lot_id: None,
                }));
            }
        }
        trades
    }

    /// The current owned-home net-worth position: `(home_value, mortgage_balance)`
    /// in CAD, at `mm` months past purchase, given the realized term rates.
    fn position_at(&self, mm: u32, term_rates: &[f64], capgain_factor: f64) -> Action {
        let home_value =
            Currency::<CAD>::from_f64(self.purchase.price.to_f64_lossy() * capgain_factor);
        let schedule = self.mortgage.schedule(term_rates);
        let mortgage_balance = schedule.balance_at(mm);
        Action::SetHousingPosition {
            home_value,
            mortgage_balance,
        }
    }

    /// Realize the lifetime sale at the downsize (ADR 0074 inc5), at `mm` months
    /// past purchase with this month's capgain already compounded. Returns: the
    /// one-month tax-free CAD **proceeds** credit (`home − selling cost −
    /// mortgage`, reinvested as wealth), the **US §121** taxable-gain line (the
    /// FX-inclusive asset gain net of the $500k MFJ exclusion; CA/BC ignore it),
    /// and a `SetHousingPosition{0,0}` to **clear** the net-worth ledger (the home
    /// is gone; net worth reverts to the portfolio holding the reinvested
    /// proceeds).
    fn realize_sale<V: StrategyView>(
        &self,
        view: &V,
        state: &HousingPathState,
        mm: u32,
    ) -> Vec<Action> {
        let mut out = Vec::new();
        let sale_value_cad = Currency::<CAD>::from_f64(
            self.purchase.price.to_f64_lossy() * state.capgain_factor.get(),
        );
        let selling_cost_cad = self.purchase.selling_cost(sale_value_cad);
        let mortgage_balance_cad = {
            let term_rates = state.term_rates.borrow();
            self.mortgage.schedule(&term_rates).balance_at(mm)
        };
        // Amount realized (sale price net of selling expenses) and the net cash
        // walked away with after discharging the loan. Both clamped ≥ 0: an
        // underwater discharge — not expected for the family home at 20% down +
        // amortization — credits nothing rather than minting negative cash (the
        // shortfall-financing edge is out of scope, ADR 0074 inc5).
        let amount_realized_cad =
            (sale_value_cad.to_f64_lossy() - selling_cost_cad.to_f64_lossy()).max(0.0);
        let net_proceeds_cad = (amount_realized_cad - mortgage_balance_cad.to_f64_lossy()).max(0.0);
        let usd_amount_realized =
            self.cad_to_usd(view, Currency::<CAD>::from_f64(amount_realized_cad));
        // The net proceeds return to the portfolio as WEALTH (corpus), not income:
        // an `ExogenousCredit` (the life-proceeds seam) to the funding account,
        // drawn down by the normal withdrawal rule. Routing it through a one-month
        // income stream would wrongly inflate that year's consumption (the freed
        // equity is bequeathable corpus, not a windfall to spend).
        let net_proceeds_usd = self.cad_to_usd(view, Currency::<CAD>::from_f64(net_proceeds_cad));
        if net_proceeds_usd > 0.0 {
            // The picker skips an account the funding policy reserves. When no
            // other account holds anything, the proceeds still land, as a
            // death benefit does, rather than being lost.
            let portfolio = view.portfolio();
            if let Some(account) = crate::funding::premium_funding_account(portfolio.state())
                .or_else(|| crate::funding::proceeds_deposit_account(portfolio.state()))
            {
                let mut attribution = std::collections::BTreeMap::new();
                attribution.insert(account, Currency::<USD>::from_f64(net_proceeds_usd));
                out.push(Action::ExogenousCredit {
                    per_account_attribution: attribution,
                    kind: ExogenousCreditKind::HomeSaleProceeds,
                });
            }
        }
        // US §121 gain: USD amount realized (at the sale-FX) − USD basis (captured
        // at purchase) − the $500k MFJ exclusion. FX-inclusive on the ASSET; the
        // §988 DEBT-side FX is a separate, deferred channel.
        if !self.members.is_empty() {
            let taxable_excess =
                section_121_taxable_excess(usd_amount_realized, state.usd_basis_home.get());
            if taxable_excess > 0.0 {
                out.push(Action::RealizeHomeSaleGain {
                    member: self.members[0],
                    taxable_gain: Currency::<USD>::from_f64(taxable_excess),
                });
            }
        }
        out.push(Action::SetHousingPosition {
            home_value: Currency::<CAD>::zero(),
            mortgage_balance: Currency::<CAD>::zero(),
        });
        out
    }

    /// Re-strike the imputed-rent dividend to mirror the owned phase's live
    /// (forced-move re-struck) universal-rent debit (ADR 0074 inc6), so the owner
    /// nets to ZERO housing-services cost and is immune to forced moves — the
    /// renter alone bears the rent risk. The dividend target is
    /// `imputed_anchor × (current debit / debit_anchor)` — the debit's realized
    /// market factor (1 between moves, stepping up at each forced move) applied
    /// to the dividend's anchor. Since ADR 0123 the anchor IS the debit's own
    /// level (`imputed_anchor == debit_anchor` for every rung and tier — the
    /// net-0 invariant tk 4acv1e restored), so the target is the debit verbatim.
    /// Emits a `ModifyCashflowStream` only when the target moved from the
    /// last-struck level — so with the hazard off (the debit never moves) it
    /// never fires and the path is byte-identical to inc5.
    fn mirror_dividend<V: StrategyView>(
        &self,
        view: &V,
        state: &HousingPathState,
        t: Timestamp,
    ) -> Option<Action> {
        let anchor = state.debit_anchor.get();
        if anchor <= 0.0 {
            return None; // no debit discovered ⇒ nothing to mirror
        }
        let debit = view
            .housing_rent_level(&self.rent_category, t.date())?
            .to_f64_lossy();
        let market_factor = debit / anchor;
        let target = self.purchase.imputed_rent_monthly.to_f64_lossy() * market_factor;
        if (target - state.dividend_level.get()).abs() < 1e-6 {
            return None; // unchanged ⇒ no re-strike (the common, hazard-off case)
        }
        state.dividend_level.set(target);
        Some(Action::ModifyCashflowStream {
            stream_id: self.dividend_id,
            direction: CashflowDirection::In,
            amount: Currency::<USD>::from_f64(target),
        })
    }
}

impl Strategy for HousingPolicy {
    type PathState = HousingPathState;

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> Self::PathState {
        HousingPathState::default()
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        let m = t.months_since(self.start_at);
        // Once sold (ADR 0074 inc5), the home is gone: the net-worth position
        // stays cleared ({0,0} from the sale turn) and no further streams or
        // positions emit.
        if state.sold.get() {
            return Vec::new();
        }

        let mut actions = Vec::new();

        if !state.purchased.get() {
            // Decide whether to buy THIS turn. A FIXED purchase (`purchase_window
            // None`) fires unconditionally at `purchase_month_offset` — byte-
            // identical to the pre-Stage-B fixed buy arm. A FLEXIBLE-START purchase
            // fires at the earliest in-window month it can fund the down payment
            // from liquid funds; past `end_offset` unbought, the path stays renting
            // forever (ADR 0074 Stage B).
            let buy_now = match self.purchase.purchase_window {
                Some(w) => {
                    if m < w.start_offset || m > w.end_offset {
                        return Vec::new();
                    }
                    self.down_payment_affordable(view)
                }
                None => m >= self.purchase.purchase_month_offset,
            };
            if !buy_now {
                // Too early / unaffordable this in-window month — re-check next
                // turn (or, past the window, never buy).
                return Vec::new();
            }
            // The realized buy month anchors every per-path hold span. A FIXED buy
            // keeps the configured `purchase_month_offset` (byte-identical even if
            // the first turn lands past it); a flexible buy dates at this turn.
            let bought = match self.purchase.purchase_window {
                Some(_) => m,
                None => self.purchase.purchase_month_offset,
            };
            state.bought_offset.set(bought);
            // Purchase turn: pay the down payment (L2 trade) and seed the
            // realized-rate vector with the origination rate.
            state.purchased.set(true);
            state.capgain_factor.set(1.0);
            // Capture the USD cost basis for the lifetime-sale §121 gain.
            state
                .usd_basis_home
                .set(self.cad_to_usd(view, self.purchase.price));
            // Capture the universal-rent debit's t=0 anchor (the phase just
            // started, so it reads the un-re-struck level) for the inc6 dividend
            // mirror, and seed the dividend at its registered anchor.
            state.debit_anchor.set(
                view.housing_rent_level(&self.rent_category, t.date())
                    .map(|c| c.to_f64_lossy())
                    .unwrap_or(0.0),
            );
            state
                .dividend_level
                .set(self.purchase.imputed_rent_monthly.to_f64_lossy());
            let origination_rate = self.path_mortgage_rate(view);
            *state.term_rates.borrow_mut() = vec![origination_rate];
            state.last_term_idx.set(0);

            let down_payment_usd = self.cad_to_usd(view, self.purchase.down_payment());
            actions.extend(self.down_payment_trades(view.portfolio().state(), down_payment_usd));

            // Register the ongoing housing streams (ADR 0074 Decision 2): the
            // imputed-rent dividend, carrying costs, and the one-time purchase
            // transaction cost. Held for the realized span `sale − bought` (a later
            // flexible buy holds fewer months).
            actions.extend(self.purchase_streams(t.date(), self.hold_months_from(bought)));

            // Register term-0's mortgage payment (flat within the term).
            {
                let term_rates = state.term_rates.borrow();
                actions.extend(self.register_payment_for_term(t.date(), 0, &term_rates));
            }

            // Rent/own suppression (ADR 0074 Stage B, per-rung per ADR 0117): the
            // household now OWNS this phase's home, so it pays NONE of the phase's
            // rent-rung premiums — the `<rent_category>_flex_rent_r<i>` flex lines
            // the plan-loader synthesized for the ladder's rent rungs. Zero them
            // all once, at purchase. Absent (no rent rungs configured) ⇒ empty ⇒
            // a no-op.
            let flex_rent_prefix = format!("{}_flex_rent", self.rent_category);
            for flex_id in view.housing_stream_ids(&flex_rent_prefix) {
                actions.push(Action::ModifyCashflowStream {
                    stream_id: flex_id,
                    direction: CashflowDirection::Out,
                    amount: Currency::<USD>::from_f64(0.0),
                });
            }
        } else {
            // A later held turn: the home stands at its value at the month's
            // opening, marked at each earlier month's close
            // (`events_bring`). Record any renewal rate just crossed.
            let mm = m - state.bought_offset.get();
            let term = self.mortgage.term_months();
            let current_term = mm.checked_div(term).unwrap_or(0) as usize;
            while state.last_term_idx.get() < current_term {
                let renewal_rate = self.path_mortgage_rate(view);
                state.term_rates.borrow_mut().push(renewal_rate);
                let entered_term = state.last_term_idx.get() + 1;
                state.last_term_idx.set(entered_term);
                // Re-strike: register the payment for the term just entered, at
                // its newly-realized rate (financing-side sequence risk). Terms
                // do not overlap, so no stop of the prior term's stream is needed.
                let term_rates = state.term_rates.borrow();
                actions.extend(self.register_payment_for_term(t.date(), entered_term, &term_rates));
            }
        }

        // Months held since the realized buy (0 on the purchase turn) — drives the
        // sale-gain horizon and the net-worth position.
        let mm = m - state.bought_offset.get();

        // SALE (ADR 0074 inc5): at/after the sale month, realize the downsize —
        // credit net proceeds, realize the §121 gain, clear the position — and
        // emit nothing further. Sold at the month's opening, at the value the
        // month before closed at. `None` ⇒ held to horizon (no sale).
        if let Some(sale) = self.purchase.sale_month_offset {
            if m >= sale {
                actions.extend(self.realize_sale(view, state, mm));
                state.sold.set(true);
                return actions;
            }
        }

        // The purchase month's position at its opening, the home at its
        // price; every held month is marked at its close (`events_bring`).
        if mm == 0 {
            let term_rates = state.term_rates.borrow();
            actions.push(self.position_at(mm, &term_rates, state.capgain_factor.get()));
        }
        actions
    }

    /// Once the month is drawn, for each held month (none before the
    /// purchase or from the sale): mark the home at the month's close with
    /// the month's `SYNTH_HOUSE_CAPGAIN`, as native housing does
    /// (`housing_accounting::Month::with_outcome`), and push the net-worth
    /// position; and (OWNER-HEDGE, ADR 0074 inc6) re-strike the imputed
    /// dividend to mirror the owned phase's live (forced-move re-struck)
    /// universal-rent debit, so the owner nets to zero housing-services in
    /// the month of the move too and is immune to forced moves, a no-op with
    /// the hazard off (the debit never moves).
    fn events_bring<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        if !state.purchased.get() || state.sold.get() {
            return Vec::new();
        }
        let capgain = view
            .market()
            .latest_return_f64(&self.capgain_symbol)
            .unwrap_or(0.0);
        state
            .capgain_factor
            .set(state.capgain_factor.get() * (1.0 + capgain));
        let mm = t.months_since(self.start_at) - state.bought_offset.get();
        let mut actions: Vec<Action> = self.mirror_dividend(view, state, t).into_iter().collect();
        let term_rates = state.term_rates.borrow();
        actions.push(self.position_at(mm, &term_rates, state.capgain_factor.get()));
        actions
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &Self::PathState,
        _actions: &[Action],
        _view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        // Unreachable in composition: the base owns the single fold and never
        // calls a component's `fold_portfolio`. Identity for trait-completeness.
        prior
    }
}

impl crate::overlay::OverlayPolicy for HousingPolicy {
    const ID_PREFIX: &'static str = "with_housing_plan";
    /// Pure L1/L2/ledger-seam policy — never wraps the fold.
    type FoldMemo = ();
}

/// Add `months` to a `Timestamp`'s date, returning a first-of-month `Date`
/// (mirrors the annuity's offset arithmetic via `YearMonth`).
fn offset_date(start: Timestamp, months: u32) -> Date {
    let start_ym = cashflow::schedule::YearMonth::from_date(start.date());
    let ym = start_ym.add_months(months as usize);
    Date::from_ymd(ym.year(), ym.month(), 1).expect("offset month is a valid first-of-month")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn section_121_excludes_gains_within_the_mfj_cap() {
        // A gain entirely inside the $500k MFJ exclusion ⇒ zero taxable.
        assert_eq!(section_121_taxable_excess(1_400_000.0, 1_000_000.0), 0.0);
        // Exactly at the cap ⇒ still zero.
        assert_eq!(section_121_taxable_excess(1_500_000.0, 1_000_000.0), 0.0);
    }

    #[test]
    fn section_121_taxes_only_the_excess_over_the_cap() {
        // $700k gain − $500k exclusion = $200k US-taxable excess.
        assert_eq!(
            section_121_taxable_excess(1_700_000.0, 1_000_000.0),
            200_000.0
        );
    }

    #[test]
    fn section_121_a_loss_is_never_taxable() {
        // Amount realized below basis ⇒ no gain ⇒ no taxable excess (and §121
        // losses on a personal residence are non-deductible — floored at 0).
        assert_eq!(section_121_taxable_excess(900_000.0, 1_000_000.0), 0.0);
    }
}
