//! `AnnuityPolicy` — the composable SPIA cash-mechanics component (n7b,
//! ADR 0051 + ADR 0057).
//!
//! A `Strategy` component (NEVER folds — composed under `Compose`, the base
//! owns the single fold). At the purchase month `t*` it:
//!
//! 1. reads the live investable wealth `W` and the chosen account's per-sleeve
//!    prices from `view.portfolio()`, prices the SPIA (`pricing`), and emits the
//!    **premium** as pre-fold `Action::Trade` `Sell`s totalling `W · frac`
//!    dollars (the L2 seam, `apply_pre_fold_trade`); and
//! 2. emits one `Action::RegisterCashflowStream` (`direction: In`) describing the
//!    J&S-100 nominal payout (the L1 seam, ADR 0057 + b4su amendment) — the
//!    runner synthesizes the real `RecurringIncomeStarted`(s), folds them into the
//!    live cashflow ledger, and re-registers to the survivor at a member's death.
//!
//! Every other turn it emits nothing. With `fraction == 0` the composition does
//! not even construct an `AnnuityPolicy` (the composition struct holds
//! `Option<AnnuityPolicy>`), so no `Action` is emitted and the path is
//! byte-identical to the bare base.
//!
//! **Scope (n7b):** cash mechanics ONLY. No strategy-internal annuity-awareness
//! / funded-ratio update (that is `merrillfront-tuem`, gated on `4bnu`). The
//! base strategy reacts to the annuity ONLY through the existing seams — it sees
//! the reduced investable wealth (premium) and reads the payout as ordinary
//! income via `net_income_at_mfn` (ADR 0055).

use std::cell::Cell;
use std::sync::Arc;

use cashflow::Condition;
use domain::currency::{Currency, CurrencyFacet, USD};
use domain::id::MemberId;
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::StrategyId;
use sim::action::{
    Action, ActionKind, CashflowDirection, CashflowStreamRegistration, TradeDecision, TradeSide,
};
use sim::mortality::MortalitySampler;
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;

use super::product::SpiaProduct;
use sim::StrategyView;

/// One annuitant's static mortality metadata, captured at construction from the
/// household projection. The per-member `multiplier` is the q_x scalar
/// (household select default / idiosyncratic override) threaded into
/// `conditional_survival`.
#[derive(Debug, Clone, Copy)]
pub struct AnnuitantMember {
    pub id: MemberId,
    pub sex: Sex,
    pub dob: Date,
    pub multiplier: f64,
}

/// Per-path state for the annuity component: a one-shot guard so the premium +
/// registration fire EXACTLY once (at the first turn at/after `t*`). Interior
/// mutability mirrors the ADR 0055 path-aware-precompute precedent; the
/// `Strategy::PathState` stays `&`-immutable for the path.
#[derive(Debug, Default)]
pub struct AnnuityPathState {
    purchased: Cell<bool>,
    /// The per-path solved monthly nominal payout `c` in **USD** (the
    /// pre-CAD-conversion `c_nominal`), set once at the purchase turn. Read by
    /// [`AnnuityPolicy::remaining_floor_pv_usd`] for the 4bnu awareness probe.
    /// `0.0` until purchase (⇒ floor PV `0` ⇒ no allocation bump). USD so it is
    /// commensurate with the USD portfolio balance the bump divides by.
    solved_payout_usd: Cell<f64>,
}

/// The SPIA cash-mechanics component. Carries the annuitants, the BO-chosen
/// purchase timing + fraction, the product, and the (fixed-at-construction)
/// pricing inputs (`r̄_nom`, λ, the mortality sampler for `conditional_survival`).
pub struct AnnuityPolicy {
    /// J&S-100 annuitants (1 = single-life degenerate; 2 = couple).
    members: Vec<AnnuitantMember>,
    /// Fraction of investable wealth annuitized at `t*` (`(0, 1]`; `0` is
    /// short-circuited by the composition and never constructs this type).
    fraction: f64,
    /// Purchase month as an offset from the strategy's `start_at` (rounded to an
    /// integer by the composition's `from_params`).
    purchase_month_offset: u32,
    product: SpiaProduct,
    /// Money's-worth loading λ (from `Calibration`).
    lambda: f64,
    /// Nominal forward rate `r̄_nom = r̄_real + π̄` (bootstrap-mean, fixed at
    /// construction). Since yq8k.2 (ADR 0061 §2) pricing reads the PATH's
    /// nominal rate at `t*` from the live market; this construction-fixed value
    /// is the FALLBACK used only when the path carries no rate legs (a fixture
    /// with no `SYNTH_REAL_RATE` / `SYNTH_INFLATION` series). See
    /// [`Self::path_nominal_rate`].
    r_nom_annual: f64,
    /// Bootstrap-mean expected annual inflation π̄ (for the nominal→real
    /// deflation carried on the registration).
    pi_bar_annual: f64,
    /// Mortality sampler for `conditional_survival` (shared; cheap to clone Arc).
    mortality: Arc<MortalitySampler>,
    /// Strategy path anchor — `act` computes `m = t.months_since(start_at)`.
    start_at: Timestamp,
    /// Sim horizon length in months (caps the pricing sum + payout expansion).
    horizon_months: u32,
    /// Settlement currency of the contract (7l0y / ADR 0068 §5). When `Cad`, the
    /// funded premium + the solved monthly payout `c` are stored as CAD MAGNITUDES
    /// (converted from the USD-priced values at the purchase-month realized
    /// `SYNTH_CADUSD` rate) and tagged `Cad` on the registration, so the payout
    /// re-prices per-path at the view read boundary (ADR 0054) instead of
    /// importing phantom FX risk via a USD-fixed payout. `Usd` (the default) is
    /// the unchanged, byte-identical path. NOTE (interim, 7l0y scope): pricing
    /// still uses the USD `path_nominal_rate` — a long-CAD-curve price and the
    /// foreign-annuity treaty tax are GATED to follow-on beads.
    currency: CurrencyFacet,
    /// Floor-responsiveness coefficient `k` for the 4bnu awareness probe. `0.0`
    /// (the naive composition's value) ⇒ the composition never rewrites the
    /// base allocation ⇒ byte-identical to naive-stacked. `> 0` ⇒
    /// [`WithAnnuity`](super::compose::WithAnnuity) bumps the realized stock
    /// fraction by `k · floor_pv/portfolio_balance` after purchase.
    floor_responsiveness_k: f64,
    /// Precomputed per-unit-`c` floor-PV curve for the 4bnu probe:
    /// `floor_pv_curve[off] = Σ_{k=off}^{max−1} S(k)/(1+r_m)^(k−off)`, the PV (per
    /// $1 of monthly payout) of the remaining guaranteed stream standing `off`
    /// months past purchase. Survival `S`, the rate, and the horizon are all
    /// fixed at construction, so this curve is PATH-INDEPENDENT — computed ONCE in
    /// [`Self::new`] (only when `k > 0`; empty otherwise) instead of re-summing
    /// `O(horizon)` every post-purchase turn (which made an aware score
    /// `O(horizon²)`/path — minutes vs the naive ~200s). `remaining_floor_pv_usd`
    /// is then an O(1) lookup × the per-path solved payout.
    floor_pv_curve: Vec<f64>,
    /// ADR 0083 liability-matched sizing. When `Some(c)`, the premium at `t*` is
    /// sized to BUY a constant nominal monthly payout `c` (`premium = (1+λ)·c·ä`
    /// at the path rate), capped at available wealth — "annuitize just what the
    /// floor needs", leaving any residual invested. When `None` (every other
    /// arm) the premium is `wealth · fraction` exactly as before, so those arms
    /// are byte-identical.
    target_payout_usd: Option<f64>,
    emits: Vec<ActionKind>,
}

impl AnnuityPolicy {
    /// Construct the component. `members` empty or `fraction <= 0` is a misuse
    /// (the composition short-circuits `fraction == 0` before constructing);
    /// callers pass a positive fraction and at least one annuitant.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        members: Vec<AnnuitantMember>,
        fraction: f64,
        purchase_month_offset: u32,
        product: SpiaProduct,
        lambda: f64,
        r_nom_annual: f64,
        pi_bar_annual: f64,
        mortality: Arc<MortalitySampler>,
        start_at: Timestamp,
        horizon_months: u32,
        currency: CurrencyFacet,
        floor_responsiveness_k: f64,
    ) -> Self {
        let mut policy = Self {
            members,
            fraction,
            purchase_month_offset,
            product,
            lambda,
            r_nom_annual,
            pi_bar_annual,
            mortality,
            start_at,
            horizon_months,
            currency,
            floor_responsiveness_k,
            floor_pv_curve: Vec::new(),
            target_payout_usd: None,
            emits: vec![ActionKind::Trade, ActionKind::RegisterCashflowStream],
        };
        // 4bnu probe: precompute the path-independent floor-PV curve once, only
        // when the awareness term is active (naive composition keeps it empty and
        // pays nothing). See the field doc for the O(horizon²)→O(1) rationale.
        if policy.floor_responsiveness_k > 0.0 {
            policy.floor_pv_curve = policy.compute_floor_pv_curve();
        }
        policy
    }

    /// Build the per-unit-`c` floor-PV suffix-sum curve (see `floor_pv_curve`).
    /// `curve[off] = S(off) + curve[off+1]/(1+r_m)`, swept back-to-front in
    /// `O(max_months)`. Uses the SAME `p_at_least_one_alive` survival the pricing
    /// sum uses and the construction-fixed bootstrap-mean nominal rate.
    fn compute_floor_pv_curve(&self) -> Vec<f64> {
        let max_months = self.max_months();
        let r_m = self.r_nom_annual / 12.0;
        let t_star = self.purchase_timestamp();
        let surv: Vec<f64> = self.with_survival_closures(t_star, |refs| {
            (0..max_months)
                .map(|k| super::pricing::p_at_least_one_alive(refs, k))
                .collect()
        });
        // curve has length max_months+1; curve[max_months] = 0 (no payments left).
        let mut curve = vec![0.0_f64; max_months + 1];
        for off in (0..max_months).rev() {
            curve[off] = surv[off] + curve[off + 1] / (1.0 + r_m);
        }
        curve
    }

    /// The 4bnu awareness-probe coefficient `k` (0.0 for the naive composition).
    pub fn floor_responsiveness_k(&self) -> f64 {
        self.floor_responsiveness_k
    }

    /// The annuitants' `MemberId`s in stored order. Exposed for the determinism
    /// regression test: `build::annuity_from_params` MUST yield them sorted (the
    /// `HashMap`-ordered `all_member_ids` would otherwise flip `members[0]`, the
    /// J&S survivor-re-registration key, per process — a non-deterministic score).
    pub fn annuitant_member_ids(&self) -> Vec<MemberId> {
        self.members.iter().map(|m| m.id).collect()
    }

    /// PV (in USD, standing at month `m = t.months_since(start_at)`) of the
    /// REMAINING guaranteed annuity payouts — the bond-like "floor" the 4bnu
    /// awareness probe makes the allocation responsive to. `0.0` before purchase
    /// (no payout solved yet) or when `k`/`c` are degenerate.
    ///
    /// `floor_pv(m) = c · Σ_{j=0}^{R−1} S(off+j) / (1+r_m)^j`, where `off = m −
    /// purchase_offset`, `R` runs to the pricing horizon `max_months`, `S(k)` is
    /// the J&S "at least one annuitant alive at `t*+k`" survival the pricing sum
    /// used (`p_at_least_one_alive`), and `r_m = r̄_nom/12`. This is a probe-grade
    /// PV: survival is the pricing curve unconditioned on alive-at-`m` (a
    /// constant-factor understatement that leaves the signal monotone-decreasing
    /// and units-correct), and the discount uses the construction-fixed
    /// bootstrap-mean nominal rate rather than the path rate at `t*`. Sufficient
    /// for a risk-capacity SIGNAL; not a contract valuation.
    ///
    /// O(1): a lookup into the path-independent [`Self::floor_pv_curve`] (built
    /// once in `new`) scaled by the per-path solved payout `c`.
    pub fn remaining_floor_pv_usd(&self, state: &AnnuityPathState, t: Timestamp) -> f64 {
        let c = state.solved_payout_usd.get();
        if c <= 0.0 {
            return 0.0;
        }
        let m = t.months_since(self.start_at);
        if m < self.purchase_month_offset {
            return 0.0;
        }
        let off = (m - self.purchase_month_offset) as usize;
        // curve[off] is the per-$1-of-`c` remaining PV; out-of-range off (at/after
        // the pricing horizon) → 0. Empty curve (k==0) also yields 0, but the
        // composition gates this call on k>0 so that path is never hit.
        self.floor_pv_curve.get(off).map_or(0.0, |&pv| c * pv)
    }

    /// The purchase `Timestamp` `t*` (first-of-month at the offset).
    fn purchase_timestamp(&self) -> Timestamp {
        let start_ym = cashflow::schedule::YearMonth::from_date(self.start_at.date());
        let ym = start_ym.add_months(self.purchase_month_offset as usize);
        Timestamp::from_date(
            Date::from_ymd(ym.year(), ym.month(), 1)
                .expect("offset month is a valid first-of-month"),
        )
    }

    /// Build the J&S-100 survival closures for pricing: each annuitant's
    /// `conditional_survival(sex, dob, t*, t*+k, multiplier)`, indexed by month
    /// offset `k` from purchase.
    fn member_survival_at(&self, t_star: Timestamp, member: &AnnuitantMember, k: usize) -> f64 {
        let t_star_ym = cashflow::schedule::YearMonth::from_date(t_star.date());
        let target = t_star_ym.add_months(k);
        self.mortality.conditional_survival(
            member.sex,
            member.dob,
            t_star,
            target,
            member.multiplier,
        )
    }

    /// Pricing-sum horizon in months: the residual horizon at `t*` (caps both the
    /// pricing sum and the payout expansion).
    fn max_months(&self) -> usize {
        self.horizon_months
            .saturating_sub(self.purchase_month_offset) as usize
    }

    /// Run `f` with the per-member survival closures over `[0, max_months]` built
    /// at `t*` — the SAME closures the pricing sum uses (`conditional_survival`,
    /// household select default / idiosyncratic multiplier). Shared by [`price`]
    /// and [`exclusion_fraction`] so the expected-return base is internally
    /// consistent with the price.
    fn with_survival_closures<R>(
        &self,
        t_star: Timestamp,
        f: impl FnOnce(&[&super::pricing::MemberSurvival<'_>]) -> R,
    ) -> R {
        let closures: Vec<Box<dyn Fn(usize) -> f64 + '_>> = self
            .members
            .iter()
            .map(|m| {
                let me = *m;
                Box::new(move |k: usize| self.member_survival_at(t_star, &me, k))
                    as Box<dyn Fn(usize) -> f64 + '_>
            })
            .collect();
        let refs: Vec<&super::pricing::MemberSurvival<'_>> = closures
            .iter()
            .map(|b| b.as_ref() as &super::pricing::MemberSurvival<'_>)
            .collect();
        f(&refs)
    }

    /// Price the SPIA at `t*` for a premium of `premium` dollars at the supplied
    /// annual nominal rate `r_nom_annual`: the solved constant nominal monthly
    /// payout `c`. The rate is the PATH's nominal rate at `t*` (read from the
    /// live market in [`Strategy::act`]; ADR 0061 §2), so a high-rate purchase
    /// prices a higher payout. Pure given that rate + the fixed survival/λ
    /// inputs.
    fn price(&self, t_star: Timestamp, premium: f64, r_nom_annual: f64) -> f64 {
        let max_months = self.max_months();
        self.with_survival_closures(t_star, |refs| {
            super::pricing::solve_constant_payout(
                premium,
                self.lambda,
                refs,
                r_nom_annual,
                self.product.escalator_annual(),
                max_months,
            )
        })
    }

    /// The INVERSE of [`Self::price`]: the premium needed to buy a SPIA whose
    /// constant nominal monthly payout is `c`, i.e. `premium = (1 + λ) · c · ä`
    /// (ADR 0083 liability-matched sizing). Read-only; no path state. Uses the
    /// CONSTRUCTION-fixed bootstrap-mean nominal rate (`r_nom_annual`) — the
    /// strategy calls this at construction to size the annuity premium it fences
    /// off via `legacy_target` (the path-realized premium at `t*` re-prices off
    /// the path rate, so the funded payout tracks the realized rate, not this
    /// estimate). Returns `0.0` for a non-positive `c` or a degenerate factor.
    pub fn premium_for_payout(&self, c: f64) -> f64 {
        self.premium_for_payout_at_rate(c, self.r_nom_annual)
    }

    /// As [`Self::premium_for_payout`], but at an explicit annual nominal rate —
    /// used in `act` to size the path-realized premium off the PATH's rate at
    /// `t*` (so the funded floor tracks the realized rate, not the construction
    /// estimate). `premium = (1 + λ) · c · ä(r_nom)`.
    fn premium_for_payout_at_rate(&self, c: f64, r_nom_annual: f64) -> f64 {
        if c <= 0.0 {
            return 0.0;
        }
        let t_star = self.purchase_timestamp();
        let max_months = self.max_months();
        let factor = self.with_survival_closures(t_star, |refs| {
            super::pricing::annuity_factor(
                refs,
                r_nom_annual,
                self.product.escalator_annual(),
                max_months,
            )
        });
        (1.0 + self.lambda) * c * factor
    }

    /// ADR 0083 liability-matched sizing: size the premium to BUY this constant
    /// monthly payout `c` (the planned ess+flex floor), capped at available
    /// wealth, instead of annuitizing a `fraction` of wealth. See
    /// [`Self::target_payout_usd`](AnnuityPolicy).
    pub fn with_target_payout(mut self, c: f64) -> Self {
        self.target_payout_usd = Some(c);
        self
    }

    /// The PATH's annual nominal rate at the purchase month `t*`, read from the
    /// live market: `r̄_nom = real_rate_annual + annualize(inflation_monthly)`
    /// from the `SYNTH_REAL_RATE` (annual) + `SYNTH_INFLATION` (monthly) legs
    /// (the unit convention established by yq8k.5). Path-dependent by design
    /// (ADR 0061 §2) — a single-month read so the block bootstrap reflects the
    /// current rate regime; no smoothing.
    ///
    /// **A `Cad` contract is priced off the CANADIAN real rate** (ADR 0126).
    /// The settlement currency has been selectable since 7l0y / ADR 0068 §5, but
    /// the discount rate was always built from `SYNTH_REAL_RATE` — the US leg —
    /// so a Canadian annuity was priced at American rates. The global deck
    /// carries `SYNTH_CA_RATE` (realized real >10yr GoC yield, CPI-deflated,
    /// StatCan v122544) sampled by the SAME `hist_idx` as equity, and it had no
    /// consumer here. This is the same correction ADR 0098 inc5b made for the
    /// CAD mortgage, which had the identical defect and the identical fix:
    /// price the Canadian liability off Canadian rates.
    ///
    /// The inflation leg stays `SYNTH_INFLATION` (the deck models no separate
    /// Canadian inflation series), so a `Cad` contract's nominal rate mixes a
    /// Canadian real rate with the deck's inflation. That is the available
    /// approximation, and it is a strictly smaller error than discounting a
    /// Canadian contract at a US real rate.
    ///
    /// **Fallback ladder** (mirrors [`Self::path_mortgage_rate`]'s): the
    /// currency-appropriate real leg, else the US real leg, else the
    /// construction-fixed bootstrap mean [`Self::r_nom_annual`]. A USD contract
    /// and any deck without `SYNTH_CA_RATE` (V7, every fixture) are therefore
    /// byte-identical to the pre-ADR-0126 behaviour — the golden suite is the
    /// lock.
    fn path_nominal_rate<V: StrategyView>(&self, view: &V) -> f64 {
        let market = view.market();
        // A CAD contract prefers the Canadian real long rate; USD contracts, and
        // decks that don't carry the leg, fall through to the US real rate.
        let real_rate_annual = match self.currency {
            CurrencyFacet::Cad => market
                .latest_return_f64(&Symbol::new("SYNTH_CA_RATE"))
                .or_else(|| market.latest_return_f64(&Symbol::new("SYNTH_REAL_RATE"))),
            _ => market.latest_return_f64(&Symbol::new("SYNTH_REAL_RATE")),
        };
        let inflation_monthly = market.latest_return_f64(&Symbol::new("SYNTH_INFLATION"));
        match (real_rate_annual, inflation_monthly) {
            (Some(r_real), Some(pi_monthly)) => {
                super::build::annual_nominal_rate(r_real, pi_monthly)
            }
            // Either leg missing → no path rate available; use the
            // construction-fixed bootstrap mean (unchanged behaviour).
            _ => self.r_nom_annual,
        }
    }

    /// Convert a USD magnitude to a CAD magnitude at the purchase-month realized
    /// `SYNTH_CADUSD` rate (7l0y / ADR 0068 §5). The runner's view read boundary
    /// (ADR 0054) will convert the resulting CAD-tagged flow back to USD at THAT
    /// path's realized rate, so a CAD-denominated payout re-prices per path
    /// instead of carrying a phantom USD-fixed magnitude.
    ///
    /// Reads the `SYNTH_CADUSD` LEVEL exactly as [`Self::path_nominal_rate`] reads
    /// the rate legs (`latest_return_f64`), turns it into a typed CAD→USD
    /// [`ExchangeRate`] via [`tax::fx::cad_to_usd_rate_from_level`], and inverts
    /// (USD→CAD) via [`tax::fx::usd_to_cad_at`].
    ///
    /// **Fallback (kept total):** when the `SYNTH_CADUSD` leg is absent (a fixture
    /// with no FX series → `latest_return_f64` is `None`), returns the USD
    /// magnitude UNCHANGED (identity). Such a fixture path therefore stores the
    /// USD magnitude under the `Cad` tag; since the view's read-boundary
    /// conversion uses the same absent series (its own pinned fallback), this is
    /// the documented best-effort degenerate behaviour, not a panic.
    fn usd_to_cad_magnitude_at_purchase<V: StrategyView>(&self, view: &V, usd: f64) -> f64 {
        use rust_decimal::prelude::ToPrimitive;
        let Some(level) = view
            .market()
            .latest_return_f64(&Symbol::new("SYNTH_CADUSD"))
        else {
            // No FX series on this fixture → treat the magnitude as already in the
            // contract currency (identity). Documented fallback; never occurs on a
            // real bootstrap path (which always carries the SYNTH_CADUSD leg).
            return usd;
        };
        let level_dec =
            rust_decimal::Decimal::from_f64_retain(level).unwrap_or(rust_decimal::Decimal::ZERO);
        let rate = tax::fx::cad_to_usd_rate_from_level(level_dec);
        let usd_dec =
            rust_decimal::Decimal::from_f64_retain(usd).unwrap_or(rust_decimal::Decimal::ZERO);
        let cad = tax::fx::usd_to_cad_at(Currency::<USD>::new(usd_dec), rate);
        cad.amount().to_f64().unwrap_or(usd)
    }

    /// The level (CA prescribed / IRC §72) exclusion fraction at `t*` for a
    /// `funded` premium and a solved monthly payout `c_nominal` (n4fo / ADR 0062
    /// §2/§3):
    ///
    /// ```text
    /// exclusion_fraction = investment_in_contract / total_expected_payments
    /// total_expected_payments = (12·c) · E[complete future lifetime]
    ///                         = c · Σ_{k≥1} p_at_least_one_alive(k)
    /// ```
    ///
    /// where `E[life]` (years) = `(1/12)·Σ p` is the integral of the household's
    /// OWN J&S survival curve (the same `conditional_survival` / joint
    /// `p_at_least_one_alive` the pricing uses — internally consistent, NOT
    /// literally IRS Table V / Reg-300's prescribed table; documented in ADR 0062
    /// §3). The fraction is the constant tax-free portion of every payment; the
    /// taxable (ordinary) portion is `payment × (1 − exclusion_fraction)`.
    ///
    /// Clamped to `[0, 1]`. Returns `0.0` (no exclusion → fully taxable) for a
    /// degenerate `c ≤ 0` or zero expected payments, so a degenerate price can
    /// never divide by zero or over-exclude.
    fn exclusion_fraction(&self, t_star: Timestamp, funded: f64, c_nominal: f64) -> f64 {
        if funded <= 0.0 || c_nominal <= 0.0 {
            return 0.0;
        }
        let max_months = self.max_months();
        // Σ_{k≥1} p_at_least_one_alive(k) — the EXPECTED NUMBER of monthly
        // payments (undiscounted), summed over the pricing horizon. Mirrors the
        // pricing sum's bounds (k from 1, capped at max_months); no survival floor
        // (the expected-payment count integrates the full tail, unlike the priced
        // PV whose 1e-6 floor is a negligible-mass discount cutoff).
        let expected_payments: f64 = self.with_survival_closures(t_star, |refs| {
            (1..=max_months)
                .map(|k| super::pricing::p_at_least_one_alive(refs, k))
                .sum()
        });
        let total_expected_payments = c_nominal * expected_payments;
        if total_expected_payments <= 0.0 {
            return 0.0;
        }
        (funded / total_expected_payments).clamp(0.0, 1.0)
    }

    /// Emit the premium `Sell` trades for `amount` dollars — the already-funded
    /// amount from [`funded_premium`] (so the internal `min` below is only
    /// defensive). Sells PROPORTIONALLY across the chosen account's equity +
    /// bond sleeves. The funding account comes from [`choose_funding_account_id`]
    /// — the SAME account [`funded_premium`] priced against, so the dollars SOLD
    /// equal the dollars PRICED (cash↔stream conservation; `merrillfront-yq8k.4`).
    /// Returns the trades (empty if no fundable account / zero amount).
    fn premium_trades(&self, portfolio: &PortfolioState, amount: f64) -> Vec<Action> {
        if amount <= 0.0 {
            return Vec::new();
        }
        let Some(account_id) = choose_funding_account_id(portfolio) else {
            return Vec::new();
        };
        let Some(account) = portfolio.account(&account_id) else {
            return Vec::new();
        };
        let bal = account.balance();
        // `amount` is already `≤ bal` (funded_premium clamps to this same
        // account); the min is purely defensive.
        let funded = amount.min(bal);
        let eq_frac = if bal > 0.0 {
            account.equity.value() / bal
        } else {
            0.0
        };
        let eq_dollars = funded * eq_frac;
        let bd_dollars = funded - eq_dollars;

        let mut trades = Vec::new();
        // Equity sleeve sell, sized in SHARES at the synthetic per-sleeve price.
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

    /// Build the J&S-100 income-stream registration for the priced payout `c`.
    /// `funded` is the premium actually paid (the investment in the contract,
    /// IRC §72(c)(1)); `exclusion_fraction` is the level tax-free fraction (n4fo /
    /// ADR 0062 §2) — both carried so the runner can split each payout into a
    /// return-of-basis (`TaxFree`) and a taxable (`NonQualifiedAnnuityPayout`)
    /// segment under the basis-recovery cap.
    fn registration(
        &self,
        t_star: Timestamp,
        c_nominal: f64,
        funded: f64,
        exclusion_fraction: f64,
    ) -> Action {
        // Tag the FIRST annuitant (the truncation key); the runner re-registers
        // to the survivor on this member's death (ADR 0057). Condition records
        // the J&S-100 set for audit + future PV consumers.
        let tagged = self.members[0].id;
        let condition = if self.members.len() <= 1 {
            Condition::MemberAlive(tagged)
        } else {
            Condition::AnyMemberAlive(self.members.iter().map(|m| m.id).collect())
        };
        let payout_months = self
            .horizon_months
            .saturating_sub(self.purchase_month_offset);
        // The annuity payout is an INCOME stream (`direction: In`,
        // `essential: false`) — behavior-preserving across the b4su seam
        // generalization (the runner synthesizes the same
        // `RecurringIncomeStarted` segments it always did).
        Action::RegisterCashflowStream(CashflowStreamRegistration {
            direction: CashflowDirection::In,
            essential: false,
            member: tagged,
            condition,
            purchase_month: t_star.date(),
            nominal_at_purchase: Currency::<USD>::new(
                rust_decimal::Decimal::from_f64_retain(c_nominal)
                    .unwrap_or(rust_decimal::Decimal::ZERO),
            ),
            escalator_annual: self.product.escalator_annual(),
            expected_inflation_annual: self.pi_bar_annual,
            payout_months,
            category: format!("annuity_payout_{}", self.product.label()),
            investment_in_contract: Currency::<USD>::new(
                rust_decimal::Decimal::from_f64_retain(funded)
                    .unwrap_or(rust_decimal::Decimal::ZERO),
            ),
            exclusion_fraction,
            // 7l0y / ADR 0068 §5: the contract's settlement currency. When `Cad`,
            // `c_nominal` / `funded` passed here are already CAD MAGNITUDES (see
            // `act`); the runner converts the synthesized payout CAD→USD at the
            // view read boundary. `Usd` is the byte-identical default.
            currency: self.currency,
            // The annuity expands to one synthesized `RecurringId` per
            // year-segment and is never stopped via the single-handle stop verb
            // (ADR 0095) — the runner mints its ids. `None` ⇒ byte-identical.
            stream_id: None,
        })
    }
}

impl Strategy for AnnuityPolicy {
    type PathState = AnnuityPathState;

    fn id(&self) -> StrategyId {
        StrategyId(format!("annuity_policy_{}", self.product.label()).into())
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> Self::PathState {
        AnnuityPathState::default()
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        // Fire once, at the first turn at/after t* (the offset is rounded to an
        // int by from_params, so a turn lands exactly on t* in normal use; the
        // `>=` guard is defensive against a horizon that skips the exact month).
        if state.purchased.get() {
            return Vec::new();
        }
        let m = t.months_since(self.start_at);
        if m < self.purchase_month_offset {
            return Vec::new();
        }
        // zk8k: annuitizing requires a LIVING annuitant. Pre-fix, a death
        // wiping out every annuitant at/before t* (the last death AT t* is
        // the sharp case) still paid the premium — while the payout stream's
        // `AnyMemberAlive(annuitants)` condition could never pay: wealth
        // burned out of the estate for nothing, on exactly the terminal turn
        // the scorer reads. Dead annuitants ⇒ never annuitize (one-shot
        // consumed: there is nobody to buy for later either).
        let any_annuitant_alive = view
            .household()
            .alive_member_ids()
            .any(|id| self.members.iter().any(|m| m.id == id));
        if !any_annuitant_alive {
            state.purchased.set(true);
            return Vec::new();
        }
        state.purchased.set(true);

        let t_star = self.purchase_timestamp();
        let portfolio = view.portfolio();
        let wealth = portfolio.balance_f64();
        // Read the PATH's nominal rate at t* first (it sizes the liability-matched
        // premium below, and prices the payout). ADR 0061 §2; falls back to the
        // construction-fixed bootstrap mean when the path carries no rate legs.
        let r_nom_at_t_star = self.path_nominal_rate(view);
        // Requested premium: ADR 0083 liability-matched sizing (buy exactly the
        // target floor `c` at the path rate) when set, else the legacy
        // `fraction`-of-wealth premium (every other arm, byte-identical).
        let premium = match self.target_payout_usd {
            Some(c) => self.premium_for_payout_at_rate(c, r_nom_at_t_star).max(0.0),
            None => (wealth * self.fraction).max(0.0),
        };
        // Price off the dollars that can ACTUALLY be funded from the chosen
        // account, not the requested `premium` — the funding sale clamps to the
        // account balance, so pricing off `premium` would over-credit the payout
        // when it exceeds that balance (cash↔stream conservation; yq8k.4). For
        // target-payout sizing this clamp is also the floor-and-upside seam: on a
        // good path the requested premium ≤ wealth, so the residual stays
        // invested; on a short path it caps at wealth (a partial floor).
        let funded = funded_premium(portfolio.state(), premium);
        if funded <= 0.0 {
            return Vec::new();
        }

        let c_nominal = self.price(t_star, funded, r_nom_at_t_star);
        if c_nominal <= 0.0 {
            // No survival / degenerate price → don't annuitize (no premium, no
            // stream). Leaves wealth untouched.
            return Vec::new();
        }
        // 4bnu awareness probe: stash the solved monthly payout in USD (pre-CAD
        // conversion) so the composition can value the remaining guaranteed floor
        // on later turns. Inert unless k > 0.
        state.solved_payout_usd.set(c_nominal);

        let mut actions = self.premium_trades(portfolio.state(), funded);
        if actions.is_empty() {
            // No fundable account → no premium taken, so register no payout
            // (keep the cash↔stream conservation invariant).
            return Vec::new();
        }
        // Level exclusion fraction (n4fo / ADR 0062): tax-free return-of-basis
        // share of every payment, from the household's OWN survival curve. A USD/
        // USD ratio (`funded / total_expected_payments`), so it is scale-invariant
        // — converting both `funded` and `c_nominal` to CAD by the SAME FX factor
        // (below) leaves it unchanged; compute it once here in USD.
        let exclusion_fraction = self.exclusion_fraction(t_star, funded, c_nominal);

        // 7l0y / ADR 0068 §5: denomination CORE. The premium SELL trades above
        // stay in USD (the household sells USD sleeves). Only the CONTRACT
        // accounting + payout magnitude become CAD: convert the funded premium
        // (investment-in-contract) and the solved monthly payout `c_nominal` from
        // USD magnitude to CAD magnitude at the PURCHASE-MONTH realized
        // `SYNTH_CADUSD` rate, and register them under the `Cad` tag. The runner
        // converts the synthesized payout CAD→USD at the view read boundary
        // (ADR 0054), so the payout re-prices per path. `Usd` leaves everything
        // exactly as today (byte-identical). Pricing stays on the interim USD
        // `path_nominal_rate` (a long-CAD-curve price is gated to a follow-on).
        let (reg_c_nominal, reg_funded) = match self.currency {
            CurrencyFacet::Usd => (c_nominal, funded),
            CurrencyFacet::Cad => (
                self.usd_to_cad_magnitude_at_purchase(view, c_nominal),
                self.usd_to_cad_magnitude_at_purchase(view, funded),
            ),
        };
        actions.push(self.registration(t_star, reg_c_nominal, reg_funded, exclusion_fraction));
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
        // Unreachable in composition: `Compose` delegates the single fold to the
        // BASE strategy and never calls the component's `fold_portfolio`. Defined
        // as identity for trait-completeness / direct unit use.
        prior
    }
}

/// The dollars that can ACTUALLY be funded for a requested `premium` from the
/// chosen funding account: `min(premium, chosen_account.balance)`. The annuity
/// must be PRICED off this, not the requested `premium` — otherwise a premium
/// that exceeds the single funding account's balance credits a payout the
/// household never paid for (cash↔stream conservation; `merrillfront-yq8k.4`).
fn funded_premium(portfolio: &PortfolioState, premium: f64) -> f64 {
    if premium <= 0.0 {
        return 0.0;
    }
    match choose_funding_account_id(portfolio).and_then(|id| portfolio.account(&id)) {
        Some(acct) => premium.min(acct.balance()),
        None => 0.0,
    }
}

/// Pick the funding account — the shared mr9h picker (largest positively-
/// funded taxable, then positively-funded any type; excludes overlay-managed
/// accounts and non-USD native balances). Single source of truth shared by
/// [`funded_premium`] and [`AnnuityPolicy::premium_trades`] so the dollars
/// priced and the dollars sold come from the *same* account — and so the
/// SPIA premium can never be funded from the FX-hedge bucket (mr9h).
fn choose_funding_account_id(portfolio: &PortfolioState) -> Option<domain::id::AccountId> {
    crate::funding::premium_funding_account(portfolio)
}

impl crate::overlay::OverlayPolicy for AnnuityPolicy {
    const ID_PREFIX: &'static str = "with_annuity";

    /// L1/L2-seam policy — never wraps the fold.
    type FoldMemo = ();

    /// 4bnu awareness PROBE (gated on k > 0; naive composition has k = 0, so
    /// this whole hook is a no-op and the path stays byte-identical). Make the
    /// base's realized savings-portfolio stock fraction respond to the realized
    /// guaranteed-floor/portfolio ratio along the path — the DYNAMIC residual a
    /// constant γ cannot express. We rewrite the base's already-emitted
    /// `Action::Allocation` (the same one the base's single fold reads,
    /// strategy.rs) rather than touching the base, so bare TPAW stays
    /// annuity-agnostic.
    fn post_act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        actions: &mut Vec<Action>,
    ) {
        let k = self.floor_responsiveness_k();
        if k > 0.0 {
            let floor_pv = self.remaining_floor_pv_usd(state, t);
            if floor_pv > 0.0 {
                let balance = view.portfolio().balance_f64().max(1.0);
                let bump = (k * (floor_pv / balance)) as f32;
                for act in actions.iter_mut() {
                    // TPAW emits an empty `per_account` map ("apply
                    // stock_fraction uniformly"), so bumping the aggregate
                    // fraction is sufficient and complete.
                    if let Action::Allocation(d) = act {
                        d.stock_fraction = (d.stock_fraction + bump).clamp(0.0, 1.0);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use portfolio::{AccountHoldings, Holdings};
    use rust_decimal::Decimal;
    use std::collections::BTreeMap;

    /// A two-account portfolio with the given balances (empty lots — only the
    /// per-account `balance()` matters to the funding clamp).
    fn two_account_ps(bal_a: i64, bal_b: i64) -> PortfolioState {
        let mk = |bal: i64| AccountHoldings {
            balance: Currency::<USD>::new(Decimal::from(bal)),
            lots: Vec::new(),
        };
        let mut per_account = BTreeMap::new();
        per_account.insert(domain::id::AccountId::new(), mk(bal_a));
        per_account.insert(domain::id::AccountId::new(), mk(bal_b));
        PortfolioState::from_holdings(&Holdings { per_account })
    }

    #[test]
    fn funded_premium_clamps_to_chosen_account_when_premium_exceeds_it() {
        // Two $500k accounts ($1M total). A $900k premium can only draw $500k
        // from the single chosen funding account, so the annuity must be priced
        // off $500k — pricing off $900k credits a payout never paid for (yq8k.4).
        let ps = two_account_ps(500_000, 500_000);
        assert_eq!(funded_premium(&ps, 900_000.0), 500_000.0);
    }

    #[test]
    fn funded_premium_is_full_premium_when_it_fits() {
        let ps = two_account_ps(500_000, 500_000);
        assert_eq!(funded_premium(&ps, 300_000.0), 300_000.0);
    }

    /// A single-life policy purchased at month 120, horizon 720 months.
    fn single_life_policy(k: f64) -> AnnuityPolicy {
        let mortality = Arc::new(
            MortalitySampler::load_default(events::SamplerId("floor-pv-test".into()))
                .expect("default mortality sampler loads"),
        );
        let member = AnnuitantMember {
            id: MemberId::new(),
            sex: Sex::Male,
            dob: Date::from_ymd(1980, 1, 1).unwrap(),
            multiplier: 1.0,
        };
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        AnnuityPolicy::new(
            vec![member],
            0.5,
            120,
            SpiaProduct::Nominal,
            0.06,
            0.04,
            0.0,
            mortality,
            start,
            720,
            CurrencyFacet::Usd,
            k,
        )
    }

    /// ADR 0083 liability-matched sizing: `premium_for_payout` is the exact
    /// inverse of `price` at a given rate — pricing the premium it returns
    /// recovers the target payout `c` (up to f64 round-off). This is the math the
    /// annuitize-the-floor strategy relies on to size both the fenced
    /// `legacy_target` and the `t*` premium to a target floor.
    #[test]
    fn premium_for_payout_inverts_price() {
        let policy = single_life_policy(0.0);
        let t_star = policy.purchase_timestamp();
        let r = policy.r_nom_annual;
        for c in [500.0_f64, 3_000.0, 12_345.6] {
            let premium = policy.premium_for_payout_at_rate(c, r);
            assert!(premium > 0.0, "premium must be positive for c={c}");
            let c_back = policy.price(t_star, premium, r);
            assert!(
                (c_back - c).abs() / c < 1e-9,
                "price(premium_for_payout(c)) must recover c: c={c} got {c_back}"
            );
        }
        // A non-positive target prices to no premium.
        assert_eq!(policy.premium_for_payout(0.0), 0.0);
    }

    #[test]
    fn remaining_floor_pv_zero_before_purchase_and_without_payout() {
        let policy = single_life_policy(1.0);
        let state = AnnuityPathState::default();
        let m48 = Timestamp::from_date(Date::from_ymd(2030, 1, 1).unwrap()); // m=48 < 120
        // No solved payout yet → 0 regardless of month.
        assert_eq!(policy.remaining_floor_pv_usd(&state, m48), 0.0);
        // Even with a payout, before the purchase month the floor PV is 0.
        state.solved_payout_usd.set(1_000.0);
        assert_eq!(policy.remaining_floor_pv_usd(&state, m48), 0.0);
    }

    #[test]
    fn remaining_floor_pv_positive_and_decreasing_after_purchase() {
        let policy = single_life_policy(1.0);
        let state = AnnuityPathState::default();
        state.solved_payout_usd.set(1_000.0); // $1k/mo nominal
        let t_star = Timestamp::from_date(Date::from_ymd(2036, 1, 1).unwrap()); // m=120
        let t_later = Timestamp::from_date(Date::from_ymd(2046, 1, 1).unwrap()); // m=240
        let pv_star = policy.remaining_floor_pv_usd(&state, t_star);
        let pv_later = policy.remaining_floor_pv_usd(&state, t_later);
        // PV of a $1k/mo life annuity over ~50yr horizon is many tens of $k.
        assert!(pv_star > 50_000.0, "pv_star too small: {pv_star}");
        // Fewer remaining payments + mortality + discounting ⇒ strictly smaller.
        assert!(
            pv_later > 0.0 && pv_later < pv_star,
            "expected 0 < {pv_later} < {pv_star}"
        );
    }
}
