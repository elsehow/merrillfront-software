//! `LifeInsurancePolicy` — the composable life-insurance cash-mechanics
//! component (zrxu, ADR 0058 + ADR 0051).
//!
//! A `Strategy` component (NEVER folds — composed under [`WithLifeInsurance`],
//! the base owns the single fold). It is a PURE L3 overlay (ADR 0051 §2): it
//! does NOT touch the demand schedule, the income stream, or the allocation, so
//! it composes cleanly onto ANY base — including the Das DP lattice (unlike the
//! annuity, whose payout perturbs the income the lattice bakes in). Each turn:
//!
//! 1. **While the policy is in force** (the insured is alive AND, for Term,
//!    `m < term_months`): emit the level **premium** as an
//!    `Action::ExogenousDebit { InsurancePremium }` — a recurring external
//!    charge applied POST-fold (the L3 seam), so the strategy's frictionless
//!    wealth math never sees it (ADR 0051 §2/§3).
//! 2. **In the insured's death month**: the month was decided with the
//!    insured alive (premium charged, the policy in force); once the step has
//!    drawn the death it asks what the death brings (`events_bring`), and the
//!    policy pays the **death benefit** as an
//!    `Action::ExogenousCredit { InsuranceProceeds }` — a tax-free dollar inflow
//!    applied POST-fold at step 5, before the tax debit (ADR 0051 §4). For Term,
//!    only if death is within the term; after the term the policy has lapsed and
//!    pays nothing.
//!
//! With `coverage == 0` the composition does not even construct a
//! `LifeInsurancePolicy` (the composition struct holds
//! `Option<LifeInsurancePolicy>`), so no `Action` is emitted and the path is
//! byte-identical to the bare base.
//!
//! **Scope (zrxu):** cash mechanics ONLY. Premium DERIVED from mortality × a
//! calibration factor (`pricing`), NOT a BO dim. No cash-value accumulation (the
//! `{premium out, benefit in}` model; the deferred exempt-policy cash value is
//! absorbed into the permanent factor — a documented simplification).

use std::cell::Cell;
use std::sync::Arc;

use domain::currency::{Currency, USD};
use domain::id::{AccountId, MemberId};
use domain::sex::Sex;
use domain::time::{Date, Timestamp};
use events::StrategyId;
use sim::action::{Action, ActionKind, ExogenousCreditKind, ExogenousDebitKind};
use sim::mortality::MortalitySampler;
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;
use std::collections::BTreeMap;

use super::product::LifeProduct;
use sim::StrategyView;

/// Sub-cent threshold (half a cent) below which a monthly CV `net` emits NO
/// delta (7iky). At the crossover month where `net = premium − coi + interest`
/// passes through zero, this suppresses a spurious zero-amount accretion credit
/// or sub-cent draw debit, keeping the per-kind log event stream audit-clean
/// (Task 7 counts `CashValueAccretion` / `CashValueDraw` events).
const CV_DELTA_EPSILON: f64 = 0.005;

/// The insured member's static mortality metadata, captured at construction from
/// the household projection. The `multiplier` is the q_x scalar (household
/// select default / idiosyncratic override) threaded into `conditional_survival`.
#[derive(Debug, Clone, Copy)]
pub struct InsuredMember {
    pub id: MemberId,
    pub sex: Sex,
    pub dob: Date,
    pub multiplier: f64,
}

/// Per-path state: a one-shot guard so the proceeds credit fires EXACTLY once
/// (at the first turn the insured is found dead). The recurring premium needs no
/// guard — it is emitted every in-force turn by design. Interior mutability
/// mirrors the annuity's `AnnuityPathState` precedent.
#[derive(Debug, Default)]
pub struct LifePathState {
    paid_out: Cell<bool>,
    /// Lapse mechanic (g6cc) — same shape as the DI policy's. A premium-due
    /// month is UNPAID when no positively-funded account exists at `act`, or
    /// when the runner reported part of an emitted debit unpaid
    /// (`PortfolioState::unpaid_premiums_usd`). After
    /// [`LAPSE_AFTER_UNPAID_MONTHS`] consecutive unpaid premium-months the
    /// policy lapses for the rest of the path: no premium, and NO death
    /// benefit for a later death. No reinstatement is modeled.
    unpaid_premium_months: Cell<u32>,
    /// Whether the most recent `act` emitted a premium debit (classified
    /// paid/unpaid by the NEXT act off the runner's unpaid report).
    premium_due_last_turn: Cell<bool>,
    /// Sticky: the policy has lapsed.
    lapsed: Cell<bool>,
    /// The month the policy was last decided in force, with the insured
    /// alive at its opening: a death drawn in that month pays
    /// ([`Strategy::events_bring`]).
    covered: Cell<Option<u32>>,
    /// The cash-value movement decided for the `covered` month (`+` an
    /// accretion, `−` a draw, `0` none), so a death in it absorbs the cash
    /// value as it stands once the month's movements are made.
    cv_decided: Cell<f64>,
}

/// Consecutive unpaid premium-months after which the policy lapses (g6cc).
/// `2` ≈ the standard ~31-day grace period: the first unpaid month is grace
/// (a death during it still pays), the second lapses the policy.
const LAPSE_AFTER_UNPAID_MONTHS: u32 = 2;

/// The life-insurance cash-mechanics component. Carries the insured, the
/// coverage + product, and the fixed-at-construction pricing inputs (calibration
/// factor, `r̄_nom`, the mortality sampler for `conditional_survival`).
pub struct LifeInsurancePolicy {
    insured: InsuredMember,
    /// Coverage (death benefit) in dollars. `0` is short-circuited by the
    /// composition and never constructs this type.
    coverage: f64,
    product: LifeProduct,
    /// Product-specific calibration factor — a bare multiplier
    /// (`Calibration::{term,permanent}_life_factor`; term < 1, perm > 1).
    factor: f64,
    /// Nominal forward rate `r̄_nom = r̄_real + π̄` (bootstrap-mean, fixed at
    /// construction) — the pricing discount.
    r_nom_annual: f64,
    /// Mortality sampler for `conditional_survival` (shared; cheap to clone Arc).
    mortality: Arc<MortalitySampler>,
    /// Strategy path anchor — `act` computes `m = t.months_since(start_at)`.
    start_at: Timestamp,
    /// Sim horizon length in months (caps the Permanent pricing sum).
    horizon_months: u32,
    /// Pre-solved constant monthly premium (DERIVED at construction from
    /// coverage × NSP/ä × factor). Fixed for the policy's life.
    monthly_premium: f64,
    emits: Vec<ActionKind>,
}

impl LifeInsurancePolicy {
    /// Construct the component. The composition short-circuits `coverage <= 0`
    /// before constructing, so callers pass a positive coverage. Prices the
    /// premium once at construction off the insured's survival curve.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        insured: InsuredMember,
        coverage: f64,
        product: LifeProduct,
        factor: f64,
        r_nom_annual: f64,
        mortality: Arc<MortalitySampler>,
        start_at: Timestamp,
        horizon_months: u32,
    ) -> Self {
        let mut policy = Self {
            insured,
            coverage,
            product,
            factor,
            r_nom_annual,
            mortality,
            start_at,
            horizon_months,
            monthly_premium: 0.0,
            emits: vec![ActionKind::ExogenousDebit, ActionKind::ExogenousCredit],
        };
        policy.monthly_premium = policy.price();
        policy
    }

    /// The DERIVED constant monthly level premium (coverage × NSP/ä × factor),
    /// solved once at construction. Exposed for directional/magnitude probes that
    /// need the expected premium drag without re-deriving it.
    pub fn monthly_premium_for_test(&self) -> f64 {
        self.monthly_premium
    }

    /// Test accessor: the full-face cost-of-insurance at month offset `m`
    /// (`coverage · q_m`). Mirrors `monthly_premium_for_test` (not `#[cfg(test)]`
    /// so the integration-test crate, which links the non-test lib build, can
    /// call it); lets the 7iky premium-split / accumulation probes compute the
    /// expected CV delta from the policy's own survival curve without re-deriving
    /// `q_m`.
    pub fn coi_monthly_for_test(&self, m: u32) -> f64 {
        self.coi_monthly(m)
    }

    /// Test accessor: the one-month credited rate `(1 + r̄_nom)^(1/12) − 1`.
    pub fn credited_monthly_for_test(&self) -> f64 {
        self.credited_monthly()
    }

    /// Test accessor: the SIGNED CV delta amount this in-force month would emit
    /// for a CV balance of `cv_balance_now` at month offset `m`
    /// (`+` accretion / `−` draw), or `None` when the ε-guard suppresses it
    /// (`|net| < CV_DELTA_EPSILON`). Lets the 7iky ε-band probe assert the
    /// no-op-suppression directly by choosing a balance that puts `net` in the
    /// band, without depending on the natural trajectory reaching the crossover
    /// within the sim horizon. Computes the same `net = (premium − coi) +
    /// balance·credited` as `cv_in_force_delta`, then routes through `cv_delta`.
    pub fn cv_delta_amount_for_test(&self, cv_balance_now: f64, m: u32) -> Option<f64> {
        use rust_decimal::prelude::ToPrimitive;
        let coi = self.coi_monthly(m);
        let savings = self.monthly_premium - coi;
        let interest = cv_balance_now * self.credited_monthly();
        let net = savings + interest;
        // A throwaway account id — the test reads only the amount/sign.
        self.cv_delta(AccountId::new(), net)
            .map(|action| match action {
                Action::ExogenousCredit {
                    per_account_attribution,
                    ..
                } => per_account_attribution
                    .values()
                    .filter_map(|c| c.amount().to_f64())
                    .sum::<f64>(),
                Action::ExogenousDebit {
                    per_account_attribution,
                    ..
                } => -per_account_attribution
                    .values()
                    .filter_map(|c| c.amount().to_f64())
                    .sum::<f64>(),
                _ => unreachable!("cv_delta emits only ExogenousCredit/Debit"),
            })
    }

    /// The covered horizon in months: `years·12` for Term, the remaining sim
    /// horizon for Permanent (death-certain over a lifetime → NSP → discounted
    /// unity).
    fn cover_months(&self) -> usize {
        match self.product.term_months() {
            Some(t) => t.min(self.horizon_months) as usize,
            None => self.horizon_months as usize,
        }
    }

    /// The insured's single-life survival to month offset `k` from `start_at`,
    /// under the pricing assumptions (`conditional_survival`).
    fn survival_at(&self, k: usize) -> f64 {
        let start_ym = cashflow::schedule::YearMonth::from_date(self.start_at.date());
        let target = start_ym.add_months(k);
        self.mortality.conditional_survival(
            self.insured.sex,
            self.insured.dob,
            self.start_at,
            target,
            self.insured.multiplier,
        )
    }

    /// Price the constant monthly level premium for this policy (pure; uses the
    /// shared actuarial-PV kernel via `pricing::solve_level_premium`).
    fn price(&self) -> f64 {
        let survival = |k: usize| self.survival_at(k);
        let s_dyn: &crate::actuarial_pv::Survival = &survival;
        super::pricing::solve_level_premium(
            self.coverage,
            self.factor,
            s_dyn,
            self.r_nom_annual,
            self.cover_months(),
        )
    }

    /// Is the policy in force at month offset `m`? In force while the term has
    /// not elapsed (Term) / always (Permanent). The insured-alive check is the
    /// caller's (the premium only emits while alive).
    fn in_force_at(&self, m: u32) -> bool {
        match self.product.term_months() {
            Some(term) => m < term,
            None => true,
        }
    }

    /// Did the insured die within the covered horizon (so the benefit pays)?
    /// `death_month` is the offset of the death turn from `start_at`. For Term,
    /// the death must fall strictly before the term end; for Permanent the
    /// benefit always pays.
    fn benefit_pays(&self, death_month: u32) -> bool {
        match self.product.term_months() {
            Some(term) => death_month < term,
            None => true,
        }
    }

    /// Pick the FUNDING account for the premium debit — the shared mr9h
    /// picker: largest positively-funded taxable, then positively-funded any
    /// type; EXCLUDES overlay-managed accounts (the FX-hedge bucket) and
    /// non-USD native balances. `None` = "cannot pay", the lapse counter's
    /// signal (g6cc).
    fn funding_account(portfolio: &PortfolioState) -> Option<AccountId> {
        crate::funding::premium_funding_account(portfolio)
    }

    /// Pick the DEPOSIT account for the proceeds credit — the shared mr9h
    /// picker: largest taxable (REGARDLESS of balance — a death benefit must
    /// land even into a depleted estate), then any account; never an
    /// overlay-managed one.
    fn deposit_account(portfolio: &PortfolioState) -> Option<AccountId> {
        crate::funding::proceeds_deposit_account(portfolio)
    }

    /// Is the insured alive (per the live household snapshot)? At `act`, as the
    /// month opens; at `events_bring`, once the month's deaths are drawn.
    fn insured_alive<V: StrategyView>(&self, view: &V) -> bool {
        view.household()
            .alive_member_ids()
            .any(|id| id == self.insured.id)
    }

    /// Build the premium debit action (an L3 `ExogenousDebit{InsurancePremium}`
    /// attributing the monthly premium to the funding account).
    fn premium_debit(&self, account: AccountId) -> Action {
        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        attribution.insert(account, Currency::<USD>::from_f64(self.monthly_premium));
        Action::ExogenousDebit {
            per_account_attribution: attribution,
            kind: ExogenousDebitKind::InsurancePremium {
                coverage: Currency::<USD>::from_f64(self.coverage),
            },
        }
    }

    /// Build the proceeds credit action (an L3 `ExogenousCredit{InsuranceProceeds}`
    /// crediting the full coverage to the deposit account).
    fn proceeds_credit(&self, account: AccountId) -> Action {
        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        attribution.insert(account, Currency::<USD>::from_f64(self.coverage));
        Action::ExogenousCredit {
            per_account_attribution: attribution,
            kind: ExogenousCreditKind::InsuranceProceeds,
        }
    }

    // ---- 7iky: whole-life cash-value mechanics (spec §3) -------------------

    /// Is this a permanent policy with the cash-value model ENABLED? All CV logic
    /// is gated on this; a `Term` or cash-only `Permanent { cash_value: false }`
    /// policy emits NO CV delta (byte-identical to pre-7iky behavior).
    fn cash_value_enabled(&self) -> bool {
        matches!(self.product, LifeProduct::Permanent { cash_value: true })
    }

    /// The conditional one-month death probability at month offset `m`, from the
    /// policy's own survival curve: `q_m = 1 − S(m+1)/S(m)`. Guards `S(m) <= 0`
    /// (a degenerate late-life tail) → `q = 0`. Used to price the full-face
    /// cost-of-insurance (spec §3).
    fn q_at(&self, m: u32) -> f64 {
        let s_m = self.survival_at(m as usize);
        if s_m <= 0.0 {
            return 0.0;
        }
        let s_next = self.survival_at(m as usize + 1);
        (1.0 - s_next / s_m).clamp(0.0, 1.0)
    }

    /// The full-face cost-of-insurance at month offset `m`: `coverage · q_m`
    /// (the conservative spike choice — full-face, not net-amount-at-risk, so the
    /// CV under-builds, matching the model's over-pricing bias). Spec §3.
    fn coi_monthly(&self, m: u32) -> f64 {
        self.coverage * self.q_at(m)
    }

    /// The one-month credited rate from the policy's nominal annual rate:
    /// `(1 + r̄_nom)^(1/12) − 1`. The CV inside-buildup rate (reused `r̄_nom`,
    /// spec §3 — no new unsourced constant). Spec §3.
    fn credited_monthly(&self) -> f64 {
        (1.0 + self.r_nom_annual).powf(1.0 / 12.0) - 1.0
    }

    /// Locate the cash-value account in the portfolio: the (deterministic-first)
    /// account whose `account_type == AccountType::InsuranceCashValue`. `None`
    /// when no CV account is declared (the graceful-degrade path — every
    /// household but the experimental one in Task 5). Tie-break by `AccountId`
    /// (the `accounts()` iterator is already `AccountId`-ordered).
    fn cv_account(portfolio: &PortfolioState) -> Option<AccountId> {
        use domain::account_type::AccountType;
        portfolio
            .accounts()
            .find(|(_, a)| a.account_type == AccountType::InsuranceCashValue)
            .map(|(id, _)| *id)
    }

    /// Build the CV delta action for `net` (= savings + interest) into the CV
    /// `account`: a `CashValueAccretion` CREDIT when `net >= 0`, else a
    /// `CashValueDraw` DEBIT of `-net` (the late-life self-funding draw, spec §3).
    ///
    /// Returns `None` when `|net| < ε` (`ε = CV_DELTA_EPSILON`, half a cent): at
    /// the crossover month where `net` passes through zero (the level premium
    /// stops covering the rising COI) a naive emit would produce a zero-amount
    /// credit or a sub-cent (e.g. −1e-12) draw. Suppressing the sub-ε band keeps
    /// the per-kind log event stream audit-clean — a count-based audit (Task 7)
    /// of `CashValueAccretion` / `CashValueDraw` events never tallies a spurious
    /// no-op movement. Mirrors `cv_absorb_at_death`'s non-positive-balance guard.
    fn cv_delta(&self, account: AccountId, net: f64) -> Option<Action> {
        if net.abs() < CV_DELTA_EPSILON {
            return None;
        }
        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        if net >= 0.0 {
            attribution.insert(account, Currency::<USD>::from_f64(net));
            Some(Action::ExogenousCredit {
                per_account_attribution: attribution,
                kind: ExogenousCreditKind::CashValueAccretion,
            })
        } else {
            attribution.insert(account, Currency::<USD>::from_f64(-net));
            Some(Action::ExogenousDebit {
                per_account_attribution: attribution,
                kind: ExogenousDebitKind::CashValueDraw,
            })
        }
    }

    /// Build the CV absorption debit at the insured's death: drain the CV account
    /// to zero (a `CashValueDraw` debit of its full balance once the month's
    /// `decided` movement is made, `+` an accretion, `−` a draw). The
    /// beneficiary receives the face only (the existing proceeds credit), never
    /// face + CV (spec §3). `None` if no CV account / a zero balance (nothing to
    /// drain).
    fn cv_absorb_at_death(portfolio: &PortfolioState, decided: f64) -> Option<Action> {
        let id = Self::cv_account(portfolio)?;
        let balance = portfolio.account(&id)?.balance() + decided;
        if balance <= 0.0 {
            return None;
        }
        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        attribution.insert(id, Currency::<USD>::from_f64(balance));
        Some(Action::ExogenousDebit {
            per_account_attribution: attribution,
            kind: ExogenousDebitKind::CashValueDraw,
        })
    }

    /// The CV delta to emit this in-force, insured-alive turn at month offset
    /// `m`. `None` unless the CV model is enabled AND a CV account exists (and the
    /// `net` is outside the sub-ε no-op band — see `cv_delta`). Spec §3:
    /// `savings = premium − coi`, `interest = cv_balance · credited_monthly`,
    /// `net = savings + interest`; conservation: net-worth change this month =
    /// funding(−premium) + CV(+net) = −coi + interest.
    ///
    /// `cv_balance_now` is the LIVE CV balance read this turn, so a PRIOR-turn
    /// draw (the base strategy's sequencer pulling from the CV account) is
    /// reflected in the interest term. A SAME-turn base draw is NOT: `act()` runs
    /// before the base's `fold_portfolio` (ADR 0051 step 3 precedes step 4), so
    /// the interest is computed on the pre-withdrawal balance. This is an accepted
    /// monthly-model simplification — the inside-buildup is credited on the
    /// start-of-month balance — and is currently unexercised besides: the CV
    /// account is not in the base demand schedule, so no same-turn base draw fires
    /// against it in the spike.
    fn cv_in_force_delta(&self, portfolio: &PortfolioState, m: u32) -> Option<Action> {
        if !self.cash_value_enabled() {
            return None;
        }
        let id = Self::cv_account(portfolio)?;
        let cv_balance_now = portfolio.account(&id)?.balance();
        let coi = self.coi_monthly(m);
        let savings = self.monthly_premium - coi;
        let interest = cv_balance_now * self.credited_monthly();
        let net = savings + interest;
        self.cv_delta(id, net)
    }
}

impl Strategy for LifeInsurancePolicy {
    type PathState = LifePathState;

    fn id(&self) -> StrategyId {
        StrategyId(format!("life_policy_{}", self.product.label()).into())
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> Self::PathState {
        LifePathState::default()
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        // Once the benefit has paid, the policy is settled — emit nothing more
        // (no premium after death, no double payout).
        if state.paid_out.get() {
            return Vec::new();
        }

        // g6cc: a lapsed policy emits nothing — no premium, and no death
        // benefit for a death after the lapse.
        if state.lapsed.get() {
            return Vec::new();
        }
        // Settle LAST turn's emitted premium off what the runner reported
        // unpaid (the accounts that may pay a premium held too little). Runs
        // BEFORE the death branch: a death in the month the grace period
        // expires is post-grace — denied; a death during the first unpaid
        // (grace) month still pays.
        if state.premium_due_last_turn.get() {
            state.premium_due_last_turn.set(false);
            if view.portfolio().state().unpaid_premiums_usd() > 0.0 {
                let n = state.unpaid_premium_months.get() + 1;
                state.unpaid_premium_months.set(n);
                if n >= LAPSE_AFTER_UNPAID_MONTHS {
                    state.lapsed.set(true);
                    return Vec::new();
                }
            } else {
                state.unpaid_premium_months.set(0);
            }
        }

        let m = t.months_since(self.start_at);

        // The insured died in an earlier month: the step paid what the policy
        // owed at the death (`events_bring`). Settled: no premium, no payout.
        if !self.insured_alive(view) {
            state.paid_out.set(true);
            return Vec::new();
        }

        // PREMIUM: the insured is alive and the policy is in force → charge the
        // recurring level premium (an L3 post-fold debit). Out of force (term
        // elapsed) → emit nothing (the policy has lapsed; no premium, no payout).
        let mut actions = Vec::new();
        state.cv_decided.set(0.0);
        if self.in_force_at(m) && self.monthly_premium > 0.0 {
            let portfolio_view = view.portfolio();
            let portfolio = portfolio_view.state();
            match Self::funding_account(portfolio) {
                Some(account) => {
                    actions.push(self.premium_debit(account));
                    // The NEXT act classifies this debit paid/unpaid off the
                    // runner's unpaid report (g6cc).
                    state.premium_due_last_turn.set(true);
                    // CASH VALUE (7iky): the premium debit is UNCHANGED (the full
                    // premium leaves the funding account); ADDITIONALLY the overlay
                    // splits it into COI (drag) + savings, credits the inside
                    // interest, and routes `net = savings + interest` to the CV
                    // account. Inert unless `perm-cv` AND a CV account is present.
                    if let Some(cv) = self.cv_in_force_delta(portfolio, m) {
                        state.cv_decided.set(match &cv {
                            Action::ExogenousCredit {
                                per_account_attribution,
                                ..
                            } => per_account_attribution
                                .values()
                                .map(|c| c.to_f64_lossy())
                                .sum(),
                            Action::ExogenousDebit {
                                per_account_attribution,
                                ..
                            } => -per_account_attribution
                                .values()
                                .map(|c| c.to_f64_lossy())
                                .sum::<f64>(),
                            _ => unreachable!("cv_delta emits only ExogenousCredit/Debit"),
                        });
                        actions.push(cv);
                    }
                }
                None => {
                    // g6cc: no positively-funded account — this premium-month
                    // is UNPAID right now (pre-g6cc the tier-3 any-balance
                    // fallback fired a debit that floored to nothing while the
                    // policy stayed in force).
                    let n = state.unpaid_premium_months.get() + 1;
                    state.unpaid_premium_months.set(n);
                    if n >= LAPSE_AFTER_UNPAID_MONTHS {
                        state.lapsed.set(true);
                        return Vec::new();
                    }
                }
            }
        }
        // Decided in force with the insured alive: a death drawn this month
        // pays (a death in the month the grace period expires has lapsed the
        // policy above; one during the first unpaid month still pays).
        state.covered.set(Some(m));
        actions
    }

    /// PROCEEDS: the insured died this month, the policy in force when the
    /// month was decided, and the benefit pays (Term: within the term;
    /// Permanent: always). The step pays the tax-free credit ONCE, and absorbs
    /// any cash value; the policy is settled, so no further premium or payout.
    fn events_bring<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        let m = t.months_since(self.start_at);
        if state.covered.get() != Some(m) || state.paid_out.get() || self.insured_alive(view) {
            return Vec::new();
        }
        state.paid_out.set(true);
        let portfolio_view = view.portfolio();
        let portfolio = portfolio_view.state();
        let mut actions = Vec::new();
        if self.benefit_pays(m) && self.coverage > 0.0 {
            // The benefit lands even into a DEPLETED estate (deposit_account
            // ignores the balance filter), so a death after years of draw
            // still pays.
            if let Some(account) = Self::deposit_account(portfolio) {
                actions.push(self.proceeds_credit(account));
            }
        }
        // ABSORPTION (7iky): drain any residual CV to zero — the face
        // (proceeds credit above) is paid, the CV is absorbed (never
        // face + CV). Gated on the CV model being enabled (`perm-cv`).
        if self.cash_value_enabled() {
            if let Some(absorb) = Self::cv_absorb_at_death(portfolio, state.cv_decided.get()) {
                actions.push(absorb);
            }
        }
        // Insured dead but no payout (term lapsed) or truly empty portfolio
        // (and no CV to absorb): emit nothing (and never pay/charge again).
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
        // Unreachable in composition: `WithLifeInsurance` delegates the single
        // fold to the BASE strategy and never calls the component's
        // `fold_portfolio`. Identity for trait-completeness / direct unit use.
        prior
    }
}

impl crate::overlay::OverlayPolicy for LifeInsurancePolicy {
    const ID_PREFIX: &'static str = "with_life";
    /// Pure cashflow/L3-seam policy — never wraps the fold.
    type FoldMemo = ();
}
