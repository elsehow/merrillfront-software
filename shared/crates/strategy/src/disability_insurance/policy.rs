//! `DisabilityInsurancePolicy` — the composable own-occ IDI cash-mechanics
//! component (b4su, ADR 0057 amendment + ADR 0051).
//!
//! A `Strategy` component (NEVER folds — composed under
//! [`WithDisabilityInsurance`](super::compose::WithDisabilityInsurance), the base
//! owns the single fold). It reaches the L1 cashflow ledger through
//! `Action::RegisterCashflowStream` (the runner synthesizes + folds at step 3c —
//! ADR 0057 + b4su amendment); the bead's "emits NO Action" framing predates the
//! discovery (ADR 0057 §Context) that a `Strategy` has no direct channel to write
//! the live cashflow ledger, so it reuses the annuity's registration seam,
//! generalized to either ledger side.
//!
//! Each turn, reading the disability state off the LOG (the sampler's emitted
//! salary `RecurringIncomeModified` / care-expense events — never the sampler's
//! private PathState):
//!
//! 1. **Premium (`ExogenousDebit{InsurancePremium}`):** while in-force (alive,
//!    pre-benefit-end-age) AND NOT on claim (waiver-of-premium — the premium stops
//!    while disabled past the elimination period), emit a post-fold wealth debit =
//!    the CONFIGURED monthly premium (vendored from `household.yaml`, ADR 0070),
//!    attributed to a funding account and FX-converted to USD at the turn's
//!    `SYNTH_CADUSD` level. This mirrors the LIFE-insurance premium
//!    (`life/policy.rs`): an insurance premium is a wealth OUTFLOW, not part of the
//!    essential consumption floor, so it drains wealth (costing the flex / bequest
//!    / net-worth tail) WITHOUT inflating the scorer's essential target.
//!
//!    **Why not an essential cashflow (ojva, 2026-06-08).** The original b4su
//!    design registered the premium as an `Out`/essential `RecurringExpenseStarted`
//!    to "cost essential-CVaR." That double-counted: the runner's
//!    `essential_per_month` (the scorer's essential TARGET) summed the synthesized
//!    premium, but the realized-essential side the scorer compares against is the
//!    base strategy's `Withdrawal.essential` (its frozen essential plan), which
//!    never sees the dynamically-registered premium — so `essential_shortfall +=
//!    premium` every in-force month produced an affordability-INDEPENDENT,
//!    FX-scaled floor present even with the
//!    disability hazard OFF. Routing the premium as an exogenous debit removes the
//!    phantom shortfall while keeping the (correct) wealth drain. ADR 0057
//!    amendment / ADR 0070.
//! 2. **Benefit (`In`):** paid by the step, once the month's onset or recovery
//!    is drawn (`events_bring`, after the month is decided): from the month the
//!    member is disabled PAST the elimination period, and pre-benefit-end-age,
//!    one forward income stream = the residual-scaled benefit
//!    (`DiTerms::scaled_benefit` off the configured ABSOLUTE `monthly_benefit`,
//!    the residual-rider mechanic), stopped on schedule in the month of
//!    recovery (no benefit the month the salary is restored).
//!
//! An owner with no `disability_insurance:` block gets no
//! `DisabilityInsurancePolicy` (the builder returns it out of the per-owner
//! `Vec`), so no `Action` is emitted and the path is byte-identical to the bare
//! base.
//!
//! **Tax:** the benefit is tagged `TaxFacet::TaxFree` at the runner today. The
//! configured `benefit_taxable` flag (employer-paid group LTD,
//! ITA 6(1)(f)) is carried on [`DiTerms`] but its tax treatment is a ground-up
//! tax-engine follow-up (ADR 0070), not half-wired here.
//!
//! **Scope:** cash mechanics only. The base strategy reacts to the policy ONLY
//! through the existing seams — the premium as a post-fold wealth debit (so it
//! reduces investable wealth the next turn, ojva) and the benefit as income
//! (`net_income_at_mfn`, ADR 0055). No DI-awareness in the allocation/withdrawal
//! math.

use std::cell::Cell;
use std::collections::BTreeMap;

use cashflow::schedule::YearMonth;
use cashflow::{Condition, StopReason};
use domain::currency::{CAD, Currency, USD};
use domain::id::{AccountId, MemberId, RecurringId};
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::StrategyId;
use sim::action::{
    Action, ActionKind, CashflowDirection, CashflowStreamRegistration, CashflowStreamStop,
    ExogenousDebitKind,
};
use sim::portfolio_state::PortfolioState;
use sim::strategy::Strategy;

use super::product::DiTerms;
use sim::StrategyView;

/// The current disability read for the insured at a turn — derived from the log.
#[derive(Debug, Clone, Copy)]
struct DisabledRead {
    /// The residual income-loss fraction of the active episode (the sampler's
    /// drawn `PercentIncrease(-loss)` on the salary stream).
    residual_loss_fraction: f64,
    /// Months elapsed since onset, INCLUSIVE of the current month (onset month =
    /// 1). The benefit pays once this exceeds the elimination period.
    months_disabled: u32,
}

/// Per-path state: the discovered salary stream + a one-time benefit-end-age
/// month cap. The disability state itself is read off the log each turn (not
/// cached), so the only mutable scratch is a cheap memo guard. Interior
/// mutability mirrors the annuity/life precedent.
#[derive(Debug)]
pub struct DiPathState {
    /// The insured's salary stream id (the key for reading onset/recovery off
    /// the log). `None` if the insured has no discovered earned stream → the
    /// policy is inert (no benefit base, no claim).
    ///
    /// **Cross-hazard limitation (cash-mechanics cut):** this is captured ONCE at
    /// `init_path` from the construction-time salary stream. A disability
    /// onsetting AFTER an unemployment restart — which the `UnemploymentSampler`
    /// (`nvf`) emits as a NEW `RecurringIncomeStarted` with a fresh `RecurringId`
    /// — would modify the new stream's id, invisible to this captured one, so the
    /// DI claim would not fire on that post-restart episode. Acceptable for the
    /// b4su cash-mechanics cut (single salary stream); cross-hazard salary-stream
    /// re-discovery is deferred.
    salary_id: Option<RecurringId>,
    /// Memo: whether the insured was found alive at the last `act()` (cheap; the
    /// premium/benefit both require the insured alive). Not load-bearing for
    /// correctness — recomputed each turn — but documents the per-path shape.
    _alive_memo: Cell<bool>,
    /// Lapse mechanic (g6cc). Pre-g6cc a broke household kept FULL coverage
    /// without paying — an optimistic DI bias exactly on the lower-tail paths
    /// where the interventions are scored. A premium-due month counts as
    /// UNPAID when (a) no positively-funded account exists at `act` (nothing
    /// to debit), or (b) a debit was emitted and the runner reported part of
    /// it unpaid: the accounts the funding policy lets pay held too little
    /// (`PortfolioState::unpaid_premiums_usd`). After
    /// [`LAPSE_AFTER_UNPAID_MONTHS`] consecutive unpaid premium-months the
    /// policy LAPSES for the rest of the path: no premium, no benefit — even
    /// for a later claim. No reinstatement is modeled. On-claim months charge
    /// no premium (waiver) and neither count nor reset.
    unpaid_premium_months: Cell<u32>,
    /// Whether the most recent `act` emitted a premium debit (so the NEXT act
    /// can classify it paid/unpaid off the runner's unpaid report).
    premium_due_last_turn: Cell<bool>,
    /// Sticky: the policy has lapsed (see `unpaid_premium_months`).
    lapsed: Cell<bool>,
    /// Edge-trigger state (mlmh / ADR 0095). Whether a benefit stream is LIVE —
    /// i.e. a forward `RecurringIncomeStarted` has been registered at on-claim
    /// onset and not yet stopped. Drives the transition logic: a not-on-claim →
    /// on-claim crossing registers the forward stream once; an on-claim →
    /// recovered (or benefit-end / death / lapse-while-on-claim) crossing fires
    /// the on-schedule `StopCashflowStream`. Replaces the level-triggered
    /// per-active-month one-month registration so TPAW's forward NPV anticipates
    /// the whole benefit (the mlmh defect: the realized benefit was never a
    /// forward stream).
    benefit_stream: Cell<Option<RecurringId>>,
}

/// Consecutive unpaid premium-months after which the policy lapses (g6cc).
/// `2` ≈ the standard ~31-day grace period: the first unpaid month is grace
/// (coverage continues), the second lapses the policy. A claim arising during
/// grace still pays; a claim after lapse does not.
const LAPSE_AFTER_UNPAID_MONTHS: u32 = 2;

/// The own-occ IDI cash-mechanics component. Carries the insured, the configured
/// product terms (absolute benefit + EP + benefit-end age + rider), and the
/// configured monthly premium — all vendored from `household.yaml` (ADR 0070).
pub struct DisabilityInsurancePolicy {
    insured: MemberId,
    terms: DiTerms,
    /// CONFIGURED constant monthly premium (the vendored price, ADR 0070), in the
    /// policy's native currency. Fixed for the policy's life; `0` ⇒ employer-paid
    /// (no household premium).
    monthly_premium: f64,
    /// Date of birth of the insured (for the benefit-end-age month cap).
    insured_dob: Date,
    /// Strategy path anchor — `act` computes `m = t.months_since(start_at)`.
    start_at: Timestamp,
    /// The denomination of the benefit + premium — inherited from the insured
    /// income's currency (pjhu). The MAGNITUDES are already in this native
    /// currency (they derive from `gross_monthly`, the income's native magnitude).
    /// For the BENEFIT it only TAGS the registration; the read-time CAD→USD
    /// conversion (`CashflowView`, ADR 0054) does the FX work. For the PREMIUM,
    /// now a USD `ExogenousDebit` with no read-boundary, the policy converts the
    /// native magnitude to USD at the turn's `SYNTH_CADUSD` level itself
    /// ([`Self::premium_in_usd`], the 7l0y annuity precedent).
    currency: domain::currency::CurrencyFacet,
    emits: Vec<ActionKind>,
}

impl DisabilityInsurancePolicy {
    /// Construct the component from the CONFIGURED product (ADR 0070): the
    /// vendored `terms` (absolute benefit + EP + benefit-end age + rider +
    /// taxability), the vendored `monthly_premium`, and the policy's native
    /// `currency`. No pricing — the premium is an input, not derived. The builder
    /// omits an owner with no config block, so callers pass a real product.
    pub fn new(
        insured: MemberId,
        insured_dob: Date,
        terms: DiTerms,
        monthly_premium: f64,
        start_at: Timestamp,
        currency: domain::currency::CurrencyFacet,
    ) -> Self {
        Self {
            insured,
            terms,
            monthly_premium,
            insured_dob,
            start_at,
            currency,
            // The benefit registers a forward L1 income stream at on-claim onset
            // (`RegisterCashflowStream`) and stops it on-schedule at recovery
            // (`StopCashflowStream`, mlmh / ADR 0095); the premium is a post-fold
            // wealth debit (`ExogenousDebit`, ojva). A policy may emit any of
            // these on a given turn, so it advertises all three.
            emits: vec![
                ActionKind::RegisterCashflowStream,
                ActionKind::StopCashflowStream,
                ActionKind::ExogenousDebit,
            ],
        }
    }

    /// The CONFIGURED constant monthly premium the policy CHARGES each in-force,
    /// not-on-claim month. Exposed for the non-vacuous magnitude probe (assert
    /// what production charges, NOT any `/N` — the zrxu 12× lesson).
    pub fn monthly_premium_for_test(&self) -> f64 {
        self.monthly_premium
    }

    /// The CONFIGURED absolute monthly benefit on the policy's terms. Exposed for
    /// the vgthrv diag-builder tests (assert the `zero_benefit` transform landed).
    pub fn monthly_benefit_for_test(&self) -> f64 {
        self.terms.monthly_benefit
    }

    /// The month offset (from `start_at`) at which the benefit + premium stop —
    /// the first month the insured is at/after `benefit_to_age`. Computed from
    /// the dob so a `benefit_to_age` of 65 stops at the 65th-birthday month.
    fn benefit_end_offset(&self) -> u32 {
        let start_ym = YearMonth::from_date(self.start_at.date());
        // The dob anniversary at `benefit_to_age`.
        let end_year = self.insured_dob.year() + self.terms.benefit_to_age as i32;
        let end_ym = YearMonth::new(end_year, self.insured_dob.month()).unwrap();
        months_between(start_ym, end_ym)
    }

    /// Is the insured alive this turn (per the live household snapshot, folded at
    /// step 1 before `act()` at step 3)?
    fn insured_alive<V: StrategyView>(&self, view: &V) -> bool {
        view.household()
            .alive_member_ids()
            .any(|id| id == self.insured)
    }

    /// Read the insured's current disability state off the LOG, via the
    /// shared income seam ([`sim::income_seam::live_salary_read`]) — the SAME
    /// fold the disability and unemployment samplers read, so the claim
    /// signal can never desync from the salary-stream identity (prv4). The
    /// in-force loss is member-level and id-independent: an onset emitted on
    /// a pre-restart stream id and a recovery emitted on the restarted id
    /// both register (pre-prv4 this read pinned the init-path id, so a
    /// recovery on a restarted stream never closed the claim).
    ///
    /// Returns `None` if not currently disabled.
    fn disabled_read<V: StrategyView>(&self, view: &V, now: YearMonth) -> Option<DisabledRead> {
        let now_date = Date::from_ymd(now.year(), now.month(), 1)
            .expect("YearMonth yields a valid first-of-month");
        let read = view.live_salary(self.insured, now_date)?;
        let residual_loss_fraction = read.in_force_loss?;
        let onset_ym = YearMonth::from_date(read.in_force_since?);
        if onset_ym > now {
            return None; // defensive; events are emitted in time order
        }
        Some(DisabledRead {
            residual_loss_fraction,
            // Inclusive month count: onset month is month 1.
            months_disabled: months_between(onset_ym, now) + 1,
        })
    }

    /// Mint the path-local benefit stream id for an onset at month offset `m`
    /// (mlmh / ADR 0095). Deterministic + path-local (keyed off the per-path
    /// `seed` and the onset turn `m`), so the recovery turn can reference the
    /// same handle and the path stays byte-reproducible. `m` is the on-claim
    /// onset offset, unique within a path's claim sequence (a recovery must
    /// intervene before another onset can re-cross), so distinct claims get
    /// distinct ids. Disjoint from the runner's event-id space (a `RecurringId`
    /// vs an `EventId`) and from any single path's other registrations.
    fn benefit_stream_id(seed: u64, m: u32) -> RecurringId {
        RecurringId::from_path_local(seed, m as u64)
    }

    /// Build the FORWARD benefit registration at on-claim onset (mlmh / ADR
    /// 0095). ONE stream running from `t` to the contract benefit-end age, so
    /// TPAW's forward NPV anticipates the full benefit over the claim — replacing
    /// the per-active-month one-month re-registration. `payout_months` runs from
    /// this turn's payout (the runner starts the stream at `purchase_month + 1`,
    /// so anchor `purchase_month` at `t − 1` and the first payout lands at `t`)
    /// out to the benefit-end-age month — NEVER to a months-to-recovery count
    /// (the clairvoyance trap: the recovery date is fired separately, on
    /// schedule, by [`Self::benefit_stop`]). `stream_id` names the synthesized
    /// stream so that on-schedule stop can truncate it.
    ///
    /// `amount` is the (already-real, native-currency) residual-scaled monthly
    /// benefit, constant over the claim (the residual is drawn once per episode).
    fn forward_benefit_registration(
        &self,
        t: Timestamp,
        m: u32,
        amount: f64,
        category: String,
        stream_id: RecurringId,
    ) -> Action {
        let purchase_ym = YearMonth::from_date(t.date()).prev();
        let purchase_month = Date::from_ymd(purchase_ym.year(), purchase_ym.month(), 1)
            .expect("YearMonth yields a valid first-of-month");
        // Months from this turn's first payout out to the benefit-end-age month
        // (the policy contract). `benefit_end_offset()` is the first month the
        // insured is at/after `benefit_to_age`; the stream pays `[t, end)`, i.e.
        // `benefit_end_offset() - m` months (≥ 1 — `act` returns early once
        // `m >= benefit_end_offset()`, so onset never crosses at/after the end).
        let payout_months = self.benefit_end_offset().saturating_sub(m).max(1);
        Action::RegisterCashflowStream(CashflowStreamRegistration {
            direction: CashflowDirection::In,
            essential: false,
            member: self.insured,
            condition: Condition::MemberAlive(self.insured),
            purchase_month,
            nominal_at_purchase: Currency::<USD>::new(
                rust_decimal::Decimal::from_f64_retain(amount)
                    .unwrap_or(rust_decimal::Decimal::ZERO),
            ),
            // Flat real benefit over the claim: no escalator, no deflation. The
            // residual is constant per episode (drawn once), so a single
            // constant-real forward stream is faithful — no change-points.
            escalator_annual: 0.0,
            expected_inflation_annual: 0.0,
            payout_months,
            category,
            // Disability-insurance streams are not a non-qualified annuity: no
            // investment-in-contract basis, no exclusion ⇒ no taxable split (n4fo).
            investment_in_contract: Currency::<USD>::new(rust_decimal::Decimal::ZERO),
            exclusion_fraction: 0.0,
            // The benefit inherits the insured income's currency (pjhu): its
            // magnitude is already native, so this only TAGS the registration;
            // the read-time CAD→USD conversion does the FX.
            currency: self.currency,
            // mlmh / ADR 0095: name the stream so the recovery turn's
            // `StopCashflowStream` can truncate it on schedule.
            stream_id: Some(stream_id),
        })
    }

    /// Build the on-schedule benefit STOP (mlmh / ADR 0095) — fired the turn the
    /// insured recovers (loss clears), or the benefit otherwise ends (death /
    /// lapse while on claim; the benefit-end-age boundary is handled by the
    /// early return in `act`). Truncates the forward stream `stream_id` from
    /// this turn onward via the runner's stop seam — the exact mirror of the
    /// sampler's on-schedule salary restore at recovery (no recovery date in the
    /// forward view).
    fn benefit_stop(stream_id: RecurringId, reason: StopReason) -> Action {
        Action::StopCashflowStream(CashflowStreamStop {
            stream_id,
            direction: CashflowDirection::In,
            reason,
        })
    }

    /// The monthly premium in USD at turn `t` (ojva). The configured
    /// `monthly_premium` is in the policy's native currency; when that is `Cad`,
    /// convert it to the ledger numéraire at THIS turn's `SYNTH_CADUSD` level —
    /// the same per-turn rate the retired cashflow path's read boundary applied,
    /// so the wealth drain re-prices per path instead of carrying a phantom
    /// USD-fixed magnitude (mirrors the 7l0y annuity conversion). A `Usd` policy
    /// (or a fixture with no `SYNTH_CADUSD` leg → identity fallback) passes the
    /// magnitude through unchanged.
    fn premium_in_usd<V: StrategyView>(&self, view: &V) -> f64 {
        use domain::currency::CurrencyFacet;
        use rust_decimal::prelude::ToPrimitive;
        if self.currency != CurrencyFacet::Cad {
            return self.monthly_premium;
        }
        let Some(level) = view
            .market()
            .latest_return_f64(&Symbol::new("SYNTH_CADUSD"))
        else {
            // No FX series (degenerate fixture): treat the magnitude as already in
            // the numéraire. Documented fallback; never on a real bootstrap path.
            return self.monthly_premium;
        };
        let level_dec =
            rust_decimal::Decimal::from_f64_retain(level).unwrap_or(rust_decimal::Decimal::ZERO);
        let rate = tax::fx::cad_to_usd_rate_from_level(level_dec);
        let cad = rust_decimal::Decimal::from_f64_retain(self.monthly_premium)
            .unwrap_or(rust_decimal::Decimal::ZERO);
        tax::fx::cad_to_usd_at(Currency::<CAD>::new(cad), rate)
            .amount()
            .to_f64()
            .unwrap_or(self.monthly_premium)
    }

    /// Pick the FUNDING account for the premium debit: the largest positive-balance
    /// taxable account, falling back to the largest positive account of any type,
    /// among those the funding policy lets pay. The runner draws on the others
    /// for what it cannot pay. Deterministic tie-break by `AccountId`. Mirrors
    /// the life-insurance premium's funding pick (`life/policy.rs`).
    fn funding_account(portfolio: &PortfolioState) -> Option<AccountId> {
        // mr9h: one shared picker across annuity/life/DI — excludes
        // overlay-managed accounts (the FX-hedge bucket) and non-USD native
        // balances; positively-funded taxable, then positively-funded any
        // type; `None` = "cannot pay" (feeds the g6cc lapse counter).
        crate::funding::premium_funding_account(portfolio)
    }

    /// Build the premium debit (an L3 post-fold `ExogenousDebit{InsurancePremium}`,
    /// ojva) charging `premium_usd` to `account`. The `coverage` audit field
    /// carries the configured absolute monthly benefit (the DI analogue of the
    /// life policy's face) in the policy's native magnitude — recorded only for
    /// audit; the runner debits the attribution dollars and emits no `TaxPaid`.
    fn premium_debit(&self, account: AccountId, premium_usd: f64) -> Action {
        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        attribution.insert(account, Currency::<USD>::from_f64(premium_usd));
        Action::ExogenousDebit {
            per_account_attribution: attribution,
            kind: ExogenousDebitKind::InsurancePremium {
                coverage: Currency::<USD>::from_f64(self.terms.monthly_benefit),
            },
        }
    }
}

/// Months from `a` to `b` (b − a), saturating at 0 if `b` precedes `a`.
fn months_between(a: YearMonth, b: YearMonth) -> u32 {
    let am = a.year() * 12 + (a.month() as i32 - 1);
    let bm = b.year() * 12 + (b.month() as i32 - 1);
    (bm - am).max(0) as u32
}

impl Strategy for DisabilityInsurancePolicy {
    type PathState = DiPathState;

    fn id(&self) -> StrategyId {
        StrategyId(format!("disability_insurance_policy_{}", self.terms.label()).into())
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, view: &V, _seed: u64) -> Self::PathState {
        // Discover the insured's salary stream id (the key for the disabled read)
        // via the shared income seam — the SAME discovery the disability sampler
        // uses. (The benefit is an absolute configured amount, so no gross is
        // captured; the salary stream is read only for the onset/recovery signal.)
        let salary_id = view
            .member_salary_streams()
            .get(&self.insured)
            .map(|s| s.id);
        DiPathState {
            salary_id,
            _alive_memo: Cell::new(true),
            unpaid_premium_months: Cell::new(0),
            premium_due_last_turn: Cell::new(false),
            lapsed: Cell::new(false),
            benefit_stream: Cell::new(None),
        }
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        // Inert if the insured has no discovered salary stream (no claim signal).
        let Some(salary_id) = state.salary_id else {
            return Vec::new();
        };
        // Dead insured → policy lapses (no premium, no benefit).
        if !self.insured_alive(view) {
            state._alive_memo.set(false);
            return Vec::new();
        }
        state._alive_memo.set(true);

        let m = t.months_since(self.start_at);
        // Past the benefit-end age → policy retired (no premium, no benefit).
        if m >= self.benefit_end_offset() {
            return Vec::new();
        }

        // g6cc: a lapsed policy emits nothing for the rest of the path.
        if state.lapsed.get() {
            return Vec::new();
        }
        // Settle LAST turn's emitted premium off what the runner reported
        // unpaid: the accounts that may pay a premium held too little — count
        // it; nothing unpaid means it cleared — reset the consecutive counter.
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

        // On-claim at the month's opening = disabled PAST the elimination
        // period through the month before (the benefit is paying): the premium
        // is waived. The month's own onset or recovery is drawn after this
        // decision; the benefit follows it at the step (`events_bring`).
        let now = YearMonth::from_date(t.date());
        let _ = salary_id; // presence-gate only: no salary stream, no claim signal
        let on_claim = self
            .disabled_read(view, now)
            .map(|d| d.months_disabled > self.terms.elimination_months)
            .unwrap_or(false);

        let mut actions = Vec::new();

        // PREMIUM (`ExogenousDebit{InsurancePremium}`, ojva): charge while
        // in-force AND NOT on claim (waiver-of-premium — the premium stops while
        // the benefit is paying). The elimination-period months ARE charged
        // (waiver kicks in with the benefit, after EP) — a documented
        // simplification (b4su / ADR amendment). A post-fold wealth debit, NOT an
        // essential cashflow expense: it drains wealth (costing the flex / bequest
        // / net-worth tail) without inflating the scorer's essential target (the
        // ojva double-count fix; mirrors the life-insurance premium). With no
        // funded account the portfolio is empty — emit nothing (the debit would be
        // a no-op floored at zero).
        if !on_claim && self.monthly_premium > 0.0 {
            let portfolio_view = view.portfolio();
            match Self::funding_account(portfolio_view.state()) {
                Some(account) => {
                    let premium_usd = self.premium_in_usd(view);
                    actions.push(self.premium_debit(account, premium_usd));
                    // The NEXT act classifies this debit paid/unpaid off the
                    // runner's unpaid report (g6cc).
                    state.premium_due_last_turn.set(true);
                }
                None => {
                    // g6cc: no positively-funded account — this premium-month
                    // is UNPAID right now (pre-g6cc the policy silently stayed
                    // in force; the tier-3 any-balance fallback also let the
                    // debit fire against a zero account and floor to nothing).
                    let n = state.unpaid_premium_months.get() + 1;
                    state.unpaid_premium_months.set(n);
                    if n >= LAPSE_AFTER_UNPAID_MONTHS {
                        state.lapsed.set(true);
                        return Vec::new();
                    }
                }
            }
        }

        actions
    }

    /// BENEFIT (`In`), edge-triggered (mlmh / ADR 0095), paid by the step: once
    /// the month's onset or recovery is drawn, the claim it brings starts or
    /// stops the benefit stream this month. The benefit is ONE forward stream
    /// registered at the on-claim ONSET (running to the contract benefit-end
    /// age, so TPAW's forward NPV anticipates the whole benefit) and STOPPED on
    /// schedule at recovery: no recovery date ever enters the forward view, and
    /// no decision reads the month's own disability.
    fn events_bring<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        // Inert if the insured has no discovered salary stream (no claim
        // signal); a dead insured's stream stops by its `MemberAlive`
        // condition; past the benefit-end age, or lapsed, nothing pays.
        if state.salary_id.is_none() || !self.insured_alive(view) || state.lapsed.get() {
            return Vec::new();
        }
        let m = t.months_since(self.start_at);
        if m >= self.benefit_end_offset() {
            return Vec::new();
        }
        let now = YearMonth::from_date(t.date());
        let disabled = self.disabled_read(view, now);
        let on_claim = disabled
            .map(|d| d.months_disabled > self.terms.elimination_months)
            .unwrap_or(false);
        // `paying` = on-claim with a positive residual-scaled benefit (a
        // sub-floor / no-rider loss pays nothing; treat it as not-paying so no
        // empty stream is registered).
        let paying = on_claim
            && disabled
                .map(|d| self.terms.scaled_benefit(d.residual_loss_fraction) > 0.0)
                .unwrap_or(false);
        match (paying, state.benefit_stream.get()) {
            // not-on-claim → on-claim crossing: register the forward stream once.
            (true, None) => {
                let d = disabled.expect("paying implies disabled");
                let benefit = self.terms.scaled_benefit(d.residual_loss_fraction);
                let id = Self::benefit_stream_id(seed, m);
                state.benefit_stream.set(Some(id));
                vec![self.forward_benefit_registration(
                    t,
                    m,
                    benefit,
                    format!("di_benefit_{}", self.terms.label()),
                    id,
                )]
            }
            // on-claim → recovered crossing: the on-schedule stop truncates the
            // stream from this month, the month the salary is restored.
            (false, Some(id)) => {
                state.benefit_stream.set(None);
                vec![Self::benefit_stop(id, StopReason::RecoveredFromDisability)]
            }
            // on-claim, steady (the forward stream is live; the residual is
            // constant per episode), or not paying with no live stream.
            (true, Some(_)) | (false, None) => Vec::new(),
        }
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &Self::PathState,
        _actions: &[Action],
        _view: &V,
        _t: Timestamp,
    ) -> PortfolioState {
        // Unreachable in composition: `WithDisabilityInsurance` delegates the
        // single fold to the BASE strategy and never calls the component's
        // `fold_portfolio`. Identity for trait-completeness / direct unit use.
        prior
    }
}

impl crate::overlay::OverlayPolicy for DisabilityInsurancePolicy {
    const ID_PREFIX: &'static str = "with_disability_insurance";
    /// Pure L1-seam policy — never wraps the fold.
    type FoldMemo = ();
}
