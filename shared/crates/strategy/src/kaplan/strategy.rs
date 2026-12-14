//! `KaplanBudgetStrategy` — the Idzorek–Kaplan net-worth-amortization rule
//! as a budget-mode arm (ADR 0122, tk 7q3vr8).
//!
//! Per turn the strategy computes the model's optimal discretionary
//! consumption
//!
//! ```text
//! CD(t) = (F(t) + H(t) − L_ess(t)) / Δ(t)
//! ```
//!
//! and offers `CD(t)/12` to the plan's flex schedule as the month's FLEX
//! BUDGET: it funds the flex asks up to `min(asks, CD/12)`, the excess
//! stays invested (never off-scorecard spending — ADR 0093's zero
//! discretionary ceiling is honored by construction: `discretionary` is
//! always 0). The allocation action is the balance-sheet rule
//! `θ·W − β_HC·H + β_L·L` clipped onto the two-asset deck.
//!
//! `H`, `L_ess`, and `Δ` are path-independent (plan schedules × household
//! survival × calibration), so they precompute at construction; the
//! per-turn work is O(1). Only `F(t)` is path state.
//!
//! The month's FUNDING — the essential withdrawal, the flex ask, and the
//! income credit — is read LIVE from the view each turn (the v3.0.0
//! cashflow→score seam TPAW funds from: ADR 0055 income, ADR 0063
//! expenses-live), NOT from the construction-time vectors. A mid-path
//! registration (a housing purchase's carrying costs + mortgage streams,
//! ADR 0074 Decision 2; a sampler-emitted income change) is therefore
//! funded rather than silently shorted. The construction-time vectors
//! define only the BALANCE SHEET (H, L_ess, Δ — the CD budget and the
//! allocation), which deliberately does NOT reprice mid-path.

use std::collections::BTreeMap;
use std::sync::Arc;

use cashflow::{CashflowState, CashflowView, CategoryFacet, MfnWindow, YearMonth};
use domain::currency::{Currency, USD};
use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::{EventLog, SamplerId, StrategyId};
use market::MarketState;
use market::calibration::Calibration;
use preference::PreferenceSnapshot;
use sim::HouseholdSnapshot;
use sim::PortfolioState;
use sim::StrategyView;
use sim::TaxState;
use sim::account_routing::proportional_by_balance;
use sim::action::{Action, ActionKind, AllocationDecision, WithdrawalDecision};
use sim::horizon::horizon_from_log;
use sim::mortality::MortalitySampler;
use sim::optimizable::StrategyConstructionError;
use sim::portfolio_state::AccountFold;
use sim::strategy::{Strategy, StrategySeams};
use sim::view::SimView;

use super::math::{
    self, DerivedParams, arithmetic_sd_from_log_variance, consump_div_monthly, pdv_monthly,
};

/// The Kaplan dials that are NOT enumerated as arm variants. All defaulted
/// (workbook book-defaults; β_L = 0 treats the essential floor as
/// real-riskless, TIPS-like) and none are BO search dims in the vanilla
/// arm — overridable per trial for manual sensitivity runs only.
#[derive(Debug, Clone, Copy, serde::Deserialize)]
pub struct KaplanParams {
    /// Subjective time preference ρ (annual). Book default 2%.
    #[serde(default = "default_rho")]
    pub rho: f64,
    /// Elasticity of intertemporal substitution η. Book default 0.40.
    #[serde(default = "default_eta")]
    pub eta: f64,
    /// Human-capital equity beta (the sweep's second-dominant allocation
    /// knob after θ — ADR 0122 §2). Default 0.20.
    #[serde(default = "default_beta_hc")]
    pub beta_hc: f64,
    /// Essential-floor equity beta. Default 0 (real-riskless floor).
    #[serde(default)]
    pub beta_liab: f64,
}

fn default_rho() -> f64 {
    0.02
}
fn default_eta() -> f64 {
    0.40
}
fn default_beta_hc() -> f64 {
    0.20
}

impl Default for KaplanParams {
    fn default() -> Self {
        Self {
            rho: default_rho(),
            eta: default_eta(),
            beta_hc: default_beta_hc(),
            beta_liab: 0.0,
        }
    }
}

/// One month's decision — shared by `act` (Decimal action emission) and
/// `fold_portfolio` (f64-pure wealth step) so the two stay in lockstep.
struct MonthDecision {
    essential: f64,
    flex: f64,
    stock_fraction: f64,
}

pub struct KaplanBudgetStrategy {
    id: StrategyId,
    /// Risk-tolerance dial θ — FIXED per registry variant (ADR 0122 §3:
    /// enumerated {0.55, 0.75, 1.0}, never a trusted constant).
    pub theta: f64,
    params: KaplanParams,
    /// Derived calibration scalars (σ_SDF, kY, kC, h, g).
    pub derived: DerivedParams,
    pub start_at: Timestamp,
    pub horizon_months: usize,
    // Precomputed balance-sheet components + divisor per month. The plan
    // schedules (income/essential/flex) are consumed at construction to
    // build these and NOT retained — per-turn funding reads the live
    // schedule from the view (`live_triple`). Survival
    // (household joint `P(at least one member alive at m)`, via the
    // household mortality machinery — NOT the workbook's single-life
    // Gompertz, ADR 0122 §5) is folded into these at construction and
    // not retained.
    h_by_month: Vec<f64>,
    l_by_month: Vec<f64>,
    delta_by_month: Vec<f64>,
    emits: Vec<ActionKind>,
}

impl KaplanBudgetStrategy {
    /// Construct from already-extracted schedules + survival + calibration
    /// inputs. This is the seam the cross-check fixtures drive directly
    /// (they supply canned schedules/survival/rf/σ and compare the
    /// precomputed vectors); `from_plan` is the production path.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        id: StrategyId,
        theta: f64,
        params: KaplanParams,
        rf: f64,
        sigma_stocks: f64,
        income_by_month: Vec<f64>,
        essential_by_month: Vec<f64>,
        flex_by_month: Vec<f64>,
        surv: Vec<f64>,
        start_at: Timestamp,
    ) -> Self {
        let m = income_by_month.len();
        assert_eq!(essential_by_month.len(), m);
        assert_eq!(flex_by_month.len(), m);
        assert_eq!(surv.len(), m);
        let derived = math::derive_params(
            rf,
            sigma_stocks,
            theta,
            params.rho,
            params.eta,
            params.beta_hc,
            params.beta_liab,
        );
        let h_by_month: Vec<f64> = (0..m)
            .map(|t| pdv_monthly(&income_by_month, t, derived.k_y, &surv))
            .collect();
        let l_by_month: Vec<f64> = (0..m)
            .map(|t| pdv_monthly(&essential_by_month, t, derived.k_c, &surv))
            .collect();
        let delta_by_month: Vec<f64> = (0..m)
            .map(|t| consump_div_monthly(t, params.eta, derived.g, derived.h, &surv))
            .collect();
        Self {
            id,
            theta,
            params,
            derived,
            start_at,
            horizon_months: m,
            h_by_month,
            l_by_month,
            delta_by_month,
            emits: vec![ActionKind::Withdrawal, ActionKind::Allocation],
        }
    }

    /// Production construction: schedules from the plan's cashflow events
    /// (the `PlanScheduleWithdrawal` extraction pattern), survival from the
    /// household members + the default mortality table (the annuity-arm
    /// pattern), rf + equity vol from the pinned calibration snapshot
    /// (ADR 0122 §4 — honors `--calibration_toml`; the workbook CMAs are
    /// NOT imported).
    pub fn from_plan(
        id: StrategyId,
        theta: f64,
        params: KaplanParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        // Minimal SimView — same pattern as PlanScheduleWithdrawal::from_params.
        let portfolio = PortfolioState::default();
        let market_state = MarketState::empty();
        let cashflow = CashflowState::from_log(plan);
        let household = HouseholdSnapshot::from_log(plan).map_err(|e| {
            StrategyConstructionError::BuildFailed(format!("household projection: {e:?}"))
        })?;
        let horizon = horizon_from_log(plan);
        let tax = TaxState::default();
        let view = SimView::new(
            plan,
            &portfolio,
            &market_state,
            &cashflow,
            prefs,
            &household,
            &tax,
            &horizon,
        );

        let start_at = horizon.start_at;
        let start_date = start_at.date();
        let window_origin = YearMonth::new(start_date.year(), start_date.month())
            .expect("horizon start is a valid year-month");
        let horizon_months = horizon.len_months as usize;
        let window = MfnWindow::from_origin(window_origin, horizon_months);

        let cashflow_view = view.cashflow();
        let essential_by_month = cashflow_view.essential_per_month(window);
        let flex_by_month = cashflow_view.flex_per_month(window);
        let income_by_month =
            cashflow_view.sum_by_mfn(window, |f| f.facets.has(CategoryFacet::Income));

        let surv = household_joint_survival(&household, start_at, horizon_months)?;

        let cal = Calibration::active();
        // rf = the snapshot's TIPS-derived real bond return (the same safe
        // rate every other arm plans against); equity vol = the deck's
        // empirical log variance converted to the arithmetic SD the
        // workbook machinery consumes.
        let rf = cal.expected_annual_bonds as f64;
        let sigma_stocks = arithmetic_sd_from_log_variance(
            cal.expected_annual_stocks as f64,
            cal.annual_empirical_log_variance_stocks as f64,
        );

        Ok(Self::new(
            id,
            theta,
            params,
            rf,
            sigma_stocks,
            income_by_month,
            essential_by_month,
            flex_by_month,
            surv,
            start_at,
        ))
    }

    pub fn horizon_months(&self) -> usize {
        self.horizon_months
    }

    /// Precomputed balance-sheet vectors — exposed for the cross-check
    /// tests pinning them to the Python reference port.
    pub fn balance_sheet(&self) -> (&[f64], &[f64], &[f64]) {
        (&self.h_by_month, &self.l_by_month, &self.delta_by_month)
    }

    fn month_offset(&self, t: Timestamp) -> usize {
        crate::withdrawal::month_offset(self.start_at, t, self.horizon_months)
    }

    /// The model's optimal ANNUAL discretionary consumption rate at month
    /// `m` given financial wealth `f` — the number the fixtures pin.
    pub fn cd_annual(&self, f: f64, m: usize) -> f64 {
        let delta = self.delta_by_month[m];
        if delta <= 0.0 {
            return 0.0;
        }
        (f + self.h_by_month[m] - self.l_by_month[m]) / delta
    }

    /// LIVE per-turn (net income, essential, flexible) at month `m` in one
    /// schedule pass — the same batched read TPAW funds from
    /// ([`cashflow::CashflowView::income_essential_flex_by_mfn`]; ADR 0055
    /// income, ADR 0063 expenses-live). On a plan-only path each equals the
    /// construction-time extraction at `m`; when a stream registers mid-path
    /// (the housing overlay's carrying costs + mortgage, ADR 0074 Decision 2)
    /// the funding follows it. The balance sheet (H, L_ess, Δ) deliberately
    /// does not.
    fn live_triple(&self, cf: &CashflowView, m: usize) -> (f64, f64, f64) {
        let window = crate::withdrawal::single_month_window_at(self.start_at, m);
        let (mut inc, mut ess, mut flx) = ([0.0f64], [0.0f64], [0.0f64]);
        cf.income_essential_flex_by_mfn(window, &mut inc, &mut ess, &mut flx);
        (inc[0], ess[0], flx[0])
    }

    /// The per-turn decision given financial wealth `f` at month `m` and the
    /// month's live (essential, flex-ask) pair. `f_for_cap` is the wealth
    /// base for the affordability cap — `act` passes `f` (the view balance),
    /// `fold_portfolio` passes `f + live income` (mirroring the DasDp
    /// composition's fold).
    fn month_decision(
        &self,
        f: f64,
        f_for_cap: f64,
        m: usize,
        essential: f64,
        flex_ask: f64,
    ) -> MonthDecision {
        // CD(t)/12 is the flex budget (ADR 0122 §1); a negative net worth
        // budgets zero rather than clawing back the essential floor.
        let budget = (self.cd_annual(f, m).max(0.0)) / 12.0;
        let flex = flex_ask.min(budget).min((f_for_cap - essential).max(0.0));
        let stock_fraction = math::stock_fraction(
            self.theta,
            f,
            self.h_by_month[m],
            self.l_by_month[m],
            self.params.beta_hc,
            self.params.beta_liab,
        );
        MonthDecision {
            essential,
            flex,
            stock_fraction,
        }
    }
}

/// Household joint survival weights `P(at least one member alive at m)` for
/// m in `[0, horizon)`, from the default mortality table (cohort + select
/// overlays) — the same machinery the annuity/life arms price with. A
/// household with no mortality metadata (fixtures, empty plans) degrades to
/// weight 1.0 everywhere: plain fixed-horizon amortization.
fn household_joint_survival(
    household: &HouseholdSnapshot,
    start_at: Timestamp,
    horizon_months: usize,
) -> Result<Vec<f64>, StrategyConstructionError> {
    // Sort member ids for determinism (the annuity build's lesson: HashMap
    // iteration order is hash-randomized per process).
    let mut member_ids: Vec<_> = household.all_member_ids().collect();
    member_ids.sort();
    let members: Vec<_> = member_ids
        .into_iter()
        .filter_map(|id| Some((household.sex_of(id)?, household.dob_of(id)?)))
        .collect();
    if members.is_empty() {
        return Ok(vec![1.0; horizon_months]);
    }

    let mortality = Arc::new(
        MortalitySampler::load_default(SamplerId("kaplan-survival".into())).map_err(|e| {
            StrategyConstructionError::BuildFailed(format!("mortality sampler: {e:?}"))
        })?,
    );
    let multiplier = mortality.household_select_multiplier();
    let start_ym = YearMonth::from_date(start_at.date());
    let surv = (0..horizon_months)
        .map(|m| {
            let target = start_ym.add_months(m);
            // P(at least one alive) = 1 − Π (1 − S_i)
            let none_alive: f64 = members
                .iter()
                .map(|&(sex, dob)| {
                    1.0 - mortality.conditional_survival(sex, dob, start_at, target, multiplier)
                })
                .product();
            1.0 - none_alive
        })
        .collect();
    Ok(surv)
}

/// Consumes no runner-injected builder seam — explicit no-op opt-in
/// (ADR 0111). The flex budget is CD(t); which asks it funds when it binds
/// is the scorer's senior-first attribution of the aggregate, same as the
/// plan-schedule arms.
impl StrategySeams for KaplanBudgetStrategy {}

/// What a month's decision read at its opening: its live (essential,
/// flexible ask). The fold carries the decision out with these, never
/// deciding again from what the month's events changed (a death, a
/// disability, an income event); it credits the pay the month brought.
#[derive(Debug, Default)]
pub struct KaplanPathState {
    decided: std::cell::Cell<Option<(usize, f64, f64)>>,
}

impl Strategy for KaplanBudgetStrategy {
    /// The balance sheet is precomputed at construction; `F(t)` arrives via
    /// the view each turn. The path state holds the month's decision.
    type PathState = KaplanPathState;

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> KaplanPathState {
        KaplanPathState::default()
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &KaplanPathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        let m = self.month_offset(t);
        let portfolio = view.portfolio();
        let f = portfolio.balance_f64();
        let cf = view.cashflow();
        let (_income, essential, flex_ask) = self.live_triple(&cf, m);
        state.decided.set(Some((m, essential, flex_ask)));
        let d = self.month_decision(f, f, m, essential, flex_ask);

        let to_usd = Currency::<USD>::from_f64_retain;
        let essential_usd = to_usd(d.essential);
        let flex_usd = to_usd(d.flex);
        let discretionary_usd = to_usd(0.0);
        let total = essential_usd + flex_usd + discretionary_usd;
        let attribution = proportional_by_balance(portfolio.state(), total);

        vec![
            Action::Withdrawal(WithdrawalDecision::new(
                essential_usd,
                flex_usd,
                discretionary_usd,
                attribution,
            )),
            Action::Allocation(AllocationDecision {
                stock_fraction: d.stock_fraction as f32,
                per_account: BTreeMap::new(),
            }),
        ]
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        state: &KaplanPathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let m = self.month_offset(t);
        let prior_balance = prior.total_balance();
        let cf = view.cashflow();
        // The pay the month brought; the spending it was decided on.
        let (income, _, _) = self.live_triple(&cf, m);
        let (_, essential, flex_ask) = state
            .decided
            .get()
            .filter(|d| d.0 == m)
            .expect("a month is folded only after it is decided");
        let d = self.month_decision(
            prior_balance,
            prior_balance + income,
            m,
            essential,
            flex_ask,
        );
        let net = prior_balance + income - d.essential - d.flex;

        // Stock fraction + attribution from the actions just emitted; the
        // fallbacks only fire on a missing action (we always emit both).
        let empty_per_account: BTreeMap<domain::id::AccountId, f32> = BTreeMap::new();
        let (stock_fraction, per_account_stock_fraction) = actions
            .iter()
            .find_map(|a| match a {
                Action::Allocation(ad) => Some((ad.stock_fraction, &ad.per_account)),
                _ => None,
            })
            .unwrap_or_else(|| (prior.aggregate_stock_fraction(), &empty_per_account));
        let empty_attribution = BTreeMap::new();
        let attribution = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => Some(&wd.per_account_attribution),
                _ => None,
            })
            .unwrap_or(&empty_attribution);

        let market = view.market();
        let r_stocks = market
            .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
            .expect("fold_portfolio requires SYNTH_STOCKS return at turn t");
        let r_bonds = market
            .latest_return_f64(&Symbol::new("SYNTH_BONDS"))
            .expect("fold_portfolio requires SYNTH_BONDS return at turn t");

        let sf = stock_fraction as f64;
        let new_balance = net * (1.0 + sf * r_stocks + (1.0 - sf) * r_bonds);

        let mut next = prior;
        next.fold_accounts(AccountFold {
            at: t.date(),
            aggregate_ending_balance: new_balance.max(0.0),
            stock_fraction,
            per_account_stock_fraction,
            returns_a: r_stocks,
            returns_b: r_bonds,
            withdrawal_total: d.essential + d.flex,
            attribution,
            income,
        });
        next
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::{
        CashflowEvent, Condition, FacetBag, PathDependenceFacet, Period, TaxFacet, codec::encode,
    };
    use domain::id::{EventId, MemberId, RecurringId};
    use domain::time::Date;
    use events::{Actor, SystemActor};
    use rust_decimal::prelude::FromPrimitive;

    fn t0() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap())
    }

    /// A small strategy with flat schedules and no mortality (surv ≡ 1).
    fn fixture(theta: f64, months: usize) -> KaplanBudgetStrategy {
        KaplanBudgetStrategy::new(
            StrategyId("kaplan-test".into()),
            theta,
            KaplanParams::default(),
            0.02,
            0.17,
            vec![10_000.0; months],
            vec![5_000.0; months],
            vec![8_000.0; months],
            vec![1.0; months],
            t0(),
        )
    }

    fn expense_event(category: &str, facet: CategoryFacet, per_month: f64) -> CashflowEvent {
        CashflowEvent::RecurringExpenseStarted {
            id: RecurringId::new(),
            category: category.into(),
            payer: MemberId::new(),
            amount_per_period: Currency::<USD>::new(
                rust_decimal::Decimal::from_f64(per_month).unwrap(),
            ),
            period: Period::Monthly,
            start: Date::from_ymd(2026, 1, 1).unwrap(),
            end: Some(Date::from_ymd(2099, 12, 31).unwrap()),
            condition: Condition::Always,
            facets: FacetBag {
                category: facet,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::TaxFree,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        }
    }

    /// A live cashflow schedule for the act-level tests: per-turn funding
    /// reads the VIEW's schedule (`live_triple`), not the construction-time
    /// vectors, so the asks must arrive as registered streams.
    fn cashflow_with(essential_pm: f64, flex_pm: f64) -> CashflowState {
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::Sampler(SamplerId("kaplan-test".into())));
        for (cat, facet, amt) in [
            ("essentials", CategoryFacet::Essential, essential_pm),
            ("flex", CategoryFacet::Discretionary, flex_pm),
        ] {
            if amt == 0.0 {
                continue;
            }
            let ev = expense_event(cat, facet, amt);
            log.append(encode(&ev, EventId::new(), t0(), t0(), actor.clone()))
                .unwrap();
        }
        CashflowState::from_log(&log)
    }

    #[test]
    fn emits_withdrawal_and_allocation() {
        let s = fixture(0.55, 12);
        assert_eq!(s.emits(), &[ActionKind::Withdrawal, ActionKind::Allocation]);
    }

    #[test]
    fn act_funds_flex_up_to_the_cd_budget() {
        // With a small F the CD budget binds below the flex ask; the flex
        // withdrawal must equal the budget, not the ask, and nothing lands
        // in discretionary (ADR 0093).
        let s = fixture(0.55, 240);
        let log = EventLog::in_memory();
        let p = PortfolioState::new(100_000.0, 0.6);
        let m = MarketState::empty();
        let c = cashflow_with(5_000.0, 8_000.0);
        let pr = PreferenceSnapshot::default();
        let h = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let hz = domain::time::TimeRange::new(t0(), 240);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);

        let actions = s.act(&view, &KaplanPathState::default(), t0(), 0);
        let Action::Withdrawal(wd) = &actions[0] else {
            panic!("expected Withdrawal first");
        };
        use rust_decimal::prelude::ToPrimitive;
        let flex = wd.flexible.amount().to_f64().unwrap();
        let budget = s.cd_annual(100_000.0, 0) / 12.0;
        assert!(budget < 8_000.0, "test premise: budget {budget} must bind");
        assert!(
            (flex - budget).abs() < 1e-6,
            "flex {flex} != budget {budget}"
        );
        assert_eq!(wd.discretionary.amount().to_f64().unwrap(), 0.0);
    }

    #[test]
    fn act_caps_flex_at_the_ask_when_rich() {
        // With a large F the ask binds: flex == the schedule's ask.
        let s = fixture(0.55, 240);
        let log = EventLog::in_memory();
        let p = PortfolioState::new(50_000_000.0, 0.6);
        let m = MarketState::empty();
        let c = cashflow_with(5_000.0, 8_000.0);
        let pr = PreferenceSnapshot::default();
        let h = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let hz = domain::time::TimeRange::new(t0(), 240);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);

        let actions = s.act(&view, &KaplanPathState::default(), t0(), 0);
        let Action::Withdrawal(wd) = &actions[0] else {
            panic!("expected Withdrawal first");
        };
        use rust_decimal::prelude::ToPrimitive;
        let flex = wd.flexible.amount().to_f64().unwrap();
        assert!((flex - 8_000.0).abs() < 1e-9, "flex {flex} != ask 8000");
    }

    #[test]
    fn allocation_responds_to_collapsing_human_capital() {
        // The arm's distinguishing behavior (tk 7q3vr8 acceptance): at
        // fixed θ and F, the recommended equity share FALLS as human
        // capital collapses across the income cliff.
        let months = 240usize;
        let mut income = vec![20_000.0; months];
        for v in income.iter_mut().skip(24) {
            *v = 0.0; // retirement at m=24
        }
        let s = KaplanBudgetStrategy::new(
            StrategyId("kaplan-test".into()),
            1.0,
            KaplanParams::default(),
            0.02,
            0.17,
            income,
            vec![5_000.0; months],
            vec![8_000.0; months],
            vec![1.0; months],
            t0(),
        );
        let f = 2_000_000.0;
        let sf_before = s.month_decision(f, f, 0, 5_000.0, 8_000.0).stock_fraction;
        let sf_after = s.month_decision(f, f, 36, 5_000.0, 8_000.0).stock_fraction;
        assert!(
            sf_after < sf_before,
            "equity must fall across the income cliff: before {sf_before} after {sf_after}"
        );
    }

    #[test]
    fn mid_path_registered_essentials_are_funded_live() {
        // The housing-overlay regression (tk 7q3vr8 follow-on): a stream the
        // overlay registers AFTER construction (carrying costs, mortgage —
        // ADR 0074 Decision 2) never appears in the construction-time
        // vectors; the essential withdrawal must follow the VIEW's live
        // schedule or the buy leg silently shorts essentials by exactly the
        // registered amount (the bit-identical ess_es across θ arms that
        // exposed this).
        let s = fixture(0.55, 240); // construction-time essential: 5_000/mo
        let log = EventLog::in_memory();
        let p = PortfolioState::new(1_000_000.0, 0.6);
        let m = MarketState::empty();
        // The live schedule carries 5_000 baseline + 2_000 registered later.
        let c = cashflow_with(7_000.0, 8_000.0);
        let pr = PreferenceSnapshot::default();
        let h = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let hz = domain::time::TimeRange::new(t0(), 240);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);

        let actions = s.act(&view, &KaplanPathState::default(), t0(), 0);
        let Action::Withdrawal(wd) = &actions[0] else {
            panic!("expected Withdrawal first");
        };
        use rust_decimal::prelude::ToPrimitive;
        let essential = wd.essential.amount().to_f64().unwrap();
        assert!(
            (essential - 7_000.0).abs() < 1e-9,
            "essential withdrawal must follow the live schedule (7000), got {essential}"
        );
    }

    #[test]
    fn from_plan_empty_plan_builds_zero_schedules() {
        let plan = EventLog::in_memory();
        let prefs = PreferenceSnapshot::default();
        let s = KaplanBudgetStrategy::from_plan(
            StrategyId("kaplan-b-t55".into()),
            0.55,
            KaplanParams::default(),
            &plan,
            &prefs,
        )
        .unwrap();
        assert_eq!(s.horizon_months(), 720);
        let (h, l, delta) = s.balance_sheet();
        assert!(h.iter().all(|&v| v == 0.0));
        assert!(l.iter().all(|&v| v == 0.0));
        assert!(delta.iter().all(|&v| v > 0.0));
    }

    #[test]
    fn theta_orders_equity_recommendations() {
        // ADR 0122 §3: allocation advice is proportional to θ — the arm
        // variants must be ordered in their equity recommendation. F is
        // large relative to H so the equity target stays interior (small
        // F clips every θ ≥ 0.75 at the 100% bound).
        let f = 10_000_000.0;
        let sfs: Vec<f64> = [0.55, 0.75, 1.0]
            .iter()
            .map(|&th| {
                fixture(th, 240)
                    .month_decision(f, f, 0, 5_000.0, 8_000.0)
                    .stock_fraction
            })
            .collect();
        assert!(sfs[0] < sfs[1] && sfs[1] < sfs[2], "{sfs:?}");
    }
}
