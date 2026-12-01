//! Strategy builders (accumulation + retired TPAW/SPAW regimes) and the
//! `StaticWithdrawalStrategy` test double. Ported from
//! `strategy/tests/cashflow_reaches_score.rs` via the scoring harness.

use domain::currency::{Currency, USD};
use domain::time::{Date, Timestamp};
use events::StrategyId;
use sim::PortfolioState;
use sim::StrategyView;
use sim::strategy::Strategy;
use std::collections::BTreeMap;

use crate::households::SalariedHousehold;
use crate::time::ts;
use crate::{ESSENTIAL, HORIZON, START, STOCK_FRACTION};

/// TPAW under the canonical test precompute (5%/2% expected stock/bond returns,
/// per-month RRA 3.0, zero tilt/time-preference, legacy 0) — the parameterized
/// core every per-test TPAW base delegates to. Scenario shape (withdrawal
/// start, ceilings) rides in `run_params`; the cashflow arrays are the
/// caller's.
pub fn tpaw_with(
    id: &str,
    horizon: usize,
    start: (i32, u32),
    run_params: strategy::tpaw::single_month::TpawRunParams,
    income_by_mfn: Vec<f64>,
    essential_by_mfn: Vec<f64>,
    flexible_by_mfn: Vec<f64>,
) -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
    use strategy::tpaw::strategy::TpawStrategy;

    TpawStrategy::new(
        StrategyId(id.into()),
        horizon,
        ts(start.0, start.1),
        run_params,
        TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: 0.04,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: 3.0,
            legacy_target: 0.0,
        },
        TpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
            expected_annual_stocks: 0.05,
            expected_annual_bonds: 0.02,
        },
        income_by_mfn,
        essential_by_mfn,
        flexible_by_mfn,
        vec![3.0_f32; horizon],
    )
}

/// SPAW twin of [`tpaw_with`] (same canonical precompute; the stock allocation
/// rides in `run_params`).
pub fn spaw_with(
    id: &str,
    horizon: usize,
    start: (i32, u32),
    run_params: strategy::spaw::single_month::SpawRunParams,
    income_by_mfn: Vec<f64>,
    essential_by_mfn: Vec<f64>,
    flexible_by_mfn: Vec<f64>,
) -> strategy::spaw::SpawStrategy {
    use strategy::spaw::SpawStrategy;
    use strategy::spaw::precompute::{SpawPrecomputeRunInputs, SpawPrecomputeShared};

    SpawStrategy::new(
        StrategyId(id.into()),
        horizon,
        ts(start.0, start.1),
        run_params,
        SpawPrecomputeShared { legacy_target: 0.0 },
        SpawPrecomputeRunInputs {
            expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
            expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
        },
        income_by_mfn,
        essential_by_mfn,
        flexible_by_mfn,
        vec![0.0_f32; horizon],
    )
}

/// The frozen `income_by_mfn` array matching a log's realized income schedule
/// for `member` over `horizon` months from `start` — built the way production
/// builds it (predicate-sum over the realized schedule), so on a hazard-free
/// path the live read equals this frozen array.
pub fn income_by_mfn_from_log(
    log: &events::EventLog,
    member: domain::id::MemberId,
    start: (i32, u32),
    horizon: usize,
    schedule_end: Date,
) -> Vec<f64> {
    use cashflow::{CategoryFacet, Direction, RealizedCashflow, YearMonth, schedule_from_log};
    let schedule = schedule_from_log(log, schedule_end);
    let origin = YearMonth::new(start.0, start.1).unwrap();
    (0..horizon)
        .map(|m| {
            let ym = origin.add_months(m);
            schedule
                .flows_at(ym)
                .iter()
                .filter(|f: &&RealizedCashflow| {
                    f.member == member
                        && f.direction == Direction::In
                        && f.facets.category != CategoryFacet::FutureSavings
                })
                .map(|f| f.amount.to_f64_lossy())
                .sum()
        })
        .collect()
}

/// The frozen `income_by_mfn` array matching the CONTROL (full-salary) schedule
/// of the harness household.
fn control_income_by_mfn(hh: &SalariedHousehold) -> Vec<f64> {
    income_by_mfn_from_log(
        &hh.log,
        hh.member,
        START,
        HORIZON,
        Date::from_ymd(START.0 + 51, 1, 1).unwrap(),
    )
}

/// TPAW in the ACCUMULATION regime (withdrawal_start == horizon): the
/// discretionary bucket stays 0, so income accumulates into wealth and terminal
/// wealth is a monotone function of cumulative income. A mid-path income loss
/// therefore strictly LOWERS terminal wealth — the P1 signal. Essential withdraw
/// is a small fixed `ESSENTIAL`; flexible is 0. Hard-bound to the harness
/// `HORIZON`/`START`; tests running a different horizon must use the
/// parameterized [`tpaw_with`] core instead.
pub fn build_tpaw(hh: &SalariedHousehold) -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        "hazard-pipeline-tpaw",
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: HORIZON,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        control_income_by_mfn(hh),
        vec![ESSENTIAL; HORIZON],
        vec![0.0; HORIZON],
    )
}

/// SPAW in the ACCUMULATION regime (mirrors `build_tpaw`). Strategy-agnostic:
/// every property runs through both so P0/P1/P3 hold under TPAW AND SPAW
/// (ADR 0055). Hard-bound to the harness `HORIZON`/`START`; tests running a
/// different horizon must use the parameterized [`spaw_with`] core instead.
pub fn build_spaw(hh: &SalariedHousehold) -> strategy::spaw::SpawStrategy {
    use strategy::spaw::single_month::SpawRunParams;
    spaw_with(
        "hazard-pipeline-spaw",
        HORIZON,
        START,
        SpawRunParams {
            withdrawal_start_month: HORIZON,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            stock_allocation_by_mfn: vec![STOCK_FRACTION as f32; HORIZON],
        },
        control_income_by_mfn(hh),
        vec![ESSENTIAL; HORIZON],
        vec![0.0; HORIZON],
    )
}

/// RETIRED TPAW (withdrawal from month 0): the strategy funds `essential`/mo
/// from the portfolio every month, sizing discretionary by `wealth +
/// NPV(future income)`. In an income-dependent fixture (modest balance, base
/// essential near income) a hazard income loss → faster depletion AND, when the
/// portfolio can't fund the essential, `essential_shortfall` → `ess_es`. This
/// is the regime the disability essential-CVaR property uses. `essential` is
/// both the withdrawal-sizing schedule and should match the household's base
/// essential so the strategy tries to fund exactly what the household owes.
/// Hard-bound to the harness `HORIZON`/`START`; tests running a different
/// horizon must use the parameterized [`tpaw_with`] core instead.
pub fn build_tpaw_retired(
    hh: &SalariedHousehold,
    essential: f64,
) -> strategy::tpaw::strategy::TpawStrategy {
    use strategy::tpaw::single_month::TpawRunParams;
    tpaw_with(
        "hazard-pipeline-tpaw-retired",
        HORIZON,
        START,
        TpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            funding_rule: Default::default(),
        },
        control_income_by_mfn(hh),
        vec![essential; HORIZON],
        vec![0.0; HORIZON],
    )
}

/// RETIRED SPAW (mirrors `build_tpaw_retired`) for the strategy-agnostic half of
/// the disability essential-CVaR property. Hard-bound to the harness
/// `HORIZON`/`START`; tests running a different horizon must use the
/// parameterized [`spaw_with`] core instead.
pub fn build_spaw_retired(hh: &SalariedHousehold, essential: f64) -> strategy::spaw::SpawStrategy {
    use strategy::spaw::single_month::SpawRunParams;
    spaw_with(
        "hazard-pipeline-spaw-retired",
        HORIZON,
        START,
        SpawRunParams {
            withdrawal_start_month: 0,
            discretionary_spending_ceiling: None,
            discretionary_spending_floor: None,
            stock_allocation_by_mfn: vec![STOCK_FRACTION as f32; HORIZON],
        },
        control_income_by_mfn(hh),
        vec![essential; HORIZON],
        vec![0.0; HORIZON],
    )
}

// ============================================================================
// Test-double strategy (P3 no-double-count) — ported from
// strategy/tests/cashflow_reaches_score.rs::StaticWithdrawalStrategy
// ============================================================================

/// A minimal strategy with NO strategy-specific income plumbing: it withdraws a
/// FIXED dollar amount each turn and reads its income exclusively from the
/// shared live accessor `view.cashflow().net_income_at_mfn(...)`, driving
/// `AccountFold.income`. Used by P3: under zero returns the terminal wealth is
/// pure cashflow arithmetic (`INITIAL + Σincome − Σwithdrawal`), so a
/// double-count or phantom tax is detectable to the dollar — now through the
/// FULL joint chain with a live income hazard reducing `Σincome`.
pub struct StaticWithdrawalStrategy {
    id: StrategyId,
    start_at: Timestamp,
    monthly_withdrawal: f64,
    stock_fraction: f32,
    stocks_symbol: domain::symbol::Symbol,
    bonds_symbol: domain::symbol::Symbol,
}

impl StaticWithdrawalStrategy {
    pub fn new(monthly_withdrawal: f64) -> Self {
        Self::with_config("hazard-pipeline-static", 0.0, monthly_withdrawal)
    }

    /// As [`Self::new`] with an explicit id + stock fraction (the
    /// cashflow_reaches_score inverse probe runs at 0.6 stock).
    pub fn with_config(id: &str, stock_fraction: f32, monthly_withdrawal: f64) -> Self {
        Self {
            id: StrategyId(id.into()),
            start_at: ts(START.0, START.1),
            monthly_withdrawal,
            stock_fraction,
            stocks_symbol: domain::symbol::Symbol::new("SYNTH_STOCKS"),
            bonds_symbol: domain::symbol::Symbol::new("SYNTH_BONDS"),
        }
    }

    fn window_at(&self, m: usize) -> cashflow::MfnWindow {
        cashflow::MfnWindow {
            start_mfn: m,
            len: 1,
            origin: cashflow::YearMonth::from_date(self.start_at.date()),
        }
    }

    fn live_income<V: StrategyView>(&self, view: &V, m: usize) -> f64 {
        view.cashflow().net_income_at_mfn(self.window_at(m))[0]
    }

    fn returns<V: StrategyView>(&self, view: &V) -> (f64, f64) {
        let market = view.market();
        let rs = market.latest_return_f64(&self.stocks_symbol).unwrap_or(0.0);
        let rb = market.latest_return_f64(&self.bonds_symbol).unwrap_or(0.0);
        (rs, rb)
    }
}

impl Strategy for StaticWithdrawalStrategy {
    type PathState = ();
    fn id(&self) -> StrategyId {
        self.id.clone()
    }
    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> Self::PathState {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &(),
        _t: Timestamp,
        _seed: u64,
    ) -> Vec<sim::action::Action> {
        use sim::action::{Action, AllocationDecision, WithdrawalDecision};
        let portfolio = _view.portfolio();
        let bal = portfolio.balance_f64();
        let w = self.monthly_withdrawal.min(bal.max(0.0));
        let attribution = sim::account_routing::proportional_by_balance(
            portfolio.state(),
            Currency::<USD>::from_f64_retain(w),
        );
        vec![
            Action::Withdrawal(WithdrawalDecision::new(
                Currency::<USD>::from_f64_retain(w),
                Currency::<USD>::from_f64_retain(0.0),
                Currency::<USD>::from_f64_retain(0.0),
                attribution,
            )),
            Action::Allocation(AllocationDecision {
                stock_fraction: self.stock_fraction,
                per_account: BTreeMap::new(),
            }),
        ]
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &(),
        actions: &[sim::action::Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        use sim::action::Action;
        use sim::portfolio_state::AccountFold;
        let m = t.months_since(self.start_at) as usize;
        let income = self.live_income(view, m);
        let (rs, rb) = self.returns(view);
        let withdrawal_total = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => Some(wd.total().to_f64_lossy()),
                _ => None,
            })
            .unwrap_or(0.0);
        let stock_fraction = actions
            .iter()
            .find_map(|a| match a {
                Action::Allocation(d) => Some(d.stock_fraction),
                _ => None,
            })
            .unwrap_or(self.stock_fraction);
        let empty_attribution = BTreeMap::new();
        let attribution = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => Some(&wd.per_account_attribution),
                _ => None,
            })
            .unwrap_or(&empty_attribution);
        let empty_pa = BTreeMap::new();
        let grown = prior.total_balance()
            * (1.0 + stock_fraction as f64 * rs + (1.0 - stock_fraction as f64) * rb);
        let aggregate_ending_balance = grown - withdrawal_total + income;
        let mut next = prior;
        next.fold_accounts(AccountFold {
            at: t.date(),
            aggregate_ending_balance,
            stock_fraction,
            per_account_stock_fraction: &empty_pa,
            returns_a: rs,
            returns_b: rb,
            withdrawal_total,
            attribution,
            income,
        });
        next
    }
}
