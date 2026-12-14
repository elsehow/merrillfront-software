//! Shared transition for an already-decided and sequenced consumption budget.
//!
//! This module owns cash settlement and account growth, independently of the
//! policy that chose the actions. It reads observed state only; it neither
//! chooses spending/allocation nor scores the resulting household outcomes.
//! Forecast income is never credited here. The caller supplies this turn's
//! actual ledger income, net of withholding. Annual tax settlement stays in the
//! native rewriter. Housing capital settles through its priced accounting book;
//! other pre-fold capital effects have already run before this transition.
use crate::{PortfolioState, StrategyView, action::Action, portfolio_state::AccountFold};
use domain::{symbol::Symbol, time::Timestamp};
use std::collections::BTreeMap;

/// Already-decided housing/spending effects and the declared account contracts.
/// Income is actual observed ledger income; housing is a priced proposal, never
/// evidence that the household funded it. Neither field is a future forecast.
pub struct Execution<'a> {
    pub income: f64,
    pub housing: Option<crate::housing_accounting::Month>,
    pub nominal_credits: &'a BTreeMap<domain::id::AccountId, f64>,
    pub account_markets: Option<&'a crate::account_market::AccountMarkets>,
}

/// Settle the sequenced actions, then grow the remaining accounts exactly once.
/// Policies supply decisions; this transition owns the relationship between
/// funded consumption, housing capital/services, account cash and market growth.
pub fn execute<V: StrategyView>(
    prior: PortfolioState,
    actions: &[Action],
    view: &V,
    t: Timestamp,
    execution: Execution<'_>,
) -> PortfolioState {
    let allocation = actions
        .iter()
        .find_map(|a| match a {
            Action::Allocation(a) => Some(a),
            _ => None,
        })
        .expect("consumption fold requires an allocation");
    let nominal_credits = execution.nominal_credits;
    let account_markets = execution.account_markets;
    let next = settle(prior, actions, t, execution);
    if !nominal_credits.is_empty() || account_markets.is_some() {
        grow_routed_accounts(next, view, nominal_credits, account_markets, t)
    } else {
        grow_accounts(next, allocation, view, t)
    }
}

/// Settle the sequenced actions without the month's growth: the month's
/// spending and housing paid, and its income credited, from what the accounts
/// hold. A household's last month ends here: its estate is valued at the
/// death, and grows no further.
pub fn settle(
    prior: PortfolioState,
    actions: &[Action],
    t: Timestamp,
    execution: Execution<'_>,
) -> PortfolioState {
    let allocation = actions
        .iter()
        .find_map(|a| match a {
            Action::Allocation(a) => Some(a),
            _ => None,
        })
        .expect("consumption fold requires an allocation");
    if let Some(quote) = execution.housing {
        let withdrawal = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(w) => Some(w),
                _ => None,
            })
            .expect("consumption fold requires a withdrawal");
        let due = quote.cash_due_usd();
        let demand = quote
            .essential_demand_usd()
            .expect("missing observed essential demand");
        let funded = if demand > 0. {
            due * (withdrawal.essential.to_f64_lossy() / demand).clamp(0., 1.)
        } else {
            0.
        };
        quote.fold(prior, withdrawal, allocation, t, execution.income, funded)
    } else {
        fold_cash(prior, actions, t, execution.income)
    }
}

pub fn fold_consumption<V: StrategyView>(
    prior: PortfolioState,
    actions: &[Action],
    view: &V,
    t: Timestamp,
    income: f64,
) -> PortfolioState {
    execute(
        prior,
        actions,
        view,
        t,
        Execution {
            income,
            housing: None,
            nominal_credits: &BTreeMap::new(),
            account_markets: None,
        },
    )
}

/// Actual ledger cash settlement, independently of the account growth contract.
pub fn fold_cash(
    prior: PortfolioState,
    actions: &[Action],
    t: Timestamp,
    income: f64,
) -> PortfolioState {
    assert!(income.is_finite() && income >= 0.0, "invalid ledger income");
    let withdrawal = actions
        .iter()
        .find_map(|a| match a {
            Action::Withdrawal(w) => Some(w),
            _ => None,
        })
        .expect("consumption fold requires a withdrawal");
    let allocation = actions
        .iter()
        .find_map(|a| match a {
            Action::Allocation(a) => Some(a),
            _ => None,
        })
        .expect("consumption fold requires an allocation");
    crate::portfolio_state::consumption::fold(prior, withdrawal, allocation, t, income)
}

pub fn grow_credited_accounts<V: StrategyView>(
    prior: PortfolioState,
    view: &V,
    credits: &BTreeMap<domain::id::AccountId, f64>,
    t: Timestamp,
) -> PortfolioState {
    grow_routed_accounts(prior, view, credits, None, t)
}

pub fn grow_routed_accounts<V: StrategyView>(
    mut prior: PortfolioState,
    view: &V,
    credits: &BTreeMap<domain::id::AccountId, f64>,
    accounts: Option<&crate::account_market::AccountMarkets>,
    t: Timestamp,
) -> PortfolioState {
    let market = view.market();
    if grow_distribution_book(&mut prior, view, credits, accounts, t) {
        return prior;
    }
    let inflation = market
        .observed_inflation()
        .expect("nominal credited accounts require observed contract inflation");
    prior.grow_with_nominal_contracts(
        market
            .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
            .unwrap(),
        market
            .latest_return_f64(&Symbol::new("SYNTH_BONDS"))
            .unwrap(),
        inflation,
        credits,
    );
    prior
}

/// Apply the month's returns to actual remaining accounts, after any funded
/// cash/ownership settlement. Neither this operation nor housing receipts may
/// replay income or consumption.
pub fn grow_accounts<V: StrategyView>(
    mut prior: PortfolioState,
    allocation: &crate::action::AllocationDecision,
    view: &V,
    t: Timestamp,
) -> PortfolioState {
    let market = view.market();
    if grow_distribution_book(&mut prior, view, &BTreeMap::new(), None, t) {
        return prior;
    }
    let stocks = market
        .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
        .expect("stock return at current turn");
    let bonds = market
        .latest_return_f64(&Symbol::new("SYNTH_BONDS"))
        .expect("bond return at current turn");
    if view
        .cashflow_valuation(cashflow::YearMonth::from_date(t.date()))
        .is_some()
    {
        prior.grow_with_nominal_contracts(
            stocks,
            bonds,
            market
                .observed_inflation()
                .expect("local currency accounting requires inflation"),
            &BTreeMap::new(),
        );
        return prior;
    }
    // AccountFold ignores this scalar for multiple accounts. For one
    // account grow the actual remaining sleeves; the runner rebalanced
    // them to the proposed allocation at the month's opening.
    let growth = prior
        .accounts()
        .next()
        .map(|(_, a)| {
            if a.account_type == domain::AccountType::InsuranceCashValue {
                0.0
            } else {
                f64::from(a.stock_fraction()) * stocks
                    + (1.0 - f64::from(a.stock_fraction())) * bonds
            }
        })
        .unwrap_or(0.0);
    prior.fold_accounts(AccountFold {
        at: t.date(),
        aggregate_ending_balance: prior.total_balance() * (1.0 + growth),
        stock_fraction: allocation.stock_fraction,
        per_account_stock_fraction: &allocation.per_account,
        returns_a: stocks,
        returns_b: bonds,
        withdrawal_total: 0.0,
        attribution: &BTreeMap::new(),
        income: 0.0,
    });
    prior
}

/// Capability-driven shared accounting. Decks without an explicit cash-income
/// series retain their old return convention; absence is not a zero coupon.
/// Only the nominal-bill deck currently supplies the complete contract.
fn grow_distribution_book<V: StrategyView>(
    prior: &mut PortfolioState,
    view: &V,
    credits: &BTreeMap<domain::id::AccountId, f64>,
    accounts: Option<&crate::account_market::AccountMarkets>,
    t: Timestamp,
) -> bool {
    let market = view.market();
    let Some(income) = market.latest_return_f64(&Symbol::new("SYNTH_BOND_INTEREST")) else {
        assert!(
            accounts.is_none(),
            "fund routing requires the complete native accounting deck"
        );
        return false;
    };
    let observed = |name| {
        if accounts.is_some() {
            assert_eq!(
                market.latest_observed_at(&Symbol::new(name)),
                Some(t),
                "stale core observation with fund routing"
            );
        }
        market
            .latest_return_f64(&Symbol::new(name))
            .expect("bond income requires observed real returns and contract inflation")
    };
    let routed = accounts
        .map(|a| {
            a.observe(&market, t, prior, credits)
                .expect("unsupported account fund observation")
        })
        .unwrap_or_default();
    if accounts.is_some() {
        observed("SYNTH_BOND_INTEREST");
        observed(crate::inflation::US_CONTRACT);
    }
    prior.grow_with_market_income(
        crate::portfolio_state::investment_income::MarketMonth {
            stocks: observed("SYNTH_STOCKS"),
            bonds: observed("SYNTH_BONDS"),
            inflation: market
                .observed_inflation()
                .expect("bond income requires observed inflation"),
            bill_nominal_price_return: market
                .latest_return_f64(&Symbol::new(crate::global_developed::BILL_NOMINAL_PRICE)),
            bond_income: income,
            at: t.date(),
        },
        credits,
        &routed,
    );
    true
}
