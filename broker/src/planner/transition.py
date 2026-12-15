"""The single production transition and whole-share execution helpers."""

from dataclasses import replace

from .optimizer import OptimizerInputs, compute_optimal_actions
from .optimizer.trade_plan import TradePlan


def compute_transition_plan(inputs: OptimizerInputs) -> TradePlan:
    """One production plan; uncalibrated convenience bonuses are retired.

    The only per-position value is the owner-stated ``position_hassle_usd``.
    """
    if inputs.config.simplification_value_per_symbol != 0 or inputs.simplification_value not in (None, 0):
        raise ValueError('Simplification bonuses are retired; use the recommended plan without a bonus')
    hassle = float(inputs.config.position_hassle_usd)
    if hassle < 0:
        raise ValueError('position_hassle_usd must be non-negative')
    return compute_optimal_actions(replace(inputs, simplification_value=hassle))


def matched_buy_orders(plan, portfolio, config, prices, quote_dates):
    """Fit integer buys to the anchor, including limits, fees and the bond floor.

    A class can differ by at most one selected fund share's exposure. No
    percentage drift band or preference reward enters this execution step.
    """
    from decimal import Decimal
    from .optimizer.native import invoke, weights, company_request
    from .constants import PROOF_TIMEOUT
    from .optimizer import BuyOrder
    from .optimizer.costs import _txn_cost
    from .views import _aggregate_sells_from_plan

    buys = plan.buys
    if not buys:
        return []
    allocation_anchor = plan.allocation_anchor or {c: value for c, value in plan.post_trade_allocation.items() if c != 'Cash'}
    classes = sorted(allocation_anchor)
    limits = [(prices[b.symbol] * (1 + config.buy_limit_buffer)).quantize(Decimal('.01')) for b in buys]
    selected = [dict(symbol=b.symbol, mark=float(prices[b.symbol]), limit=float(limit), desired=float(b.dollars),
                     exposure=weights(dict(b.exposure or ((b.asset_class, 1),))))
                for b, limit in zip(buys, limits)]
    base = {c: float(plan.post_trade_allocation.get(c, 0)) -
            sum(b['desired'] * b['exposure'].get(c, 0.) for b in selected) for c in classes}
    sales = _aggregate_sells_from_plan(plan, portfolio)
    sell_fees = sum(_txn_cost(Decimal(str(s.market_value)), Decimal(str(s.quantity)), config) for s in sales.values())
    available = float(portfolio.cash.usd_balance) + sum(s.market_value for s in plan.sells) - sell_fees
    reserve = min(float(config.min_cash_reserve), float(portfolio.cash.usd_balance))
    company = None
    if plan.composition_review:
        from .optimizer.composition import validate_review
        validate_review(plan, portfolio)
        company = company_request(plan.composition_review['packet']['model'], config)
    equity = plan.verification_context.get('evidence', {}).get('equity_range')
    request = dict(equity_range=None if equity is None else list(map(float, equity)),
                   buys=selected, sales={k: float(s.market_value) for k, s in sales.items()},
                   base=base, anchor=weights(allocation_anchor), available=available - reserve,
                   floor=float(plan.cashflow_bond_floor), minimum=float(config.min_commission),
                   commission=float(config.commission_per_share), spread=float(config.estimated_spread_pct),
                   company=company, seconds=PROOF_TIMEOUT,
                   limits=(getattr(plan, 'diagnostics', None) or {}).get('class_limits', {}))
    try:
        fit = invoke('fit', request)
    except ValueError as error:
        raise ValueError(f'Whole-share orders cannot preserve allocation and fund buy limits with the cash reserve. {error}') from error
    if any(check != 'verified' for check in fit['checks']):
        raise ValueError('Unverified whole-share solution. ' + ', '.join(fit['checks']))
    result = []
    for i, buy in enumerate(buys):
        qty = fit['shares'][i]
        if qty:
            result.append(BuyOrder(buy.symbol, buy.asset_class, qty, prices[buy.symbol],
                                   limits[i], limits[i] * qty, quote_dates.get(buy.symbol)))
    required = sum((o.dollars + max(config.min_commission, config.commission_per_share * o.shares)
                    + o.price * o.shares * config.estimated_spread_pct for o in result), Decimal(0))
    if float(required) > available - reserve + .01:
        raise ValueError('Rounded buy limits and fees breach the cash reserve')
    return result
