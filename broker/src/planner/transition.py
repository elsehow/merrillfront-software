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
    import cvxpy as cp
    import numpy as np
    from .optimizer import BuyOrder
    from .optimizer.costs import _txn_cost
    from .views import _aggregate_sells_from_plan

    buys = plan.buys
    if not buys:
        return []
    allocation_anchor = plan.allocation_anchor or {c: value for c, value in plan.post_trade_allocation.items() if c != 'Cash'}
    classes = sorted(allocation_anchor)
    marks = np.array([float(prices[b.symbol]) for b in buys])
    limits = [(prices[b.symbol] * (1 + config.buy_limit_buffer)).quantize(Decimal('.01')) for b in buys]
    exposure = np.array([[float(dict(b.exposure or ((b.asset_class, Decimal(1)),)).get(c, 0))
                          for b in buys] for c in classes])
    base = np.array([plan.post_trade_allocation.get(c, 0) for c in classes]) - exposure @ np.array([b.dollars for b in buys])
    anchor = np.array([allocation_anchor[c] for c in classes])
    tolerance = np.max(exposure * marks, axis=1)
    shares = cp.Variable(len(buys), integer=True)
    post = base + exposure @ cp.multiply(marks, shares)
    sales = _aggregate_sells_from_plan(plan, portfolio)
    sell_fees = sum(_txn_cost(Decimal(str(s.market_value)), Decimal(str(s.quantity)), config) for s in sales.values())
    # Charging a minimum even to a zero-sized selected buy is conservative.
    commissions = cp.sum(cp.maximum(float(config.min_commission), shares * float(config.commission_per_share)))
    cost = np.array([float(p) for p in limits]) @ shares + commissions
    cost += float(config.estimated_spread_pct) * (marks @ shares)
    available = float(portfolio.cash.usd_balance) + sum(s.market_value for s in plan.sells) - sell_fees
    reserve = min(float(config.min_cash_reserve), float(portfolio.cash.usd_balance))
    constraints = [shares >= 0, post >= anchor - tolerance, post <= anchor + tolerance,
                   cost <= available - reserve]
    if 'Bonds' in classes:
        constraints.append(post[classes.index('Bonds')] >= plan.cashflow_bond_floor)
    if plan.composition_review:
        from .optimizer.composition import exposure_constraints, validate_review
        validate_review(plan, portfolio)
        deltas = {}
        for sell in plan.sells:
            deltas[sell.symbol] = deltas.get(sell.symbol, cp.Constant(0.)) - sell.market_value
        for i, buy in enumerate(buys):
            deltas[buy.symbol] = deltas.get(buy.symbol, cp.Constant(0.)) + marks[i] * shares[i]
        constraints += exposure_constraints(plan.composition_review['packet']['model'], deltas)
    class_error = cp.norm1(post - anchor)
    problem = cp.Problem(cp.Minimize(class_error), constraints)
    problem.solve(solver='SCIP')
    if problem.status != cp.OPTIMAL:
        raise ValueError('Whole-share orders cannot preserve allocation and fund buy limits with the cash reserve')
    if len(buys) > 1:
        # Preserve the best class fit, then match the intended symbol dollars.
        # Identical class exposures can otherwise move an entire order.
        best_class_error = float(np.sum(np.abs(
            base + exposure @ (marks * np.rint(shares.value)) - anchor)))
        intended = np.array([b.dollars for b in buys])
        symbol_error = cp.norm1(cp.multiply(marks, shares) - intended)
        fit = cp.Problem(cp.Minimize(symbol_error),
                         constraints + [class_error <= best_class_error + 1e-6])
        fit.solve(solver='SCIP')
        if fit.status != cp.OPTIMAL:
            raise ValueError('Whole-share symbol fit could not preserve the best class allocation')
    result = []
    for i, buy in enumerate(buys):
        qty = int(round(shares.value[i]))
        if qty:
            result.append(BuyOrder(buy.symbol, buy.asset_class, qty, prices[buy.symbol],
                                   limits[i], limits[i] * qty, quote_dates.get(buy.symbol)))
    required = sum((o.dollars + max(config.min_commission, config.commission_per_share * o.shares)
                    + o.price * o.shares * config.estimated_spread_pct for o in result), Decimal(0))
    if float(required) > available - reserve + .01:
        raise ValueError('Rounded buy limits and fees breach the cash reserve')
    return result
