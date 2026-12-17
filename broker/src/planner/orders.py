"""Adapt proposed orders to the native fitter and receipt checks."""

from datetime import date
from decimal import Decimal
from typing import NamedTuple

from .config import Equivalents
from .optimizer.trade_plan import TradePlan
from .optimizer.types import BuyOrder


class SellAgg(NamedTuple):
    """Aggregated sell data for one symbol."""
    quantity: float
    market_value: float
    pnl: float
    is_full_liquidation: bool
    warnings: tuple[str, ...] = ()


def _aggregate_sells_from_plan(
    plan: TradePlan,
    portfolio,
    equivalents: Equivalents | None = None,
    as_of: date | None = None,
) -> dict[str, SellAgg]:
    from .optimizer.native import invoke

    if not plan.sells:
        return {}
    targets = {} if equivalents is None else {
        s.symbol: sorted(equivalents.get_equivalents(s.symbol)) for s in plan.sells
    }
    rows = invoke('review', dict(
        kind='sales', as_of=as_of.isoformat() if as_of else None,
        lots=[(lot.symbol, lot.quantity, opened.isoformat() if (opened := getattr(lot, 'open_date', None)) else None)
              for lot in portfolio.lots],
        sells=[dict(symbol=s.symbol, quantity=str(s.quantity), lot_idx=s.lot_idx,
                    market_value=s.market_value, pnl=s.pnl) for s in plan.sells],
        bought=[b.symbol for b in plan.buys], equivalents=targets,
    ))
    return {symbol: SellAgg(float(shares), value, pnl, full, tuple(warnings))
            for symbol, shares, value, pnl, full, warnings in rows}


def compute_buy_orders(plan: TradePlan, portfolio, config) -> list[BuyOrder]:
    """Gather quotes and request executable whole-share orders."""
    price_by_symbol = {lot.symbol: lot.market_price for lot in portfolio.lots}
    quote_dates = {lot.symbol: portfolio.price_as_of for lot in portfolio.lots}

    missing = [b.symbol for b in plan.buys if b.symbol not in price_by_symbol]
    if missing:
        from .prices import _price_cache, fetch_prices

        fetched = fetch_prices(missing)
        price_by_symbol.update(fetched)
        cached, _ = _price_cache.load()
        for symbol in fetched:
            row = cached.get(symbol)
            quote_dates[symbol] = row[1] if isinstance(row, list) and len(row) > 1 else None

    return fit_buy_orders(plan, portfolio, config, price_by_symbol, quote_dates)


def fit_buy_orders(plan: TradePlan, portfolio, config, prices, quote_dates) -> list[BuyOrder]:
    """Send the proposed purchases and supplied quotes to the native fitter."""
    from .constants import PROOF_TIMEOUT
    from .optimizer.native import company_request, invoke

    if not plan.buys:
        return []
    post_trade = {c: Decimal(str(value)) for c, value in plan.post_trade_allocation.items()}
    anchor = None
    if plan.diagnostics or plan.allocation_anchor or plan.composition_review:
        anchor = {c: Decimal(str(value)) for c, value in plan.allocation_anchor.items()}
        if not anchor:
            anchor = {c: value for c, value in post_trade.items() if c != 'Cash'}

    selected = []
    classes = {}
    for buy in plan.buys:
        if anchor is None and buy.dollars == 0:
            continue
        price = prices.get(buy.symbol)
        if price is None or not price.is_finite() or price <= 0:
            raise ValueError(f'Buy quote unavailable for {buy.symbol}; plan cannot be exported')
        classes[buy.symbol] = buy.asset_class
        selected.append(dict(symbol=buy.symbol, mark=price, desired=Decimal(str(buy.dollars)),
                             exposure=dict(buy.exposure or ((buy.asset_class, 1),))))
    if not selected:
        return []

    company = None
    if plan.composition_review:
        from .optimizer.composition import validate_review

        validate_review(plan, portfolio)
        company = company_request(plan.composition_review['packet']['model'], config)
    sales = _aggregate_sells_from_plan(plan, portfolio)
    equity = (plan.verification_context.get('evidence') or {}).get('equity_range')
    request = dict(
        buys=selected,
        sales={s: dict(value=Decimal(str(sale.market_value)), shares=Decimal(str(sale.quantity)))
               for s, sale in sales.items()},
        post_trade=post_trade, anchor=anchor,
        equity_range=None if equity is None else list(map(float, equity)),
        opening_cash=portfolio.cash.usd_balance, reserve=config.min_cash_reserve,
        floor=Decimal(str(plan.cashflow_bond_floor)), company=company, seconds=PROOF_TIMEOUT,
        limits=(plan.diagnostics or {}).get('class_limits', {}),
        fees=dict(minimum=config.min_commission, commission=config.commission_per_share,
                  spread=config.estimated_spread_pct, limit_buffer=config.buy_limit_buffer),
    )
    try:
        fitted = invoke('fit', request)
    except ValueError as error:
        raise ValueError(f'Whole-share orders cannot preserve allocation and fund buy limits with the cash reserve. {error}') from error
    return [BuyOrder(row['symbol'], classes[row['symbol']], row['shares'], prices[row['symbol']],
                     Decimal(row['limit']), Decimal(row['dollars']), quote_dates.get(row['symbol']))
            for row in fitted['orders']]


def compute_holdings(portfolio) -> dict[str, float]:
    """Aggregate lot quantities by symbol."""
    holdings: dict[str, float] = {}
    for lot in portfolio.lots:
        holdings[lot.symbol] = holdings.get(lot.symbol, 0) + float(lot.quantity)
    return holdings


def finalize_buy_orders(plan, portfolio, orders, config, mapping, target, *, frozen_marks=None, household=None):
    """Recompute allocation and benefit for the actual whole-share orders.

    Marks estimate fill value; limit prices separately reserve worst-case
    cash. Commission minima apply to emitted symbol orders, not fractions
    of an optimizer variable.
    """
    from dataclasses import replace
    import numpy as np
    from .optimizer.trade_plan import BuyAction
    from .optimizer.objective import _drift_penalty_value
    from .optimizer.types import ProblemData, _Rates
    from .optimizer.native import reprice_closing_objective
    from .optimizer.verify import finalize_plan

    if plan.composition_review:
        from .optimizer.composition import review, validate_review
        validate_review(plan, portfolio)

    bought = tuple(BuyAction(o.symbol, o.asset_class, float(o.price * o.shares),
                             tuple(mapping.get_exposure(o.symbol).items()), o.shares) for o in orders)
    context = dict(plan.verification_context)
    closing_model = context.pop('closing_search', None)
    context.pop('has_equivalents', None)
    retained_marks = context.pop('frozen_marks', None)
    if frozen_marks is None:
        frozen_marks = retained_marks
    result = finalize_plan(replace(plan, buys=bought), portfolio, config, mapping, orders=orders,
                           target=target, frozen_marks=frozen_marks, household=household, **context)
    receipt = result.verification_receipt
    post = result.post_trade_allocation
    opening = receipt['opening_allocation']
    allocation = {c: Decimal(opening.get(c, '0')) for c in sorted((set(opening) | set(target)) - {'Cash'})}
    data = ProblemData.build([], [], {}, allocation, target, config, portfolio.cash.usd_balance, 0, [])
    rates = _Rates(0, 0, 0, 0, 0, 0, float(portfolio.total_value))
    def penalty(alloc):
        dev = np.array([float(alloc.get(c, 0)) - float(target[c]) * rates.V for c in data.classes])
        return _drift_penalty_value(dev, rates, data)
    cost_change = plan.transaction_cost - result.transaction_cost
    result = replace(result,
                     allocation_before={c: float(v) for c, v in allocation.items()} if plan.allocation_anchor else {},
                     tax_alpha=plan.tax_alpha + cost_change,
                     net_benefit=plan.net_benefit + cost_change + penalty(plan.post_trade_allocation) - penalty(post),
                     tracking_error_post=config.cma.active_risk({c: (post.get(c, 0) / rates.V - float(w)) for c, w in target.items()}) if config.cma and rates.V > 0 else None)
    # A lot substitution must be checked against the baseline mandate.
    # Retain only serializable policy data, never callable runtime objects.
    retained = dict(evidence=context.get('evidence'), blocked_buys=sorted(context.get('blocked_buys', ())),
                    has_equivalents=context.get('equivalents') is not None, frozen_marks=frozen_marks)
    result = replace(result, verification_context=retained)
    if receipt['tax'] is not None and (joint_tax := plan.verification_context.get('joint_tax')) is not None:
        from .optimizer.joint_tax import assess_joint_plan
        tax_scenarios = assess_joint_plan(joint_tax, result, portfolio, config)
        exact_alpha = (-result.transaction_cost
                       - tax_scenarios['ca']['reference']['before_credit_economic_cost_usd'])
        result = replace(result, tax_alpha=exact_alpha,
                         net_benefit=result.net_benefit + exact_alpha - result.tax_alpha)
    if plan.composition_review:
        result = review(result, portfolio, plan.composition_review['packet'],
                        native_result=receipt['composition'])
    if plan.diagnostics is not None:
        closing = reprice_closing_objective(result, orders, closing_model)
        result = replace(result, diagnostics=dict(plan.diagnostics, closing_objective=closing))
    return result
