"""Adapt the rule's whole-share orders to the native receipt checks and sale summaries."""

from datetime import date
from typing import NamedTuple

from .config import Equivalents
from .optimizer.trade_plan import TradePlan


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


def finalize_buy_orders(plan, portfolio, orders, config, mapping, *, frozen_marks=None):
    """Book the actual whole-share orders: fees and allocation from the native verifier.

    Marks estimate fill value; limit prices separately reserve worst-case
    cash. Commission minima apply to emitted symbol orders, not fractions
    of a sized purchase.
    """
    from dataclasses import replace
    from .optimizer.trade_plan import BuyAction
    from .optimizer.verify import finalize_plan

    if plan.composition_review:
        from .optimizer.composition import review, validate_review
        validate_review(plan, portfolio)

    bought = tuple(BuyAction(o.symbol, o.asset_class, float(o.price * o.shares),
                             tuple(mapping.get_exposure(o.symbol).items()), o.shares) for o in orders)
    context = dict(plan.verification_context)
    retained_marks = context.pop('frozen_marks', None)
    if frozen_marks is None:
        frozen_marks = retained_marks
    result = finalize_plan(replace(plan, buys=bought), portfolio, config, mapping, orders=orders,
                           frozen_marks=frozen_marks, **context)
    # Retain only serializable data, never callable runtime objects.
    result = replace(result, verification_context={})
    if plan.composition_review:
        result = review(result, portfolio, plan.composition_review['packet'],
                        native_result=result.verification_receipt['composition'])
    return result
