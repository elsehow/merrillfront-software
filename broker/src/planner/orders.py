"""Sale summaries of the rule's basket."""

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
