"""Couriers for the sale-menu rules, which Rust decides.

Nothing here chooses a lot: each function serialises its inputs, asks
``finplan-rebalance`` and returns the reply. Decimals travel as strings and
dates as ISO strings; floats stay floats.
"""

from datetime import date as date_type
from decimal import Decimal

from .native import invoke


def _money(value: Decimal) -> str:
    return format(value, 'f')


def sale_menu(as_of: date_type, lots: list[dict]) -> dict:
    """Menu for ``as_of``; each lot is idx, symbol, fund, gain and holding_started."""
    return invoke('sale_menu', dict(as_of=as_of.isoformat(), lots=[
        dict(idx=lot['idx'], symbol=lot['symbol'], fund=lot['fund'], gain=_money(lot['gain']),
             holding_started=lot['holding_started'].isoformat())
        for lot in lots]))


def overweight_lots(lots, classes: dict[str, tuple[float, float]], wealth: float) -> list[int]:
    """Indices of the (idx, exposure) lots whose class is held past its target band."""
    return invoke('overweight_lots', dict(
        lots=[dict(idx=idx, exposure=[[cls, _money(weight)] for cls, weight in exposure])
              for idx, exposure in lots],
        classes={name: dict(held=held, target=target) for name, (held, target) in classes.items()},
        wealth=wealth))


def sale_trims(direct, single: bool, losses, symbols) -> list[int]:
    """Indices of the loss and long-term gain lots a composition run may trim.

    ``losses`` is (idx, symbol) pairs; ``symbols`` is (symbol, gain lots) pairs
    whose lots are OptLot values.
    """
    return invoke('sale_trims', dict(
        direct=sorted(direct), single=single,
        losses=[dict(idx=idx, symbol=symbol) for idx, symbol in losses],
        symbols=[dict(symbol=symbol, gains=[
            dict(idx=lot.idx, long_term=lot.is_long_term, value=_money(lot.market_value),
                 gain=_money(lot.pnl)) for lot in lots]) for symbol, lots in symbols]))
