"""Broker adapters to Merrillfront's replacement-window screening.

IRS Section 1091: A wash sale occurs when you sell a security at a loss and
buy a substantially identical security within 30 days before or after the sale.

We check two sources:
- recent_buys: lot open_dates — did you BUY this symbol/equivalent recently?
  A hit conservatively restricts a proposed loss sale; it does not establish
  the disallowed quantity or certify tax identity of an exposure substitute.
- recent_sells: realized trades — did you SELL this symbol/equivalent at a loss
  recently? If yes, buying it back would retroactively disallow the prior loss.

The optimizer uses recent_buys to gate loss sales, and avoids creating new
wash sales via swap targets (sell BND → buy AGG, not BND).
"""

from datetime import date as date_type

from .config import Equivalents
from .merrillfront_tax import compile_tax, evaluate
from .types import RealizedTrade, TaxLot


def _screen_dates(recent_dates, as_of, wash_window, *, past_only=False):
    """Batch known dates through the shared native calendar rule.

    A hit is a conservative restriction, not an assessed disallowed loss.
    The caller supplies the possible related securities. This cannot certify
    tax identity, matched quantity, or complete household transaction history.
    """
    program = compile_tax(
        "replacement_window", as_of=as_of.isoformat(),
        related_dates={symbol: sorted(d.isoformat() for d in dates)
                       for symbol, dates in recent_dates.items()},
        radius_days=wash_window, past_only=past_only,
    )
    result = evaluate(program, {})
    expected = {"screening_only", *(f"clear_ordinal:{s}" for s in recent_dates)}
    if set(result) != expected or result["screening_only"] != 1:
        raise ValueError("Unsupported native replacement-window result")
    if any(value != value.to_integral_value() for key, value in result.items()
           if key != "screening_only"):
        raise ValueError("Native replacement-window dates must be whole calendar days")
    return {
        symbol: date_type.fromordinal(int(result[f"clear_ordinal:{symbol}"]))
        for symbol in recent_dates if result[f"clear_ordinal:{symbol}"] != 0
    }


def build_recent_sells(
    realized_trades: tuple[RealizedTrade, ...],
) -> dict[str, list[date_type]]:
    """Build lookup of recent sell dates by symbol from realized trades."""
    recent_sells: dict[str, list[date_type]] = {}
    for trade in realized_trades:
        recent_sells.setdefault(trade.symbol, []).append(trade.trade_date)
    return recent_sells


def build_recent_buys(
    lots: tuple[TaxLot, ...] | list[TaxLot],
) -> dict[str, list[date_type]]:
    """Build lookup of recent purchase dates by symbol from lot open_dates."""
    recent_buys: dict[str, list[date_type]] = {}
    for lot in lots:
        recent_buys.setdefault(lot.symbol, []).append(lot.open_date)
    return recent_buys


def is_wash_restricted(
    symbol: str,
    equivalents: Equivalents,
    recent_buys: dict[str, list[date_type]],
    as_of: date_type | None = None,
    wash_window: int = 31,
) -> bool:
    """Conservative known-purchase screen; not a tax-identity determination.

    Preserve the broker's existing extra buffer day and exposure-pair screen
    until an explicit tax-identity/history contract replaces that policy.
    """
    return wash_clears_date(symbol, equivalents, recent_buys, as_of, wash_window) is not None


def symbols_with_recent_loss_sales(
    realized_trades: tuple[RealizedTrade, ...] | list[RealizedTrade],
    as_of: date_type | None = None,
    wash_window: int = 30,
) -> frozenset[str]:
    """Symbols whose purchase today would wash a loss already realized.

    §1091 disallows a loss when the same security is bought within 30
    days AFTER the sale, not only before. `is_wash_restricted` reads lot
    open dates and so sees only the before-side; this reads the realized
    trades for the after-side. Same symbol only, deliberately: the
    harvest design swaps between Equivalents pairs on the premise that
    they are not substantially identical, and blocking the pair here
    would contradict the swap it just made.
    """
    as_of = as_of or date_type.today()
    recent: dict[str, list[date_type]] = {}
    for trade in realized_trades:
        if trade.realized_pnl < 0:
            recent.setdefault(trade.symbol, []).append(trade.trade_date)
    return frozenset(_screen_dates(recent, as_of, wash_window, past_only=True))


def wash_clears_date(
    symbol: str,
    equivalents: Equivalents,
    recent_buys: dict[str, list[date_type]],
    as_of: date_type | None = None,
    wash_window: int = 31,
) -> date_type | None:
    """Compute when wash restriction clears, or None if not restricted."""
    as_of = as_of or date_type.today()
    symbols_to_check = {symbol} | equivalents.get_equivalents(symbol)
    screened = _screen_dates(recent_buys, as_of, wash_window)
    return max((screened[s] for s in symbols_to_check if s in screened), default=None)
