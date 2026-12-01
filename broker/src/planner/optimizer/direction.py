"""Buy-direction resolver for tax-aware portfolio optimization.

Implements Stage 1 of the Moehle two-stage pattern: fix the buy/sell
direction per asset *before* the convex solver runs. The key insight is
that the full tax-aware optimization problem is non-convex, but becomes
convex once buy/sell direction is fixed per asset.

For our ETF universe the direction decision is a simple lookup. A fund
with harvestable losses brings its swap target into the buy universe;
whether the fund itself may be bought is decided jointly with the harvest
inside the solver (C15: no buy of a symbol whose loss lot the plan sells),
so a loss lot the plan cannot or will not sell never forces cash into a
second ticker. The one hard block is a loss already realized within the
last 30 days (IRC §1091's after-window) — that symbol cannot be bought
this run, swap target or not.

Reference:
    Moehle et al. (2020) "Tax-Aware Portfolio Construction via Convex
    Optimization", Journal of Optimization Theory and Applications.
"""

from __future__ import annotations

from dataclasses import dataclass

from .types import OptLot
from ..config import SymbolMapping


@dataclass(frozen=True)
class BuyDirection:
    """Resolved buy direction for a single symbol."""

    symbol: str
    asset_class: str
    can_buy: bool


def compute_buy_directions(
    etf_loss_lots: list[OptLot],
    etf_all_lots: list[OptLot],
    eligible_funds: list[str],
    blocked: frozenset[str] = frozenset(),
    mapping: SymbolMapping | None = None,
    allowed_swap_funds: tuple[str, ...] | None = None,
) -> dict[str, BuyDirection]:
    """Compute buy directions for all eligible funds.

    Parameters
    ----------
    etf_loss_lots:
        Lots with harvestable losses (pnl < 0).
    etf_all_lots:
        All ETF lots (used to look up asset_class and swap_target).
    eligible_funds:
        Symbols in the investable ETF universe.
    blocked:
        Symbols sold at a loss inside the trailing wash window
        (wash.symbols_with_recent_loss_sales). Never buyable this run.

    Returns
    -------
    dict mapping symbol -> BuyDirection for every fund that participates
    (both original eligible funds and any swap targets introduced by
    loss harvesting).
    """
    # Symbols that have harvestable losses — these get sold, not bought.
    loss_symbols: set[str] = {lot.symbol for lot in etf_loss_lots if lot.pnl < 0}

    # Build a lookup for asset_class and swap_target from all lots.
    asset_class_of: dict[str, str] = {}
    swap_target_of: dict[str, str | None] = {}
    for lot in etf_all_lots:
        asset_class_of[lot.symbol] = lot.asset_class
        swap_target_of[lot.symbol] = lot.swap_target

    def asset_class(symbol, fallback=None):
        if mapping is not None:
            if symbol not in mapping:
                raise ValueError(f"Eligible/swap fund {symbol} needs an explicit exposure mapping")
            weights = mapping.get_exposure(symbol)
            return max(weights, key=weights.get)
        result = asset_class_of.get(symbol, fallback)
        if not result:
            raise ValueError(f"Fund {symbol} needs an exposure mapping before buying")
        return result

    directions: dict[str, BuyDirection] = {}

    # 1. Every eligible fund is a buy candidate unless a loss on it was
    #    realized inside the wash window. Holding a loss lot does NOT
    #    block it: C15 ties the buy to the harvest decision instead.
    for sym in eligible_funds:
        ac = asset_class(sym)
        directions[sym] = BuyDirection(
            symbol=sym,
            asset_class=ac,
            can_buy=sym not in blocked,
        )

    # 2. For each fund with harvestable losses, add its swap_target so
    #    the harvest has a wash-safe destination (inherits asset_class).
    for sym in loss_symbols:
        target = swap_target_of.get(sym)
        if target is None:
            continue
        if allowed_swap_funds is not None and target not in eligible_funds and target not in allowed_swap_funds:
            continue
        ac = asset_class(target, asset_class_of.get(sym))
        directions[target] = BuyDirection(
            symbol=target,
            asset_class=ac,
            can_buy=target not in blocked,
        )

    return directions
