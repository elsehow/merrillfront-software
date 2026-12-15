"""Lot classification and LT-deferral logic."""

from datetime import date as date_type
from datetime import timedelta as _timedelta
from decimal import Decimal

from .. import clock
from ..config import Equivalents, SymbolMapping
from ..exposure import primary_class
from ..types import Portfolio
from ..wash import build_recent_buys, is_wash_restricted
from .types import OptLot, SymbolInfo


# ---------------------------------------------------------------------------
# Lot classification
# ---------------------------------------------------------------------------


class _SymbolAccumulator:
    """Mutable per-symbol aggregator for building SymbolInfo.

    Tracks market value, gains/losses (split by ST/LT), lot count,
    losing lot indices, and the latest LT crossover date across
    gaining lots only (losing lots are irrelevant to the defer
    decision — harvesting ST losses at rate_st is more valuable
    than waiting for them to become LT).
    """

    __slots__ = (
        "symbol", "total_mv", "gain", "loss", "st_gain", "lt_gain",
        "lot_count", "losing_lot_indices", "latest_lt_date", "gaining_lots",
    )

    def __init__(self, symbol: str) -> None:
        self.symbol = symbol
        self.total_mv = Decimal("0")
        self.gain = Decimal("0")
        self.loss = Decimal("0")
        self.st_gain = Decimal("0")
        self.lt_gain = Decimal("0")
        self.lot_count = 0
        self.losing_lot_indices: list[int] = []
        self.latest_lt_date: date_type | None = None
        # Kept whole (not just summed) so consolidation is executable:
        # assemble_plan emits a sell per gain lot when consol[s]=1, and
        # C10/C11 account for their proceeds and drift impact.
        self.gaining_lots: list[OptLot] = []

    def add_gaining_lot(self, lot: OptLot, days_until_long_term: int | None) -> None:
        """Record a lot with pnl >= 0."""
        self.gain += lot.pnl
        self.gaining_lots.append(lot)
        if lot.is_long_term:
            self.lt_gain += lot.pnl
        else:
            self.st_gain += lot.pnl
        # Track LT crossover for gaining lots only
        if days_until_long_term is not None:
            lt_date = clock.today() + _timedelta(days=days_until_long_term)
            if self.latest_lt_date is None or lt_date > self.latest_lt_date:
                self.latest_lt_date = lt_date

    def add_losing_lot(self, lot: OptLot, stk_loss_idx: int) -> None:
        """Record a lot with pnl < 0."""
        self.loss += abs(lot.pnl)
        self.losing_lot_indices.append(stk_loss_idx)

    def add_lot(self, lot: OptLot) -> None:
        """Track market value and lot count (called for every stock lot)."""
        self.total_mv += lot.market_value
        self.lot_count += 1

    def to_symbol_info(self) -> SymbolInfo:
        return SymbolInfo(
            symbol=self.symbol,
            total_mv=self.total_mv,
            total_gain=self.gain,
            total_loss=self.loss,
            st_gain=self.st_gain,
            lt_gain=self.lt_gain,
            lot_count=self.lot_count,
            losing_lot_indices=tuple(self.losing_lot_indices),
            all_lt_by=self.latest_lt_date,
            gaining_lots=tuple(self.gaining_lots),
        )


def classify_lots(
    portfolio: Portfolio,
    mapping: SymbolMapping,
    equivalents: Equivalents,
    as_of: date_type | None = None,
    *, funds: frozenset[str] = frozenset(),
) -> tuple[list[OptLot], list[OptLot], dict[str, SymbolInfo], list[OptLot]]:
    """Classify portfolio lots into ETF losses, stock losses, and symbol summaries.

    Returns:
        (etf_loss_lots, stk_loss_lots, symbol_infos, etf_all_lots)
    """
    if as_of is None:
        as_of = clock.today()

    recent_buys = build_recent_buys(portfolio.lots)
    etf_loss_lots: list[OptLot] = []
    etf_all_lots: list[OptLot] = []
    stk_loss_lots: list[OptLot] = []
    accumulators: dict[str, _SymbolAccumulator] = {}
    etf_symbols = set(equivalents.all_symbols).union(funds)

    from ..instruments import NON_TRADABLE
    for i, lot in enumerate(portfolio.lots):
        if lot.symbol in NON_TRADABLE:
            continue
        try:
            asset_class = primary_class(lot.symbol, mapping)
        except KeyError:
            continue
        is_etf = lot.symbol in etf_symbols
        swap_target = equivalents.get_swap_target(lot.symbol) if is_etf else None
        wash = is_wash_restricted(lot.symbol, equivalents, recent_buys, as_of)

        opt_lot = OptLot(
            idx=i,
            symbol=lot.symbol,
            quantity=lot.quantity,
            market_value=lot.market_value,
            pnl=lot.unrealized_pnl,
            is_long_term=lot.is_long_term(as_of),
            asset_class=asset_class,
            is_etf=is_etf,
            swap_target=swap_target,
            wash_restricted=wash,
            days_to_lt=lot.days_until_long_term(as_of),
            exposure=tuple(mapping.get_exposure(lot.symbol).items()),
        )

        if is_etf:
            etf_all_lots.append(opt_lot)
            if lot.unrealized_pnl < 0:
                etf_loss_lots.append(opt_lot)

        if not is_etf:
            acc = accumulators.get(lot.symbol)
            if acc is None:
                acc = _SymbolAccumulator(lot.symbol)
                accumulators[lot.symbol] = acc
            acc.add_lot(opt_lot)

            if lot.unrealized_pnl >= 0:
                acc.add_gaining_lot(opt_lot, lot.days_until_long_term(as_of))
            else:
                stk_loss_lots.append(opt_lot)
                acc.add_losing_lot(opt_lot, len(stk_loss_lots) - 1)

    symbol_infos = {sym: acc.to_symbol_info() for sym, acc in accumulators.items()}
    return etf_loss_lots, stk_loss_lots, symbol_infos, etf_all_lots


# ---------------------------------------------------------------------------
# Defer-until-LT logic
# ---------------------------------------------------------------------------


def should_defer_for_lt(
    all_lt_by: date_type | None,
    year_end: date_type,
) -> bool:
    """Determine if a symbol should be deferred to get the LT rate.

    A symbol is deferred if ALL its lots will become long-term before
    the end of the current tax year. This lets us consolidate at rate_lt
    (24%) instead of rate_st (32%) without carrying the position into
    the next tax year's filing.

    Args:
        all_lt_by: Date when all lots become LT, or None if already all LT.
        year_end: Last day of the current tax year (Dec 31).

    Returns:
        True if the symbol should be deferred (wait for LT crossover).
    """
    if all_lt_by is None:
        # Already all LT — no need to defer
        return False
    # Defer if all lots will be LT before year-end
    return all_lt_by <= year_end


def partition_symbols_by_lt(
    symbol_infos: dict[str, SymbolInfo],
    as_of: date_type | None = None,
) -> tuple[dict[str, SymbolInfo], list[tuple[str, date_type]]]:
    """Split symbols into eligible-now and deferred-for-LT.

    Args:
        symbol_infos: All stock symbol summaries.
        as_of: Current date (defaults to today).

    Returns:
        (eligible, deferred) where:
        - eligible: symbols to include in this optimization run
        - deferred: list of (symbol, lt_date) for symbols to revisit later
    """
    if as_of is None:
        as_of = clock.today()
    year_end = date_type(as_of.year, 12, 31)

    eligible: dict[str, SymbolInfo] = {}
    deferred: list[tuple[str, date_type]] = []

    for sym, info in symbol_infos.items():
        if should_defer_for_lt(info.all_lt_by, year_end):
            deferred.append((sym, info.all_lt_by))
        else:
            eligible[sym] = info

    return eligible, deferred
