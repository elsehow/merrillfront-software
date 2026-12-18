"""Lot classification. Rust decides the sale menu and the long-term deferral."""

from datetime import date as date_type
from decimal import Decimal

from .. import clock
from ..config import Equivalents, SymbolMapping
from ..exposure import primary_class
from ..types import Portfolio
from ..wash import build_recent_buys, is_wash_restricted
from .menu import sale_menu
from .types import OptLot, SymbolInfo


# ---------------------------------------------------------------------------
# Lot classification
# ---------------------------------------------------------------------------


class _SymbolAccumulator:
    """Mutable per-symbol aggregator for building SymbolInfo.

    Tracks market value, gains/losses (split by ST/LT), lot count,
    losing lot indices, and the latest LT crossover date across
    gaining lots only, as decided by the Rust sale menu.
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

    def add_gaining_lot(self, lot: OptLot) -> None:
        """Record a lot with pnl >= 0."""
        self.gain += lot.pnl
        self.gaining_lots.append(lot)
        if lot.is_long_term:
            self.lt_gain += lot.pnl
        else:
            self.st_gain += lot.pnl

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
    return classify_with_deferrals(portfolio, mapping, equivalents, as_of, funds=funds)[:4]


def classify_with_deferrals(
    portfolio: Portfolio,
    mapping: SymbolMapping,
    equivalents: Equivalents,
    as_of: date_type | None = None,
    *, funds: frozenset[str] = frozenset(),
) -> tuple[list[OptLot], list[OptLot], dict[str, SymbolInfo], list[OptLot],
           tuple[tuple[str, date_type], ...]]:
    """`classify_lots` plus the stocks held back for the long-term rate.

    A stock is held back, as (symbol, first long-term day), when every one of
    its gain lots is long-term by December 31 of ``as_of``'s year. Rust decides
    the lists, the dates and the deferral; this builds the optimizer's lots.
    """
    if as_of is None:
        as_of = clock.today()

    recent_buys = build_recent_buys(portfolio.lots)
    etf_symbols = set(equivalents.all_symbols).union(funds)

    from ..instruments import NON_TRADABLE
    opt_lots: dict[int, OptLot] = {}
    rows: list[dict] = []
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

        opt_lots[i] = OptLot(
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
        rows.append(dict(idx=i, symbol=lot.symbol, fund=is_etf, gain=lot.unrealized_pnl,
                         holding_started=lot.holding_period_date))

    menu = sale_menu(as_of, rows)
    etf_all_lots = [opt_lots[i] for i in menu['fund_lots']]
    etf_loss_lots = [opt_lots[i] for i in menu['fund_losses']]
    stk_loss_lots = [opt_lots[i] for i in menu['stock_losses']]

    accumulators: dict[str, _SymbolAccumulator] = {}
    deferred: list[tuple[str, date_type]] = []
    for entry in menu['symbols']:
        acc = _SymbolAccumulator(entry['symbol'])
        for i in entry['gains']:
            acc.add_gaining_lot(opt_lots[i])
        for position in entry['losses']:
            acc.add_losing_lot(stk_loss_lots[position], position)
        if entry['long_term_on'] is not None:
            acc.latest_lt_date = date_type.fromisoformat(entry['long_term_on'])
            if entry['deferred']:
                deferred.append((entry['symbol'], acc.latest_lt_date))
        accumulators[entry['symbol']] = acc
    for row in rows:
        if not row['fund']:
            accumulators[row['symbol']].add_lot(opt_lots[row['idx']])

    symbol_infos = {sym: acc.to_symbol_info() for sym, acc in accumulators.items()}
    return etf_loss_lots, stk_loss_lots, symbol_infos, etf_all_lots, tuple(deferred)
