"""Pure computation for dashboard views.

Transforms Portfolio + Config into view models suitable for rendering.
No web framework imports — keeps business logic testable.
"""

from collections import defaultdict
from dataclasses import dataclass
from datetime import date as date_type
from decimal import Decimal

from .config import Equivalents, SymbolMapping
from .consolidation import YtdTaxPosition, bucket_pnl, portfolio_ytd
from .exposure import primary_class
from .types import Portfolio, TaxLot
from .wash import build_recent_buys, is_wash_restricted


# --- Transition View ---


@dataclass(frozen=True)
class StockPosition:
    """An individual stock position (aggregated across tax lots)."""

    symbol: str
    asset_class: str
    market_value: Decimal
    lot_count: int


@dataclass(frozen=True)
class TransitionView:
    """Transition progress from individual stocks to index funds."""

    fund_value: Decimal
    fund_pct: Decimal
    stock_value: Decimal
    stock_pct: Decimal
    stock_count: int
    cash: Decimal
    total_value: Decimal
    stocks_by_asset_class: dict[str, list[StockPosition]]


def compute_transition_view(
    portfolio: Portfolio,
    mapping: SymbolMapping,
) -> TransitionView:
    """Compute transition progress and group remaining stocks."""
    fund_lots = [lot for lot in portfolio.lots if lot.symbol in mapping]
    stock_lots = [lot for lot in portfolio.lots if lot.symbol not in mapping]

    fund_value = sum(lot.market_value for lot in fund_lots)
    stock_value = sum(lot.market_value for lot in stock_lots)
    total_value = portfolio.total_value

    symbol_groups: dict[str, list[TaxLot]] = {}
    for lot in stock_lots:
        symbol_groups.setdefault(lot.symbol, []).append(lot)

    stocks_by_ac: dict[str, list[StockPosition]] = {}
    for symbol, lots in sorted(symbol_groups.items()):
        asset_class = primary_class(symbol, mapping)
        pos = StockPosition(
            symbol=symbol,
            asset_class=asset_class,
            market_value=sum(lot.market_value for lot in lots),
            lot_count=len(lots),
        )
        stocks_by_ac.setdefault(asset_class, []).append(pos)

    for ac in stocks_by_ac:
        stocks_by_ac[ac].sort(key=lambda p: p.market_value, reverse=True)

    fund_pct = fund_value / total_value if total_value else Decimal("0")
    stock_pct = stock_value / total_value if total_value else Decimal("0")

    return TransitionView(
        fund_value=fund_value,
        fund_pct=fund_pct,
        stock_value=stock_value,
        stock_pct=stock_pct,
        stock_count=len(symbol_groups),
        cash=portfolio.cash.amount,
        total_value=total_value,
        stocks_by_asset_class=stocks_by_ac,
    )


# --- P&L View ---


@dataclass(frozen=True)
class LotDetail:
    """A tax lot with wash sale flag for the P&L table."""

    symbol: str
    quantity: Decimal
    cost_basis: Decimal
    market_value: Decimal
    unrealized_pnl: Decimal
    is_long_term: bool
    days_until_long_term: int | None
    open_date: date_type
    wash_sale_restricted: bool


@dataclass(frozen=True)
class PnlView:
    """P&L summary for the dashboard."""

    total_unrealized: Decimal
    unrealized_gains: Decimal
    unrealized_losses: Decimal
    unrealized_lt_gains: Decimal
    unrealized_lt_losses: Decimal
    unrealized_st_gains: Decimal
    unrealized_st_losses: Decimal
    # Realized YTD
    total_realized: Decimal
    realized_st_gains: Decimal
    realized_st_losses: Decimal
    realized_lt_gains: Decimal
    realized_lt_losses: Decimal
    # Lot details
    lot_details: tuple[LotDetail, ...]


def compute_pnl_view(
    portfolio: Portfolio,
    equivalents: Equivalents,
    as_of: date_type | None = None,
    ytd: YtdTaxPosition | None = None,
) -> PnlView:
    """Compute P&L summary with wash sale flags."""
    as_of = as_of or date_type.today()
    if ytd is None:
        ytd = portfolio_ytd(portfolio)

    recent_buys = build_recent_buys(portfolio.lots)

    unrealized = bucket_pnl(portfolio.lots, pnl_attr="unrealized_pnl")

    lot_details: list[LotDetail] = []
    for lot in portfolio.lots:
        wash_restricted = (
            lot.unrealized_pnl < 0
            and is_wash_restricted(lot.symbol, equivalents, recent_buys, as_of)
        )
        lot_details.append(LotDetail(
            symbol=lot.symbol,
            quantity=lot.quantity,
            cost_basis=lot.cost_basis,
            market_value=lot.market_value,
            unrealized_pnl=lot.unrealized_pnl,
            is_long_term=lot.is_long_term(),
            days_until_long_term=lot.days_until_long_term(),
            open_date=lot.open_date,
            wash_sale_restricted=wash_restricted,
        ))

    return PnlView(
        total_unrealized=unrealized.net_total,
        unrealized_gains=unrealized.st_gains + unrealized.lt_gains,
        unrealized_losses=unrealized.st_losses + unrealized.lt_losses,
        unrealized_lt_gains=unrealized.lt_gains,
        unrealized_lt_losses=unrealized.lt_losses,
        unrealized_st_gains=unrealized.st_gains,
        unrealized_st_losses=unrealized.st_losses,
        total_realized=ytd.net_total,
        realized_st_gains=ytd.st_gains,
        realized_st_losses=ytd.st_losses,
        realized_lt_gains=ytd.lt_gains,
        realized_lt_losses=ytd.lt_losses,
        lot_details=tuple(lot_details),
    )


# --- Dividend View ---


@dataclass(frozen=True)
class DividendView:
    """Dividend summary and projection for the dashboard."""

    ytd_total: Decimal
    projected_eoy: Decimal
    projected_qualified: Decimal = Decimal(0)
    projected_capital_gains: Decimal = Decimal(0)
    unclassified: Decimal = Decimal(0)
    broker_interest_ytd: Decimal = Decimal(0)

    @property
    def projected_investment_income(self) -> Decimal:
        """Dividend projection plus observed interest, with no invented future interest."""
        return self.projected_eoy + self.broker_interest_ytd


def compute_dividend_view(
    portfolio: Portfolio,
    dividend_rates: dict[str, Decimal] | None = None,
) -> DividendView:
    """Compute YTD dividends received and projected EOY total.

    Args:
        portfolio: Portfolio with dividend data
        dividend_rates: Trailing annual dividend per share by symbol (from yfinance).
            If provided, projection uses these rates x current shares.
            If None, falls back to annualizing YTD payments.
    """
    from . import clock
    today = clock.today()
    day_of_year = today.timetuple().tm_yday
    year = today.year
    days_in_year = 366 if (year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)) else 365
    if dividend_rates is None:
        dividend_rates = {}

    ytd_by_symbol: dict[str, Decimal] = defaultdict(Decimal)
    for div in portfolio.dividends:
        if div.date.year == year and div.date <= today and div.tax_character != "return_of_capital":
            ytd_by_symbol[div.symbol] += div.amount

    ytd_total = sum(ytd_by_symbol.values(), Decimal("0"))
    character_by_symbol: dict[str, dict[str, Decimal]] = {}
    for div in portfolio.dividends:
        if div.date.year != year or div.date > today or div.tax_character == "return_of_capital":
            continue
        chars = character_by_symbol.setdefault(div.symbol, {})
        chars[div.tax_character] = chars.get(div.tax_character, Decimal(0)) + div.amount

    holdings: dict[str, Decimal] = defaultdict(Decimal)
    for lot in portfolio.lots:
        holdings[lot.symbol] += lot.quantity

    projected_eoy = Decimal(0)
    qualified = capital_gains = unknown = Decimal(0)
    for symbol in set(ytd_by_symbol) | set(holdings):
        shares = holdings.get(symbol, Decimal(0))
        rate = dividend_rates.get(symbol)
        ytd = ytd_by_symbol.get(symbol, Decimal(0))
        projection = max(Decimal(0), ytd) + (
            rate * shares * Decimal(days_in_year - day_of_year) / Decimal(days_in_year)
            if rate and shares > 0 else
            max(Decimal(0), ytd) * Decimal(days_in_year - day_of_year) / Decimal(day_of_year)
            if shares > 0 else Decimal(0))
        projected_eoy += projection
        chars = character_by_symbol.get(symbol, {})
        if ytd > 0:
            qualified += projection * chars.get("qualified", Decimal(0)) / ytd
            capital_gains += projection * chars.get("capital_gain", Decimal(0)) / ytd
            unknown += projection * chars.get("unknown", Decimal(0)) / ytd
        else:
            unknown += projection
    interest = (portfolio.broker_interest_ytd if portfolio.export_date
                and portfolio.export_date.year == year and today >= portfolio.export_date else Decimal(0))
    return DividendView(ytd_total, projected_eoy, qualified, capital_gains, unknown, interest)


# Re-exports for backward compatibility
from .allocation import (  # noqa: E402, F401
    AllocationRow,
    compute_allocation_view,
)
