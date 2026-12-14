"""IBKR Portfolio Planner - Tax-efficient transition planning.

This package provides tools for planning tax-efficient portfolio transitions
from individual holdings to target fund allocations.

Example usage:
    from planner import load_portfolio, load_all

    # Load portfolio from IBKR Flex Query CSVs
    portfolio = load_portfolio(positions_path, realized_path)

    # Load configuration
    bundle = load_all(config_dir)
"""

from .types import Cash, Portfolio, RealizedTrade, TaxLot, Trade

from .config import (
    Config,
    ConfigBundle,
    Equivalents,
    SymbolMapping,
    TaxRates,
    load_all,
    load_config,
    load_equivalents,
    load_symbol_mapping,
)

from .loader import ParseError, load_portfolio

from .filters import FILTERS, Filter, query_lots

from .exposure import calculate_exposure, exposure_percentages

from .consolidation import (
    YtdTaxPosition,
    bucket_pnl,
    compute_ytd_tax_position,
)

from .reserve import ReserveEstimate, compute_loss_reserve

from .canadian_tax import (
    CanadianGainsView,
    CanadianTradeDetail,
    ProjectedCanadianGain,
    build_acb_pools,
    compute_canadian_gains,
    project_canadian_gains,
)

from .allocation import (
    AllocationRow,
    compute_allocation_view,
)

from .dashboard_data import (
    DividendView,
    LotDetail,
    PnlView,
    StockPosition,
    TransitionView,
    compute_dividend_view,
    compute_pnl_view,
    compute_transition_view,
)

from .tax import estimate_annual_tax, load_tax_profile

from .prices import fetch_dividend_rates, fetch_fx_rates, fetch_historical_values, fetch_prices, refresh_portfolio_prices

from .wash import build_recent_buys, build_recent_sells, is_wash_restricted

from .optimizer.trade_plan import BuyAction, SellAction, TradePlan

from .views import (
    AllocationRowView,
    HarvestStats,
    MovesView,
    PortfolioView,
    TaxView,
)

from .cli import main as cli


__all__ = [
    # Types
    "TaxLot",
    "Trade",
    "Cash",
    "Portfolio",
    "RealizedTrade",
    # Config
    "Config",
    "ConfigBundle",
    "TaxRates",
    "SymbolMapping",
    "Equivalents",
    "load_all",
    "load_config",
    "load_symbol_mapping",
    "load_equivalents",
    # Loading
    "load_portfolio",
    "ParseError",
    # Filters
    "FILTERS",
    "Filter",
    "query_lots",
    # Exposure
    "calculate_exposure",
    "exposure_percentages",
    # Consolidation
    "YtdTaxPosition",
    "bucket_pnl",
    "compute_ytd_tax_position",
    # Reserve
    "ReserveEstimate",
    "compute_loss_reserve",
    # Canadian Tax
    "CanadianGainsView",
    "CanadianTradeDetail",
    "ProjectedCanadianGain",
    "build_acb_pools",
    "compute_canadian_gains",
    "project_canadian_gains",
    # Allocation
    "AllocationRow",
    "compute_allocation_view",
    # Portfolio summaries
    "DividendView",
    "LotDetail",
    "PnlView",
    "StockPosition",
    "TransitionView",
    "compute_dividend_view",
    "compute_pnl_view",
    "compute_transition_view",
    # Tax
    "estimate_annual_tax",
    "load_tax_profile",
    # Prices
    "fetch_dividend_rates",
    "fetch_fx_rates",
    "fetch_historical_values",
    "fetch_prices",
    "refresh_portfolio_prices",
    # Wash
    "build_recent_sells",
    "is_wash_restricted",
    # Trade plan types
    "BuyAction",
    "SellAction",
    "TradePlan",
    # Views
    "AllocationRowView",
    "HarvestStats",
    "MovesView",
    "PortfolioView",
    "TaxView",
    # CLI
    "cli",
]
