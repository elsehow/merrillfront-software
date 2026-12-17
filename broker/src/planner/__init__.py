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

from importlib import import_module
import sys
from types import ModuleType


def _exports(package, groups):
    """Expose the package API without loading unrelated commands or starting native tools."""
    modules = {name: module for module, names in groups.items() for name in names}

    def resolve(name):
        if name not in modules:
            raise AttributeError(f"module {package!r} has no attribute {name!r}")
        module = import_module(f"{package}.{modules[name]}")
        value = getattr(module, "main" if name == "cli" else name)
        vars(sys.modules[package])[name] = value
        return value

    return list(modules), resolve


class _Planner(ModuleType):
    # The historical public name planner.cli is the Click command. Importing
    # planner.cli directly would otherwise replace that alias with the module.
    def __setattr__(self, name, value):
        if name == "cli" and isinstance(value, ModuleType):
            value = value.main
        super().__setattr__(name, value)


sys.modules[__name__].__class__ = _Planner
__all__, __getattr__ = _exports(__name__, {
    "types": ("Cash", "Portfolio", "RealizedTrade", "TaxLot", "Trade",),
    "config": (
        "Config", "ConfigBundle", "Equivalents", "SymbolMapping", "TaxRates", "load_all",
        "load_config", "load_equivalents", "load_symbol_mapping",
    ),
    "loader": ("ParseError", "load_portfolio",),
    "filters": ("FILTERS", "Filter", "query_lots",),
    "exposure": ("calculate_exposure", "exposure_percentages",),
    "consolidation": ("YtdTaxPosition", "bucket_pnl", "compute_ytd_tax_position",),
    "reserve": ("ReserveEstimate", "compute_loss_reserve",),
    "canadian_tax": (
        "CanadianGainsView", "CanadianTradeDetail", "ProjectedCanadianGain", "build_acb_pools",
        "compute_canadian_gains", "project_canadian_gains",
    ),
    "allocation": ("AllocationRow", "compute_allocation_view",),
    "dashboard_data": (
        "DividendView", "LotDetail", "PnlView", "StockPosition", "TransitionView",
        "compute_dividend_view", "compute_pnl_view", "compute_transition_view",
    ),
    "tax": ("estimate_annual_tax", "load_tax_profile",),
    "prices": (
        "fetch_dividend_rates", "fetch_fx_rates", "fetch_historical_values", "fetch_prices",
        "refresh_portfolio_prices",
    ),
    "wash": ("build_recent_buys", "build_recent_sells", "is_wash_restricted",),
    "optimizer.trade_plan": ("BuyAction", "SellAction", "TradePlan",),
    "views": ("AllocationRowView", "HarvestStats", "MovesView", "PortfolioView", "TaxView",),
    "cli": ("cli",),
})
__all__.remove("build_recent_buys")  # Historically available only by explicit import.
