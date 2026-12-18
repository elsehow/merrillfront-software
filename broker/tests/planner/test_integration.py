"""Integration tests for the planner package.

These tests verify package exports.
"""


class TestPackageExports:
    """Test that all expected symbols are exported from the package."""

    def test_types_exported(self):
        """Test that type classes are exported."""
        from src.planner import Cash, Portfolio, RealizedTrade, TaxLot, Trade

        assert TaxLot is not None
        assert Trade is not None
        assert Cash is not None
        assert Portfolio is not None
        assert RealizedTrade is not None

    def test_config_exported(self):
        """Test that config classes and functions are exported."""
        from src.planner import (
            Config,
            Equivalents,
            SymbolMapping,
            load_config,
            load_equivalents,
            load_symbol_mapping,
        )

        assert Config is not None
        assert SymbolMapping is not None
        assert Equivalents is not None
        assert callable(load_config)
        assert callable(load_symbol_mapping)
        assert callable(load_equivalents)

    def test_loader_exported(self):
        """Test that loader functions are exported."""
        from src.planner import ParseError, load_portfolio

        assert callable(load_portfolio)
        assert issubclass(ParseError, Exception)

    def test_exposure_exported(self):
        """Test that exposure functions are exported."""
        from src.planner import calculate_exposure, exposure_percentages

        assert callable(calculate_exposure)
        assert callable(exposure_percentages)

    def test_all_list_complete(self):
        """Test that __all__ contains all expected exports."""
        import src.planner

        expected = {
            # Types
            "TaxLot",
            "Trade",
            "Cash",
            "Portfolio",
            "RealizedTrade",
            # Config
            "Config",
            "ConfigBundle",
            "SymbolMapping",
            "Equivalents",
            "load_all",
            "load_config",
            "load_symbol_mapping",
            "load_equivalents",
            # Loading
            "load_portfolio",
            "ParseError",
            # Exposure
            "calculate_exposure",
            "exposure_percentages",
            # Consolidation
            "YtdTaxPosition",
            # Portfolio summaries
            "DividendView",
            "compute_dividend_view",
            # Tax
            "load_tax_profile",
            # Prices
            "fetch_prices",
            "refresh_portfolio_prices",
            # Wash
            "is_wash_restricted",
            # Trade plan types
            "BuyAction",
            "SellAction",
            "TradePlan",
            # CLI
            "cli",
        }

        assert set(src.planner.__all__) == expected
