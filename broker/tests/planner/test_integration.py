"""Integration tests for the planner package.

These tests verify filter chaining and package exports.
"""

from datetime import date, timedelta
from decimal import Decimal

import pytest

from src.planner import (
    TaxLot,
    query_lots,
)


class TestFilterChaining:
    """Test the filter chaining functionality."""

    @pytest.fixture
    def mixed_lots(self) -> list[TaxLot]:
        """Create lots with mixed gains/losses and holding periods."""
        today = date.today()
        return [
            # Short-term loss
            TaxLot(
                symbol="LOSS_ST",
                quantity=Decimal("10"),
                cost_basis=Decimal("1500"),
                open_date=today - timedelta(days=100),
                market_price=Decimal("100"),
                holding_period_date=today - timedelta(days=100),
            ),
            # Long-term loss
            TaxLot(
                symbol="LOSS_LT",
                quantity=Decimal("10"),
                cost_basis=Decimal("1500"),
                open_date=today - timedelta(days=400),
                market_price=Decimal("100"),
                holding_period_date=today - timedelta(days=400),
            ),
            # Short-term gain
            TaxLot(
                symbol="GAIN_ST",
                quantity=Decimal("10"),
                cost_basis=Decimal("500"),
                open_date=today - timedelta(days=100),
                market_price=Decimal("100"),
                holding_period_date=today - timedelta(days=100),
            ),
            # Long-term gain
            TaxLot(
                symbol="GAIN_LT",
                quantity=Decimal("10"),
                cost_basis=Decimal("500"),
                open_date=today - timedelta(days=400),
                market_price=Decimal("100"),
                holding_period_date=today - timedelta(days=400),
            ),
        ]

    def test_filter_short_term_losses(self, mixed_lots: list[TaxLot]):
        """Test filtering to find short-term losses."""
        result = query_lots(mixed_lots, ["losses", "short_term"])

        assert len(result) == 1
        assert result[0].symbol == "LOSS_ST"

    def test_filter_long_term_losses(self, mixed_lots: list[TaxLot]):
        """Test filtering to find long-term losses."""
        result = query_lots(mixed_lots, ["losses", "long_term"])

        assert len(result) == 1
        assert result[0].symbol == "LOSS_LT"

    def test_filter_short_term_gains(self, mixed_lots: list[TaxLot]):
        """Test filtering to find short-term gains."""
        result = query_lots(mixed_lots, ["gains", "short_term"])

        assert len(result) == 1
        assert result[0].symbol == "GAIN_ST"

    def test_filter_long_term_gains(self, mixed_lots: list[TaxLot]):
        """Test filtering to find long-term gains."""
        result = query_lots(mixed_lots, ["gains", "long_term"])

        assert len(result) == 1
        assert result[0].symbol == "GAIN_LT"

    def test_filter_all_losses(self, mixed_lots: list[TaxLot]):
        """Test filtering to find all losses."""
        result = query_lots(mixed_lots, ["losses"])

        assert len(result) == 2
        symbols = {lot.symbol for lot in result}
        assert symbols == {"LOSS_ST", "LOSS_LT"}

    def test_filter_all_short_term(self, mixed_lots: list[TaxLot]):
        """Test filtering to find all short-term lots."""
        result = query_lots(mixed_lots, ["short_term"])

        assert len(result) == 2
        symbols = {lot.symbol for lot in result}
        assert symbols == {"LOSS_ST", "GAIN_ST"}

    def test_filter_order_matters_but_result_same(self, mixed_lots: list[TaxLot]):
        """Test that filter order doesn't affect the final result for this case."""
        result1 = query_lots(mixed_lots, ["losses", "short_term"])
        result2 = query_lots(mixed_lots, ["short_term", "losses"])

        # Both should return the same lot
        assert len(result1) == len(result2) == 1
        assert result1[0].symbol == result2[0].symbol == "LOSS_ST"

    def test_unknown_filter_raises_error(self, mixed_lots: list[TaxLot]):
        """Test that unknown filter names raise KeyError."""
        with pytest.raises(KeyError) as exc_info:
            query_lots(mixed_lots, ["nonexistent_filter"])

        assert "nonexistent_filter" in str(exc_info.value)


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
            TaxRates,
            load_config,
            load_equivalents,
            load_symbol_mapping,
        )

        assert Config is not None
        assert TaxRates is not None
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

    def test_filters_exported(self):
        """Test that filter registry and functions are exported."""
        from src.planner import FILTERS, Filter, query_lots

        assert isinstance(FILTERS, dict)
        assert Filter is not None
        assert callable(query_lots)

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
        }

        assert set(src.planner.__all__) == expected
