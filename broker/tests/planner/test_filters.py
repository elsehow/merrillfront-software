"""Tests for filter registry and query_lots function."""

from datetime import date, timedelta
from decimal import Decimal

import pytest

from src.planner import clock
from src.planner.types import TaxLot
from src.planner.filters import FILTERS, query_lots, losses, gains, short_term, long_term, converting_soon


# Every lot is aged from a pinned "today" so the day counts below are exact
# whatever the wall clock says (a Feb 29 inside the window shifts them).
AS_OF = date(2026, 9, 2)


@pytest.fixture(autouse=True)
def _pinned_clock():
    with clock.freeze(AS_OF):
        yield


def make_lot(
    symbol: str = "VTI",
    quantity: Decimal = Decimal("10"),
    cost_basis: Decimal = Decimal("1000"),
    market_price: Decimal = Decimal("100"),
    days_held: int = 100,
) -> TaxLot:
    """Helper to build test TaxLots with sensible defaults.

    Args:
        symbol: Ticker symbol.
        quantity: Number of shares.
        cost_basis: Total cost basis.
        market_price: Current price per share.
        days_held: Days since holding_period_date (affects is_long_term).

    Returns:
        A TaxLot with computed unrealized_pnl based on quantity * market_price - cost_basis.
    """
    holding_period_date = AS_OF - timedelta(days=days_held)
    return TaxLot(
        symbol=symbol,
        quantity=quantity,
        cost_basis=cost_basis,
        open_date=holding_period_date,
        market_price=market_price,
        holding_period_date=holding_period_date,
    )


class TestFilters:
    """Tests for individual filter functions."""

    def test_losses_filter(self):
        """losses() returns lots with unrealized_pnl < 0."""
        # Loss: market_value (10 * 80 = 800) < cost_basis (1000) => pnl = -200
        loss_lot = make_lot(cost_basis=Decimal("1000"), market_price=Decimal("80"))
        # Gain: market_value (10 * 120 = 1200) > cost_basis (1000) => pnl = 200
        gain_lot = make_lot(cost_basis=Decimal("1000"), market_price=Decimal("120"))
        # Breakeven: market_value (10 * 100 = 1000) == cost_basis (1000) => pnl = 0
        breakeven_lot = make_lot(cost_basis=Decimal("1000"), market_price=Decimal("100"))

        lots = [loss_lot, gain_lot, breakeven_lot]
        result = losses(lots)

        assert len(result) == 1
        assert result[0] is loss_lot

    def test_gains_filter(self):
        """gains() returns lots with unrealized_pnl > 0."""
        loss_lot = make_lot(cost_basis=Decimal("1000"), market_price=Decimal("80"))
        gain_lot = make_lot(cost_basis=Decimal("1000"), market_price=Decimal("120"))
        breakeven_lot = make_lot(cost_basis=Decimal("1000"), market_price=Decimal("100"))

        lots = [loss_lot, gain_lot, breakeven_lot]
        result = gains(lots)

        assert len(result) == 1
        assert result[0] is gain_lot

    def test_short_term_filter(self):
        """short_term() returns lots where is_long_term is False."""
        # Short-term: held 100 days
        short_lot = make_lot(days_held=100)
        # Long-term: held 400 days (past the anniversary)
        long_lot = make_lot(days_held=400)

        lots = [short_lot, long_lot]
        result = short_term(lots)

        assert len(result) == 1
        assert result[0] is short_lot

    def test_long_term_filter(self):
        """long_term() returns lots where is_long_term is True."""
        short_lot = make_lot(days_held=100)
        long_lot = make_lot(days_held=400)

        lots = [short_lot, long_lot]
        result = long_term(lots)

        assert len(result) == 1
        assert result[0] is long_lot

    def test_converting_soon_filter(self):
        """converting_soon() returns lots with days_until_long_term <= 30."""
        # Converting soon: held since 2025-09-27 => long-term 2026-09-28, 26 days
        converting_lot = make_lot(days_held=340)
        # Not converting soon: held since 2026-05-25 => 266 days
        not_converting_lot = make_lot(days_held=100)
        # Already long-term: 400 days held => None days until long-term
        long_term_lot = make_lot(days_held=400)

        lots = [converting_lot, not_converting_lot, long_term_lot]
        result = converting_soon(lots)

        assert len(result) == 1
        assert result[0] is converting_lot


class TestQueryLots:
    """Tests for query_lots function."""

    def test_chains_multiple_filters(self):
        """query_lots(lots, ["losses", "short_term"]) chains filters correctly."""
        # Short-term loss
        short_loss = make_lot(
            symbol="LOSS_SHORT",
            cost_basis=Decimal("1000"),
            market_price=Decimal("80"),
            days_held=100,
        )
        # Long-term loss
        long_loss = make_lot(
            symbol="LOSS_LONG",
            cost_basis=Decimal("1000"),
            market_price=Decimal("80"),
            days_held=400,
        )
        # Short-term gain
        short_gain = make_lot(
            symbol="GAIN_SHORT",
            cost_basis=Decimal("1000"),
            market_price=Decimal("120"),
            days_held=100,
        )
        # Long-term gain
        long_gain = make_lot(
            symbol="GAIN_LONG",
            cost_basis=Decimal("1000"),
            market_price=Decimal("120"),
            days_held=400,
        )

        lots = [short_loss, long_loss, short_gain, long_gain]
        result = query_lots(lots, ["losses", "short_term"])

        assert len(result) == 1
        assert result[0] is short_loss

    def test_single_filter(self):
        """query_lots works with a single filter."""
        loss_lot = make_lot(cost_basis=Decimal("1000"), market_price=Decimal("80"))
        gain_lot = make_lot(cost_basis=Decimal("1000"), market_price=Decimal("120"))

        result = query_lots([loss_lot, gain_lot], ["losses"])

        assert len(result) == 1
        assert result[0] is loss_lot

    def test_empty_filter_list_returns_all(self):
        """query_lots with empty filter list returns all lots unchanged."""
        lot1 = make_lot(symbol="A")
        lot2 = make_lot(symbol="B")

        result = query_lots([lot1, lot2], [])

        assert len(result) == 2
        assert lot1 in result
        assert lot2 in result

    def test_unknown_filter_raises_keyerror(self):
        """query_lots raises KeyError for unknown filter names."""
        lot = make_lot()

        with pytest.raises(KeyError) as exc_info:
            query_lots([lot], ["nonexistent_filter"])

        assert "Unknown filter: 'nonexistent_filter'" in str(exc_info.value)


class TestFilterDiscovery:
    """Tests for filter registry discovery."""

    def test_filters_have_descriptions(self):
        """All registered FILTERS have non-empty descriptions."""
        assert len(FILTERS) > 0, "FILTERS registry should not be empty"

        for name, filter_obj in FILTERS.items():
            assert filter_obj.description, f"Filter '{name}' has empty description"
            assert len(filter_obj.description) > 0, f"Filter '{name}' has empty description"

    def test_list_filters(self):
        """FILTERS contains all expected filter names."""
        expected_filters = {"losses", "gains", "short_term", "long_term", "converting_soon"}
        actual_filters = set(FILTERS.keys())

        assert expected_filters <= actual_filters, (
            f"Missing filters: {expected_filters - actual_filters}"
        )

    def test_filter_names_match_keys(self):
        """Each Filter's name attribute matches its registry key."""
        for key, filter_obj in FILTERS.items():
            assert filter_obj.name == key, (
                f"Filter key '{key}' doesn't match filter.name '{filter_obj.name}'"
            )
