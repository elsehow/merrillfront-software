"""Tests for allocation view computation."""

from datetime import date
from decimal import Decimal

from src.planner.allocation import compute_allocation_view
from src.planner.config import SymbolMapping
from src.planner.types import Cash, Portfolio, TaxLot


# ── Fixtures ──────────────────────────────────────────────────────────────


def _lot(symbol: str, quantity: Decimal, price: Decimal) -> TaxLot:
    return TaxLot(
        symbol=symbol,
        quantity=quantity,
        cost_basis=quantity * price,
        open_date=date(2025, 1, 1),
        market_price=price,
        holding_period_date=date(2025, 1, 1),
    )


def _mapping() -> SymbolMapping:
    return SymbolMapping(
        _mappings={
            "VTI": {"US": Decimal("1")},
            "VEA": {"Intl": Decimal("1")},
            "BND": {"Bonds": Decimal("1")},
        },
        _default={"US": Decimal("1")},
        _strict=False,
    )


def _portfolio(
    lots: tuple[TaxLot, ...],
    cash: Decimal = Decimal("0"),
) -> Portfolio:
    return Portfolio(
        lots=lots,
        cash=Cash(currency="USD", amount=cash),
        realized_trades=(),
        dividends=(),
        export_date=date(2026, 3, 28),
    )


# ── compute_allocation_view ──────────────────────────────────────────────


class TestComputeAllocationView:

    def test_basic_allocation(self):
        """Portfolio with known allocation computes correct percentages."""
        portfolio = _portfolio(
            lots=(
                _lot("VTI", Decimal("60"), Decimal("100")),  # $6000
                _lot("BND", Decimal("40"), Decimal("100")),  # $4000
            ),
        )
        target = {"US": Decimal("0.50"), "Bonds": Decimal("0.50")}
        result = compute_allocation_view(portfolio, _mapping(), target)

        assert result["US"].actual_pct == Decimal("0.6")
        assert result["US"].target_pct == Decimal("0.50")
        assert result["US"].diff_pct == Decimal("0.1")
        assert result["Bonds"].actual_pct == Decimal("0.4")
        assert result["Bonds"].diff_pct == Decimal("-0.1")

    def test_missing_asset_class_shows_zero(self):
        """Asset classes in target but not in portfolio show 0% actual."""
        portfolio = _portfolio(
            lots=(
                _lot("VTI", Decimal("100"), Decimal("100")),
            ),
        )
        target = {"US": Decimal("0.60"), "Bonds": Decimal("0.40")}
        result = compute_allocation_view(portfolio, _mapping(), target)

        assert result["Bonds"].actual_pct == Decimal("0")
        assert result["Bonds"].actual_dollars == Decimal("0")
