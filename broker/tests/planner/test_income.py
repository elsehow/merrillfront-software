"""Tests for portfolio summaries."""

from datetime import date
from decimal import Decimal

from src.planner.income import compute_dividend_view
from src.planner.types import Cash, DividendPayment, Portfolio, TaxLot


def _lot(symbol: str, quantity: Decimal, price: Decimal) -> TaxLot:
    """Helper to create a TaxLot with minimal fields."""
    return TaxLot(
        symbol=symbol,
        quantity=quantity,
        cost_basis=quantity * price,
        open_date=date(2025, 1, 1),
        market_price=price,
        holding_period_date=date(2025, 1, 1),
    )


class TestComputeDividendView:

    def test_ytd_total(self):
        """Sums all dividend payments."""
        portfolio = Portfolio(
            lots=(_lot("AAPL", Decimal("10"), Decimal("150")),),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(),
            dividends=(
                DividendPayment(symbol="AAPL", date=date(2026, 1, 15),
                                amount=Decimal("25"), per_share=Decimal("2.50")),
                DividendPayment(symbol="AAPL", date=date(2026, 3, 15),
                                amount=Decimal("25"), per_share=Decimal("2.50")),
            ),
            export_date=date.today(),
        )
        result = compute_dividend_view(portfolio)
        assert result.ytd_total == Decimal("50")

    def test_projected_uses_rates(self):
        """Projection uses provided dividend rates × shares."""
        portfolio = Portfolio(
            lots=(_lot("AAPL", Decimal("10"), Decimal("150")),),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(),
            dividends=(),
            export_date=date.today(),
        )
        rates = {"AAPL": Decimal("4.00")}  # $4/share annual
        result = compute_dividend_view(portfolio, dividend_rates=rates)
        remaining = Decimal(365 - date.today().timetuple().tm_yday) / Decimal(365)
        assert abs(result.projected_eoy - Decimal("40") * remaining) < Decimal("0.000001")  # division order may round below a cent
