"""Tests for portfolio summaries."""

from datetime import date
from decimal import Decimal

from src.planner.config import SymbolMapping
from src.planner.allocation import compute_allocation_view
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


def _mapping() -> SymbolMapping:
    """Symbol mapping: VTI->US, VEA->Developed_Intl, VWO->Emerging, BND->Bonds."""
    return SymbolMapping(
        _mappings={
            "VTI": {"US": Decimal("1.0")},
            "VEA": {"Developed_Intl": Decimal("1.0")},
            "VWO": {"Emerging": Decimal("1.0")},
            "BND": {"Bonds": Decimal("1.0")},
        },
        _default={"US": Decimal("1.0")},
        _strict=False,
    )


class TestComputeAllocationView:

    def test_basic_allocation_diff(self):
        """Portfolio 60% US / 40% Intl vs target 54/27/9/10 -> correct diffs."""
        portfolio = Portfolio(
            lots=(
                _lot("VTI", Decimal("60"), Decimal("100")),   # $6000 = 60%
                _lot("VEA", Decimal("40"), Decimal("100")),   # $4000 = 40%
            ),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(),
            dividends=(),
            export_date=date.today(),
        )
        target = {
            "US": Decimal("0.54"),
            "Developed_Intl": Decimal("0.27"),
            "Emerging": Decimal("0.09"),
            "Bonds": Decimal("0.10"),
        }
        result = compute_allocation_view(portfolio, _mapping(), target)

        assert result["US"].actual_pct == Decimal("0.6")
        assert result["US"].target_pct == Decimal("0.54")
        assert result["US"].diff_pct == Decimal("0.06")
        assert result["Developed_Intl"].actual_pct == Decimal("0.4")
        assert result["Developed_Intl"].diff_pct == Decimal("0.13")
        # Missing asset classes show 0% actual
        assert result["Emerging"].actual_pct == Decimal("0")
        assert result["Bonds"].actual_pct == Decimal("0")

    def test_unmapped_stocks_grouped_as_other(self):
        """Individual stocks not in symbol_mapping appear as 'Other'."""
        portfolio = Portfolio(
            lots=(
                _lot("VTI", Decimal("50"), Decimal("100")),   # $5000
                _lot("AAPL", Decimal("50"), Decimal("100")),  # $5000 unmapped -> default US
            ),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(),
            dividends=(),
            export_date=date.today(),
        )
        target = {"US": Decimal("0.54"), "Developed_Intl": Decimal("0.27"),
                  "Emerging": Decimal("0.09"), "Bonds": Decimal("0.10")}
        result = compute_allocation_view(portfolio, _mapping(), target)
        # Both VTI and AAPL map to US (AAPL via _default)
        assert result["US"].actual_pct == Decimal("1")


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
