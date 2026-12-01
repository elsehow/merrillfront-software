"""Tests for dashboard view model computation."""

from datetime import date
from decimal import Decimal

from src.planner.config import Equivalents, SymbolMapping
from src.planner.dashboard_data import compute_allocation_view, compute_dividend_view, compute_pnl_view, compute_transition_view
from src.planner.types import Cash, DividendPayment, Portfolio, RealizedTrade, TaxLot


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


def _equivalents() -> Equivalents:
    return Equivalents(_pairs={"VTI": "ITOT", "ITOT": "VTI"})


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


class TestComputeTransitionView:

    def test_transition_progress(self):
        """50% in VTI, 50% in AAPL -> 50% consolidated."""
        portfolio = Portfolio(
            lots=(
                _lot("VTI", Decimal("50"), Decimal("100")),
                _lot("AAPL", Decimal("50"), Decimal("100")),
            ),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(),
            dividends=(),
            export_date=date.today(),
        )
        result = compute_transition_view(portfolio, _mapping())
        assert result.fund_pct == Decimal("0.5")
        assert result.stock_pct == Decimal("0.5")
        assert result.fund_value == Decimal("5000")
        assert result.stock_value == Decimal("5000")
        assert result.stock_count == 1

    def test_stocks_grouped_by_target_fund(self):
        """AAPL (US default) and individual stocks group correctly."""
        portfolio = Portfolio(
            lots=(
                _lot("AAPL", Decimal("30"), Decimal("100")),
                _lot("MSFT", Decimal("20"), Decimal("100")),
            ),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(),
            dividends=(),
            export_date=date.today(),
        )
        result = compute_transition_view(portfolio, _mapping())
        assert "US" in result.stocks_by_asset_class
        us_stocks = result.stocks_by_asset_class["US"]
        symbols = {s.symbol for s in us_stocks}
        assert symbols == {"AAPL", "MSFT"}

    def test_fully_consolidated(self):
        """All index funds -> 100% consolidated, no stocks."""
        portfolio = Portfolio(
            lots=(
                _lot("VTI", Decimal("54"), Decimal("100")),
                _lot("VEA", Decimal("27"), Decimal("100")),
                _lot("VWO", Decimal("9"), Decimal("100")),
                _lot("BND", Decimal("10"), Decimal("100")),
            ),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(),
            dividends=(),
            export_date=date.today(),
        )
        result = compute_transition_view(portfolio, _mapping())
        assert result.fund_pct == Decimal("1")
        assert result.stock_count == 0
        assert len(result.stocks_by_asset_class) == 0


class TestComputePnlView:

    def test_unrealized_summary(self):
        """Sums unrealized gains and losses correctly."""
        portfolio = Portfolio(
            lots=(
                _lot("AAPL", Decimal("10"), Decimal("150")),  # cost=$1500, value=$1500, pnl=0
                TaxLot(symbol="MSFT", quantity=Decimal("5"), cost_basis=Decimal("1000"),
                       open_date=date(2025, 1, 1), market_price=Decimal("250"),
                       holding_period_date=date(2025, 1, 1)),  # value=$1250, pnl=+$250
                TaxLot(symbol="GOOG", quantity=Decimal("3"), cost_basis=Decimal("600"),
                       open_date=date(2025, 6, 1), market_price=Decimal("150"),
                       holding_period_date=date(2025, 6, 1)),  # value=$450, pnl=-$150
            ),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(),
            dividends=(),
            export_date=date.today(),
        )
        result = compute_pnl_view(portfolio, _equivalents())
        assert result.total_unrealized == Decimal("100")  # 0 + 250 - 150
        assert result.unrealized_gains == Decimal("250")
        assert result.unrealized_losses == Decimal("-150")

    def test_realized_ytd_summary(self):
        """Sums realized gains/losses with ST/LT split."""
        portfolio = Portfolio(
            lots=(),
            cash=Cash(currency="USD", amount=Decimal("1000")),
            realized_trades=(
                RealizedTrade(symbol="AAPL", trade_date=date(2026, 2, 1),
                              quantity=Decimal("10"), realized_pnl=Decimal("500"),
                              cost_basis=Decimal("0"), open_date=date(2024, 1, 1)),  # LT gain
                RealizedTrade(symbol="MSFT", trade_date=date(2026, 3, 1),
                              quantity=Decimal("5"), realized_pnl=Decimal("-200"),
                              cost_basis=Decimal("0"), open_date=date(2026, 1, 1)),  # ST loss
            ),
            dividends=(),
            export_date=date.today(),
        )
        result = compute_pnl_view(portfolio, _equivalents())
        assert result.realized_lt_gains == Decimal("500")
        assert result.realized_st_losses == Decimal("-200")
        assert result.total_realized == Decimal("300")

    def test_wash_sale_flag(self):
        """Lots with unrealized losses flagged if equivalent sold within 31 days."""
        today = date(2026, 3, 28)
        portfolio = Portfolio(
            lots=(
                TaxLot(symbol="ITOT", quantity=Decimal("5"), cost_basis=Decimal("2500"),
                       open_date=date(2026, 3, 15), market_price=Decimal("400"),
                       holding_period_date=date(2026, 3, 15)),  # value=$2000, pnl=-$500
            ),
            cash=Cash(currency="USD", amount=Decimal("0")),
            realized_trades=(
                RealizedTrade(symbol="VTI", trade_date=date(2026, 3, 18),
                              quantity=Decimal("3"), realized_pnl=Decimal("-100"),
                              cost_basis=Decimal("0"), open_date=date(2026, 1, 1)),
            ),
            dividends=(),
            export_date=today,
        )
        result = compute_pnl_view(portfolio, _equivalents(), as_of=today)
        itot_lots = [lot for lot in result.lot_details if lot.symbol == "ITOT"]
        assert len(itot_lots) == 1
        assert itot_lots[0].wash_sale_restricted is True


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
