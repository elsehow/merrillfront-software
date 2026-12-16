"""Tests for Canadian capital gains computation (ACB-based)."""

from datetime import date
from decimal import Decimal

import pytest

from src.planner.canadian_tax import (
    CanadianGainsView,
    CanadianTradeDetail,
    _AcbPool,
    _apply_inclusion_rate,
    _get_fx_rate,
    build_acb_pools,
    compute_canadian_gains,
    project_canadian_gains,
)
from src.planner.types import Cash, Portfolio, RealizedTrade, TaxLot


def _trade(
    symbol: str = "AAPL",
    trade_date: date = date(2026, 3, 15),
    quantity: Decimal = Decimal("10"),
    realized_pnl: Decimal = Decimal("100"),
    cost_basis: Decimal = Decimal("1000"),
    open_date: date = date(2025, 6, 1),
) -> RealizedTrade:
    return RealizedTrade(
        symbol=symbol, trade_date=trade_date, quantity=quantity,
        realized_pnl=realized_pnl, cost_basis=cost_basis, open_date=open_date,
    )


def _lot(
    symbol: str = "AAPL",
    quantity: Decimal = Decimal("10"),
    cost_basis: Decimal = Decimal("1000"),
    open_date: date = date(2025, 6, 1),
    market_price: Decimal = Decimal("110"),
) -> TaxLot:
    return TaxLot(
        symbol=symbol, quantity=quantity, cost_basis=cost_basis,
        open_date=open_date, market_price=market_price,
        holding_period_date=open_date,
    )


def _portfolio(lots=(), realized_trades=(), cash=Decimal("0")) -> Portfolio:
    return Portfolio(
        lots=tuple(lots), cash=Cash(currency="USD", amount=cash),
        realized_trades=tuple(realized_trades), dividends=(),
        export_date=date(2026, 3, 30),
    )


FLAT_FX = {
    date(2025, 1, 1): Decimal("1.35"),
    date(2025, 6, 1): Decimal("1.35"),
    date(2025, 9, 1): Decimal("1.35"),
    date(2026, 3, 15): Decimal("1.35"),
}


class TestGetFxRate:

    def test_exact_match(self):
        assert _get_fx_rate({date(2026, 3, 15): Decimal("1.38")}, date(2026, 3, 15)) == Decimal("1.38")

    def test_fallback_to_nearest_prior(self):
        rates = {date(2026, 3, 13): Decimal("1.37"), date(2026, 3, 14): Decimal("1.38")}
        assert _get_fx_rate(rates, date(2026, 3, 15)) == Decimal("1.38")

    def test_fallback_to_earliest_when_all_after(self):
        assert _get_fx_rate({date(2026, 4, 1): Decimal("1.40")}, date(2026, 3, 15)) == Decimal("1.40")

    def test_empty_rates_returns_default(self):
        assert _get_fx_rate({}, date(2026, 3, 15)) == Decimal("1.35")


class TestAcbPool:

    def test_empty_pool(self):
        pool = _AcbPool()
        assert pool.per_share == Decimal("0")
        assert pool.total_shares == Decimal("0")

    def test_single_purchase(self):
        pool = _AcbPool()
        pool.add_shares(Decimal("100"), Decimal("13500"))  # 100 shares, C$135/share
        assert pool.per_share == Decimal("135")
        assert pool.total_shares == Decimal("100")

    def test_two_purchases_average(self):
        pool = _AcbPool()
        pool.add_shares(Decimal("100"), Decimal("13000"))  # 100 @ C$130
        pool.add_shares(Decimal("100"), Decimal("14000"))  # 100 @ C$140
        # ACB = 27000 / 200 = C$135/share
        assert pool.total_shares == Decimal("200")
        assert pool.per_share == Decimal("135")

    def test_sell_reduces_pool(self):
        pool = _AcbPool()
        pool.add_shares(Decimal("200"), Decimal("27000"))  # 200 @ C$135
        cost = pool.remove_shares(Decimal("50"))
        assert cost == Decimal("6750")  # 50 * 135
        assert pool.total_shares == Decimal("150")
        assert pool.total_cad_cost == Decimal("20250")  # 150 * 135

    def test_sell_all_empties_pool(self):
        pool = _AcbPool()
        pool.add_shares(Decimal("100"), Decimal("13500"))
        cost = pool.remove_shares(Decimal("100"))
        assert cost == Decimal("13500")
        assert pool.total_shares == Decimal("0")
        assert pool.total_cad_cost == Decimal("0")

    def test_sell_more_than_held_caps(self):
        pool = _AcbPool()
        pool.add_shares(Decimal("50"), Decimal("5000"))
        cost = pool.remove_shares(Decimal("100"))  # try to sell 100 but only hold 50
        assert cost == Decimal("5000")
        assert pool.total_shares == Decimal("0")


class TestComputeCanadianGainsLotLevel:
    """Tests for lot-level fallback (no portfolio provided)."""

    def test_empty_trades(self):
        result = compute_canadian_gains((), {})
        assert result.net_cad_gain == Decimal("0")
        assert len(result.trades) == 0

    def test_single_gain_flat_fx(self):
        trade = _trade(realized_pnl=Decimal("100"), cost_basis=Decimal("1000"))
        result = compute_canadian_gains((trade,), FLAT_FX)
        # USD: proceeds=1100, cost=1000. At 1.35: CAD gain = 100 * 1.35 = 135
        assert result.net_cad_gain == Decimal("135.00")

    def test_single_loss_flat_fx(self):
        trade = _trade(realized_pnl=Decimal("-50"), cost_basis=Decimal("1000"))
        result = compute_canadian_gains((trade,), FLAT_FX)
        assert result.net_cad_gain == Decimal("-67.50")
        assert result.taxable_gain == Decimal("0.00")

    def test_loss_carryforward(self):
        trade = _trade(realized_pnl=Decimal("500"), cost_basis=Decimal("1000"))
        result = compute_canadian_gains((trade,), FLAT_FX, net_capital_loss_cad=Decimal("200"))
        # Gross 675 -> taxable 337.50 (50%), then the 200 allowable balance
        # comes off THAT: taxable 137.50. Restated gross: 675*137.5/337.5.
        assert result.net_cad_gain == Decimal("675.00")
        assert result.loss_carryforward_applied == Decimal("200")
        assert result.taxable_gain == Decimal("137.500")
        assert result.net_after_carryforward == Decimal("275.00")


class TestComputeCanadianGainsACB:
    """Tests for true ACB computation (with portfolio)."""

    def test_reconciled_lots_use_the_shared_pool_during_replay(self, monkeypatch):
        def unexpected_legacy_operation(*_):
            raise AssertionError("representable replay should use the shared pool")

        monkeypatch.setattr(_AcbPool, "add_shares", unexpected_legacy_operation)
        monkeypatch.setattr(_AcbPool, "remove_shares", unexpected_legacy_operation)
        sold = _trade(symbol="ABC", quantity=Decimal("2.50"), cost_basis=Decimal("25"),
                      realized_pnl=Decimal("5"), open_date=date(2025, 6, 1),
                      trade_date=date(2026, 3, 15))
        book = _portfolio(realized_trades=[sold])
        report = compute_canadian_gains((sold,), FLAT_FX, portfolio=book)
        assert report.trades[0].cad_acb_cost == Decimal("33.75")
        assert report.net_cad_gain == Decimal("6.75")

    def test_single_lot_single_sale_flat_fx(self):
        """One purchase, one sale, flat FX — ACB matches lot-level."""
        lot = _lot(symbol="X", quantity=Decimal("10"), cost_basis=Decimal("1000"),
                   open_date=date(2025, 6, 1))
        trade = _trade(symbol="X", quantity=Decimal("10"), cost_basis=Decimal("1000"),
                       realized_pnl=Decimal("100"), open_date=date(2025, 6, 1),
                       trade_date=date(2026, 3, 15))
        # No remaining lots (all sold)
        p = _portfolio(lots=[], realized_trades=[trade])
        result = compute_canadian_gains((trade,), FLAT_FX, portfolio=p)

        assert len(result.trades) == 1
        # ACB: one purchase of $1000 at 1.35 = C$1350, then sell 10 shares
        # Proceeds: $1100 * 1.35 = C$1485
        # ACB cost: C$1350 (10 shares at C$135/share)
        # Gain: C$135
        assert result.net_cad_gain == Decimal("135.00")

    def test_two_purchases_different_fx_then_sell(self):
        """Two purchases at different FX rates, then sell all — ACB averages the CAD costs."""
        # Purchase 1: 100 shares at $100/share when 1 USD = 1.30 CAD
        # Purchase 2: 100 shares at $120/share when 1 USD = 1.40 CAD
        fx = {
            date(2025, 1, 1): Decimal("1.30"),
            date(2025, 9, 1): Decimal("1.40"),
            date(2026, 3, 15): Decimal("1.35"),
        }

        # Both lots are now sold — they appear only in realized_trades
        trade1 = _trade(symbol="X", quantity=Decimal("100"), cost_basis=Decimal("10000"),
                        realized_pnl=Decimal("500"), open_date=date(2025, 1, 1),
                        trade_date=date(2026, 3, 15))
        trade2 = _trade(symbol="X", quantity=Decimal("100"), cost_basis=Decimal("12000"),
                        realized_pnl=Decimal("-500"), open_date=date(2025, 9, 1),
                        trade_date=date(2026, 3, 15))

        p = _portfolio(lots=[], realized_trades=[trade1, trade2])
        result = compute_canadian_gains((trade1, trade2), fx, portfolio=p)

        # Purchases:
        # P1: 100 shares, $10000 * 1.30 = C$13,000
        # P2: 100 shares, $12000 * 1.40 = C$16,800
        # ACB pool: 200 shares, C$29,800 → C$149/share
        #
        # Sale of trade1 (100 shares): proceeds = $10500 * 1.35 = C$14,175
        # ACB cost = 100 * 149 = C$14,900
        # CAD gain = 14175 - 14900 = -C$725
        #
        # After trade1: pool = 100 shares, C$14,900
        #
        # Sale of trade2 (100 shares): proceeds = $11500 * 1.35 = C$15,525
        # ACB cost = 100 * 149 = C$14,900
        # CAD gain = 15525 - 14900 = C$625
        #
        # Net: -725 + 625 = -C$100

        assert len(result.trades) == 2
        assert result.trades[0].cad_gain == Decimal("-725.0")
        assert result.trades[1].cad_gain == Decimal("625.0")
        assert result.net_cad_gain == Decimal("-100.0")

    def test_partial_sale_uses_acb(self):
        """Sell some shares, keep others — ACB applied to sold shares."""
        # Buy 200 shares at $100 when FX=1.35
        # Sell 50 shares at $110 when FX=1.35
        # Still holding 150 shares
        fx = {
            date(2025, 6, 1): Decimal("1.35"),
            date(2026, 3, 15): Decimal("1.35"),
        }

        held_lot = _lot(symbol="X", quantity=Decimal("150"), cost_basis=Decimal("15000"),
                        open_date=date(2025, 6, 1), market_price=Decimal("110"))
        sold_trade = _trade(symbol="X", quantity=Decimal("50"), cost_basis=Decimal("5000"),
                            realized_pnl=Decimal("500"), open_date=date(2025, 6, 1),
                            trade_date=date(2026, 3, 15))

        p = _portfolio(lots=[held_lot], realized_trades=[sold_trade])
        result = compute_canadian_gains((sold_trade,), fx, portfolio=p)

        # Total purchase: 200 shares, $20000 * 1.35 = C$27,000 → ACB = C$135/share
        # Sale: 50 shares, proceeds = $5500 * 1.35 = C$7,425
        # ACB cost: 50 * 135 = C$6,750
        # Gain: C$675
        assert len(result.trades) == 1
        assert result.trades[0].cad_gain == Decimal("675.0")

    def test_acb_differs_from_fifo(self):
        """Demonstrate that ACB gives a different result than FIFO lot-level."""
        # Buy 100 shares at $80 (cheap lot), then 100 at $120 (expensive lot)
        # Sell the cheap lot (FIFO). FIFO gain is high. ACB gain is lower because
        # ACB averages the two purchase prices.
        fx = {
            date(2025, 1, 1): Decimal("1.35"),
            date(2025, 9, 1): Decimal("1.35"),
            date(2026, 3, 15): Decimal("1.35"),
        }

        # The cheap lot was sold — appears in realized_trades
        sold_cheap = _trade(symbol="X", quantity=Decimal("100"), cost_basis=Decimal("8000"),
                            realized_pnl=Decimal("3000"),  # sold at $110, cost $80
                            open_date=date(2025, 1, 1), trade_date=date(2026, 3, 15))

        # The expensive lot is still held
        held_expensive = _lot(symbol="X", quantity=Decimal("100"), cost_basis=Decimal("12000"),
                              open_date=date(2025, 9, 1), market_price=Decimal("110"))

        p = _portfolio(lots=[held_expensive], realized_trades=[sold_cheap])

        # ACB computation
        acb_result = compute_canadian_gains((sold_cheap,), fx, portfolio=p)

        # Lot-level computation (no portfolio)
        fifo_result = compute_canadian_gains((sold_cheap,), fx)

        # FIFO: cost=$8000, proceeds=$11000, gain=$3000, CAD gain = $3000*1.35 = C$4050
        assert fifo_result.net_cad_gain == Decimal("4050.00")

        # ACB: pool has 200 shares at ($8000+$12000)*1.35 = C$27,000 → C$135/share
        # Sale: 100 shares, proceeds=$11000*1.35=C$14,850, ACB cost=100*135=C$13,500
        # Gain: C$1,350
        assert acb_result.net_cad_gain == Decimal("1350.0")

        # ACB gives a LOWER gain because the expensive lot pulls up the average cost
        assert acb_result.net_cad_gain < fifo_result.net_cad_gain

    def test_fx_affects_acb(self):
        """Different FX rates on purchase dates create different ACB than flat conversion."""
        # Buy 100 shares at $100 when USD was cheap (1.25 CAD)
        # Buy 100 shares at $100 when USD was expensive (1.45 CAD)
        # ACB: (100*100*1.25 + 100*100*1.45) / 200 = (12500+14500)/200 = C$135/share
        fx = {
            date(2025, 1, 1): Decimal("1.25"),
            date(2025, 9, 1): Decimal("1.45"),
            date(2026, 3, 15): Decimal("1.35"),
        }

        trade = _trade(symbol="X", quantity=Decimal("100"), cost_basis=Decimal("10000"),
                       realized_pnl=Decimal("500"), open_date=date(2025, 1, 1),
                       trade_date=date(2026, 3, 15))

        held = _lot(symbol="X", quantity=Decimal("100"), cost_basis=Decimal("10000"),
                    open_date=date(2025, 9, 1), market_price=Decimal("105"))

        p = _portfolio(lots=[held], realized_trades=[trade])
        result = compute_canadian_gains((trade,), fx, portfolio=p)

        # Purchases: C$12,500 + C$14,500 = C$27,000 for 200 shares → ACB = C$135/share
        # Sale: 100 shares at ($10500 * 1.35) = C$14,175
        # ACB cost: 100 * 135 = C$13,500
        # Gain: C$675
        assert result.trades[0].cad_gain == Decimal("675.0")

    def test_buys_before_sells_on_same_day(self):
        """When purchase and sale happen on the same day, purchase is processed first."""
        fx = {date(2026, 3, 15): Decimal("1.35")}

        # Buy and sell on same day — the buy should be in the ACB before the sell
        held = _lot(symbol="X", quantity=Decimal("50"), cost_basis=Decimal("5000"),
                    open_date=date(2026, 3, 15), market_price=Decimal("110"))
        trade = _trade(symbol="X", quantity=Decimal("50"), cost_basis=Decimal("5000"),
                       realized_pnl=Decimal("500"), open_date=date(2026, 3, 15),
                       trade_date=date(2026, 3, 15))

        p = _portfolio(lots=[held], realized_trades=[trade])
        result = compute_canadian_gains((trade,), fx, portfolio=p)

        # Two purchases of 50 shares each at $5000, same date/FX
        # ACB: C$13,500 for 100 shares → C$135/share
        # Sale: 50 shares, proceeds=$5500*1.35=C$7,425, cost=50*135=C$6,750
        # Gain: C$675
        assert result.trades[0].cad_gain == Decimal("675.0")

    def test_loss_carryforward_with_acb(self):
        """Loss carryforward applies to ACB-computed gains."""
        fx = FLAT_FX
        trade = _trade(symbol="X", quantity=Decimal("10"), cost_basis=Decimal("1000"),
                       realized_pnl=Decimal("500"), open_date=date(2025, 6, 1),
                       trade_date=date(2026, 3, 15))
        p = _portfolio(lots=[], realized_trades=[trade])

        result = compute_canadian_gains(
            (trade,), fx,
            net_capital_loss_cad=Decimal("500"),
            portfolio=p,
        )

        # CAD gain: $500 * 1.35 = C$675 gross -> C$337.50 taxable. The
        # 500 allowable balance covers all of it; only 337.50 is consumed.
        assert result.net_cad_gain == Decimal("675.0")
        assert result.loss_carryforward_applied == Decimal("337.500")
        assert result.taxable_gain == Decimal("0.000")
        assert result.net_after_carryforward == Decimal("0")


class TestBuildAcbPools:
    """Tests for build_acb_pools."""

    def test_single_held_lot(self):
        """One held lot creates a pool with correct ACB."""
        lot = _lot(symbol="AAPL", quantity=Decimal("100"), cost_basis=Decimal("10000"),
                   open_date=date(2025, 6, 1))
        p = _portfolio(lots=[lot])
        fx = {date(2025, 6, 1): Decimal("1.35")}

        pools = build_acb_pools(p, (), fx)

        assert "AAPL" in pools
        assert pools["AAPL"].total_shares == Decimal("100")
        # CAD cost = $10000 * 1.35 = C$13500
        assert pools["AAPL"].per_share == Decimal("135")

    def test_two_lots_same_symbol_averages(self):
        """Two lots of the same symbol produce an averaged ACB."""
        lot1 = _lot(symbol="X", quantity=Decimal("100"), cost_basis=Decimal("10000"),
                    open_date=date(2025, 1, 1))
        lot2 = _lot(symbol="X", quantity=Decimal("100"), cost_basis=Decimal("12000"),
                    open_date=date(2025, 9, 1))
        fx = {
            date(2025, 1, 1): Decimal("1.30"),
            date(2025, 9, 1): Decimal("1.40"),
        }
        p = _portfolio(lots=[lot1, lot2])

        pools = build_acb_pools(p, (), fx)

        assert pools["X"].total_shares == Decimal("200")
        # CAD costs: 10000*1.30 + 12000*1.40 = 13000 + 16800 = 29800
        # Per share: 29800 / 200 = 149
        assert pools["X"].per_share == Decimal("149")

    def test_realized_trades_reduce_pool(self):
        """Realized trades reduce the pool after replaying buys and sells."""
        # Bought 200 shares, sold 50
        held = _lot(symbol="X", quantity=Decimal("150"), cost_basis=Decimal("15000"),
                    open_date=date(2025, 6, 1))
        sold = _trade(symbol="X", quantity=Decimal("50"), cost_basis=Decimal("5000"),
                      realized_pnl=Decimal("500"), open_date=date(2025, 6, 1),
                      trade_date=date(2026, 3, 15))
        fx = {
            date(2025, 6, 1): Decimal("1.35"),
            date(2026, 3, 15): Decimal("1.35"),
        }
        p = _portfolio(lots=[held], realized_trades=[sold])

        pools = build_acb_pools(p, (sold,), fx)

        # Total purchased: 200 shares at $20000 * 1.35 = C$27000
        # Sold 50 shares at ACB = C$135/share → removed C$6750
        # Remaining: 150 shares, C$20250
        assert pools["X"].total_shares == Decimal("150")
        assert pools["X"].per_share == Decimal("135")

    def test_multiple_symbols(self):
        """Pools are built independently per symbol."""
        lot_a = _lot(symbol="A", quantity=Decimal("10"), cost_basis=Decimal("1000"),
                     open_date=date(2025, 6, 1))
        lot_b = _lot(symbol="B", quantity=Decimal("20"), cost_basis=Decimal("5000"),
                     open_date=date(2025, 6, 1))
        fx = {date(2025, 6, 1): Decimal("1.35")}
        p = _portfolio(lots=[lot_a, lot_b])

        pools = build_acb_pools(p, (), fx)

        assert pools["A"].total_shares == Decimal("10")
        assert pools["A"].per_share == Decimal("135")  # 1000*1.35/10
        assert pools["B"].total_shares == Decimal("20")
        assert pools["B"].per_share == Decimal("337.5")  # 5000*1.35/20


class TestProjectCanadianGains:
    """Tests for project_canadian_gains."""

    def test_project_gains_uses_acb(self):
        """Projected gain uses ACB per share, not lot-level cost."""
        # Build a pool: 200 shares, ACB = C$135/share
        pool = _AcbPool()
        pool.add_shares(Decimal("200"), Decimal("27000"))
        pools = {"X": pool}

        # Propose selling 100 shares at $110/share = $11000 total
        sells = [("X", Decimal("100"), Decimal("11000"))]
        fx = Decimal("1.35")

        details, total = project_canadian_gains(sells, pools, fx)

        assert len(details) == 1
        d = details[0]
        # CAD proceeds = 11000 * 1.35 = 14850
        assert d.cad_proceeds == Decimal("14850")
        # ACB cost = 100 * 135 = 13500
        assert d.cad_acb_cost == Decimal("13500")
        # Gain = 14850 - 13500 = 1350
        assert d.cad_gain == Decimal("1350")
        assert total == Decimal("1350")

    def test_project_gains_doesnt_mutate_pools(self):
        """Original pools are unchanged after projection."""
        pool = _AcbPool()
        pool.add_shares(Decimal("200"), Decimal("27000"))
        pools = {"X": pool}

        sells = [("X", Decimal("100"), Decimal("11000"))]
        project_canadian_gains(sells, pools, Decimal("1.35"))

        # Original pool should be untouched
        assert pools["X"].total_shares == Decimal("200")
        assert pools["X"].total_cad_cost == Decimal("27000")

    def test_project_gains_multiple_symbols(self):
        """Multiple symbols with different ACBs produce correct gains."""
        pool_a = _AcbPool()
        pool_a.add_shares(Decimal("100"), Decimal("13500"))  # ACB = C$135
        pool_b = _AcbPool()
        pool_b.add_shares(Decimal("50"), Decimal("10000"))   # ACB = C$200

        pools = {"A": pool_a, "B": pool_b}
        fx = Decimal("1.40")

        sells = [
            ("A", Decimal("50"), Decimal("6000")),   # sell 50 of A at $6000
            ("B", Decimal("25"), Decimal("4000")),   # sell 25 of B at $4000
        ]

        details, total = project_canadian_gains(sells, pools, fx)

        assert len(details) == 2

        # A: proceeds = 6000*1.40 = 8400, cost = 50*135 = 6750, gain = 1650
        assert details[0].cad_gain == Decimal("1650")

        # B: proceeds = 4000*1.40 = 5600, cost = 25*200 = 5000, gain = 600
        assert details[1].cad_gain == Decimal("600")

        assert total == Decimal("2250")

    def test_project_unknown_symbol(self):
        """Selling a symbol not in pools gives zero ACB cost (full gain)."""
        pools: dict = {}
        sells = [("NEW", Decimal("10"), Decimal("1000"))]
        details, total = project_canadian_gains(sells, pools, Decimal("1.35"))

        # No ACB → cost is 0, entire proceeds is gain
        assert details[0].cad_acb_cost == Decimal("0")
        assert details[0].cad_gain == Decimal("1350")
        assert total == Decimal("1350")

    def test_fractional_sales_use_the_shared_pool_in_sequence(self, monkeypatch):
        def unexpected_legacy_sale(*_):
            raise AssertionError("representable sale should use the shared pool")

        monkeypatch.setattr(_AcbPool, "remove_shares", unexpected_legacy_sale)
        pools = {"ABC": _AcbPool(Decimal("2.50"), Decimal("12.50"))}
        details, total = project_canadian_gains([
            ("ABC", Decimal("0.25"), Decimal("2.10")),
            ("ABC", Decimal("1.125"), Decimal("11.25")),
        ], pools, Decimal("1.4"))
        assert [d.cad_acb_cost for d in details] == [Decimal("1.25"), Decimal("5.625")]
        assert total == Decimal("11.815")
        assert pools["ABC"].total_cad_cost == Decimal("12.50")

    def test_projected_sales_still_cap_basis_at_shares_held(self, monkeypatch):
        def unexpected_legacy_sale(*_):
            raise AssertionError("excess sale quantities use the shared pool's covered basis")

        monkeypatch.setattr(_AcbPool, "remove_shares", unexpected_legacy_sale)
        details, total = project_canadian_gains(
            [("ABC", Decimal("3"), Decimal("60")), ("ABC", Decimal("1"), Decimal("10"))],
            {"ABC": _AcbPool(Decimal("2"), Decimal("30"))}, Decimal("1"),
        )
        assert [d.cad_acb_cost for d in details] == [Decimal("30"), Decimal(0)]
        assert total == Decimal("40")

    def test_repeating_native_unit_basis_stays_constant_after_each_sale(self, monkeypatch):
        def unexpected_legacy_sale(*_):
            raise AssertionError("a repeating unit basis still uses the shared pool")

        monkeypatch.setattr(_AcbPool, "remove_shares", unexpected_legacy_sale)
        details, _ = project_canadian_gains(
            [("ABC", Decimal("1"), Decimal("50"))] * 3,
            {"ABC": _AcbPool(Decimal("3"), Decimal("100"))}, Decimal("1"),
        )
        assert [d.cad_acb_cost for d in details] == [Decimal("33.333333333333333333333333333")] * 3
        assert [d.cad_gain for d in details] == [Decimal("16.666666666666666666666666667")] * 3


class TestApplyInclusionRate:
    """Tests for the capital gains inclusion rate.

    Current law is a FLAT 50%: Budget 2024's 66.67% tier above $250K was
    deferred and then cancelled (2025-03-21), never enacted. The tier
    machinery survives in constants.py, so one test drives it through a
    monkeypatched rate to keep that path covered.
    """

    def test_zero_gain(self):
        assert _apply_inclusion_rate(Decimal("0")) == Decimal("0")

    def test_negative_gain(self):
        assert _apply_inclusion_rate(Decimal("-5000")) == Decimal("0")

    def test_under_250k_uses_50_pct(self):
        # $100K at 50% = $50K
        assert _apply_inclusion_rate(Decimal("100000")) == Decimal("50000")

    def test_exactly_250k(self):
        # $250K at 50% = $125K
        assert _apply_inclusion_rate(Decimal("250000")) == Decimal("125000")

    def test_above_250k_stays_flat_50_pct(self):
        # $400K at a flat 50% = $200K — no tier applies under current law.
        assert _apply_inclusion_rate(Decimal("400000")) == Decimal("200000")

    def test_large_gain_stays_flat_50_pct(self):
        # $1M at a flat 50% = $500K.
        assert _apply_inclusion_rate(Decimal("1000000")) == Decimal("500000")

    def test_no_local_tier_override(self, monkeypatch):
        """Only Merrillfront can change statutory inclusion rules."""
        from src.planner import canadian_tax
        monkeypatch.setattr(canadian_tax, 'CAN_INCLUSION_TIER2_RATE', Decimal('.6667'), raising=False)
        assert _apply_inclusion_rate(Decimal('400000')) == Decimal('200000')
