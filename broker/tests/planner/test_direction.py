"""Tests for buy-direction resolution (Moehle Stage 1)."""

from decimal import Decimal

from src.planner.optimizer.direction import BuyDirection, compute_buy_directions
from src.planner.optimizer.types import OptLot


def _lot(
    symbol: str,
    pnl: Decimal,
    asset_class: str = "US Equity",
    swap_target: str | None = None,
    idx: int = 0,
) -> OptLot:
    """Build a minimal OptLot for direction tests."""
    return OptLot(
        idx=idx,
        symbol=symbol,
        quantity=Decimal("10"),
        market_value=Decimal("1000"),
        pnl=pnl,
        is_long_term=True,
        asset_class=asset_class,
        is_etf=True,
        swap_target=swap_target,
        wash_restricted=False,
    )


class TestBuyDirections:
    """Tests for compute_buy_directions."""

    def test_no_losses_all_funds_available(self):
        """No loss lots -> all eligible funds can_buy=True."""
        all_lots = [
            _lot("VTI", Decimal("100")),
            _lot("BND", Decimal("50"), asset_class="Bonds"),
        ]
        result = compute_buy_directions(
            etf_loss_lots=[],
            etf_all_lots=all_lots,
            eligible_funds=["VTI", "BND"],
        )
        assert result["VTI"] == BuyDirection(symbol="VTI", asset_class="US Equity", can_buy=True)
        assert result["BND"] == BuyDirection(symbol="BND", asset_class="Bonds", can_buy=True)

    def test_loss_lot_introduces_swap_target_without_blocking_fund(self):
        """BND has losses -> BSV (swap target) joins the buy universe, and
        BND itself stays buyable: whether BND may be bought is decided
        jointly with the harvest inside the solver (C15), not here."""
        bnd_loss = _lot("BND", Decimal("-200"), asset_class="Bonds", swap_target="BSV")
        all_lots = [
            _lot("VTI", Decimal("100")),
            _lot("BND", Decimal("-200"), asset_class="Bonds", swap_target="BSV"),
        ]
        result = compute_buy_directions(
            etf_loss_lots=[bnd_loss],
            etf_all_lots=all_lots,
            eligible_funds=["VTI", "BND"],
        )
        assert result["BND"].can_buy is True
        assert result["BSV"] == BuyDirection(symbol="BSV", asset_class="Bonds", can_buy=True)
        assert result["VTI"].can_buy is True

    def test_no_swap_target_introduces_nothing(self):
        """BND has losses, no swap target -> BND is the only Bonds fund."""
        bnd_loss = _lot("BND", Decimal("-200"), asset_class="Bonds", swap_target=None)
        all_lots = [
            _lot("BND", Decimal("-200"), asset_class="Bonds", swap_target=None),
        ]
        result = compute_buy_directions(
            etf_loss_lots=[bnd_loss],
            etf_all_lots=all_lots,
            eligible_funds=["BND"],
        )
        bonds = [d.symbol for d in result.values() if d.asset_class == "Bonds"]
        assert bonds == ["BND"]

    def test_recent_loss_sale_blocks_fund_and_swap_target(self):
        """A loss realized inside the wash window makes its symbol unbuyable
        this run (IRC 1091's after-side) — even as another fund's swap target."""
        bnd_loss = _lot("BND", Decimal("-200"), asset_class="Bonds", swap_target="BSV")
        all_lots = [
            _lot("VTI", Decimal("100")),
            _lot("BND", Decimal("-200"), asset_class="Bonds", swap_target="BSV"),
        ]
        result = compute_buy_directions(
            etf_loss_lots=[bnd_loss],
            etf_all_lots=all_lots,
            eligible_funds=["VTI", "BND"],
            blocked=frozenset({"VTI", "BSV"}),
        )
        assert result["VTI"].can_buy is False
        assert result["BSV"].can_buy is False
        assert result["BND"].can_buy is True

    def test_unrelated_classes_unaffected(self):
        """BND loss doesn't affect VTI availability."""
        bnd_loss = _lot("BND", Decimal("-200"), asset_class="Bonds", swap_target="BSV")
        all_lots = [
            _lot("VTI", Decimal("500")),
            _lot("BND", Decimal("-200"), asset_class="Bonds", swap_target="BSV"),
        ]
        result = compute_buy_directions(
            etf_loss_lots=[bnd_loss],
            etf_all_lots=all_lots,
            eligible_funds=["VTI", "BND"],
        )
        assert result["VTI"] == BuyDirection(symbol="VTI", asset_class="US Equity", can_buy=True)
