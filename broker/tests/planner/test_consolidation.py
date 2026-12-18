"""Tests for the YTD tax position."""

from decimal import Decimal

from src.planner.consolidation import YtdTaxPosition


class TestYtdTaxPosition:
    def test_empty_position_is_zero(self):
        zero = Decimal(0)
        pos = YtdTaxPosition(zero, zero, zero, zero)
        assert pos.net_st == pos.net_lt == pos.net_total == zero

    def test_nets_each_character_and_the_total(self):
        pos = YtdTaxPosition(
            st_gains=Decimal("200"), st_losses=Decimal("-150"),
            lt_gains=Decimal("300"), lt_losses=Decimal("-100"),
        )
        assert pos.net_st == Decimal("50")
        assert pos.net_lt == Decimal("200")
        assert pos.net_total == Decimal("250")
