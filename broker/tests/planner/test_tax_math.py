"""Tests for IRS netting and marginal rate computation."""

from decimal import Decimal

import pytest

from src.planner.tax_math import (
    TaxPosition,
    compute_carryforward_rate,
    compute_irs_netting,
    compute_marginal_loss_rate,
)

D = Decimal


class TestIRSNetting:
    """Tests for compute_irs_netting — IRS Schedule D netting rules."""

    def test_both_gains(self):
        """Both ST and LT gains → tax at respective rates."""
        pos = compute_irs_netting(
            gains_st=D("10000"), losses_st=D("0"),
            gains_lt=D("20000"), losses_lt=D("0"),
            rate_st=D("0.32"), rate_lt=D("0.24"),
        )
        assert pos.net_st == D("10000")
        assert pos.net_lt == D("20000")
        assert pos.overall_net == D("30000")
        assert pos.tax_owed == D("10000") * D("0.32") + D("20000") * D("0.24")
        assert pos.ordinary_offset == D("0")
        assert pos.new_carryforward_st == D("0")
        assert pos.new_carryforward_lt == D("0")

    def test_both_losses_under_cap(self):
        """Both ST and LT losses, total under $3K → full ordinary offset."""
        pos = compute_irs_netting(
            gains_st=D("0"), losses_st=D("1000"),
            gains_lt=D("0"), losses_lt=D("1500"),
        )
        assert pos.overall_net == D("-2500")
        assert pos.ordinary_offset == D("2500")
        assert pos.tax_owed == D("-2500") * D("0.32")
        assert pos.new_carryforward_st == D("0")
        assert pos.new_carryforward_lt == D("0")

    def test_both_losses_over_cap(self):
        """Both losses > $3K → $3K offset, rest carries forward."""
        pos = compute_irs_netting(
            gains_st=D("0"), losses_st=D("5000"),
            gains_lt=D("0"), losses_lt=D("2000"),
        )
        assert pos.overall_net == D("-7000")
        assert pos.ordinary_offset == D("3000")
        assert pos.tax_owed == D("-3000") * D("0.32")  # -$960
        # ST loss used first for $3K deduction
        # ST: $5K loss, $3K used for deduction → $2K carryforward
        # LT: $2K loss, $0 used for deduction → $2K carryforward
        assert pos.new_carryforward_st == D("2000")
        assert pos.new_carryforward_lt == D("2000")

    def test_losses_st_smaller_than_cap(self):
        """ST loss < $3K, LT makes up the rest of the deduction."""
        pos = compute_irs_netting(
            gains_st=D("0"), losses_st=D("2000"),
            gains_lt=D("0"), losses_lt=D("5000"),
        )
        assert pos.overall_net == D("-7000")
        assert pos.ordinary_offset == D("3000")
        # ST: $2K loss, all used for deduction → $0 CF
        # LT: $5K loss, $1K used for deduction → $4K CF
        assert pos.new_carryforward_st == D("0")
        assert pos.new_carryforward_lt == D("4000")

    def test_st_gain_lt_loss_overall_positive(self):
        """ST gain, LT loss, overall positive → taxed at ST rate."""
        pos = compute_irs_netting(
            gains_st=D("20000"), losses_st=D("0"),
            gains_lt=D("0"), losses_lt=D("8000"),
        )
        assert pos.overall_net == D("12000")
        assert pos.tax_owed == D("12000") * D("0.32")

    def test_lt_gain_st_loss_overall_positive(self):
        """LT gain, ST loss, overall positive → taxed at LT rate."""
        pos = compute_irs_netting(
            gains_st=D("0"), losses_st=D("5000"),
            gains_lt=D("20000"), losses_lt=D("0"),
        )
        assert pos.overall_net == D("15000")
        assert pos.tax_owed == D("15000") * D("0.24")

    def test_st_gain_lt_loss_overall_negative(self):
        """ST gain, LT loss, overall negative → loss year, LT character."""
        pos = compute_irs_netting(
            gains_st=D("5000"), losses_st=D("0"),
            gains_lt=D("0"), losses_lt=D("15000"),
        )
        assert pos.overall_net == D("-10000")
        assert pos.ordinary_offset == D("3000")
        # After cross-netting: only LT loss remains
        assert pos.new_carryforward_st == D("0")
        assert pos.new_carryforward_lt == D("7000")

    def test_lt_gain_st_loss_overall_negative(self):
        """LT gain, ST loss, overall negative → loss year, ST character."""
        pos = compute_irs_netting(
            gains_st=D("0"), losses_st=D("15000"),
            gains_lt=D("5000"), losses_lt=D("0"),
        )
        assert pos.overall_net == D("-10000")
        assert pos.ordinary_offset == D("3000")
        # After cross-netting: only ST loss remains
        assert pos.new_carryforward_st == D("7000")
        assert pos.new_carryforward_lt == D("0")

    def test_carryforward_applied(self):
        """Prior carryforward offsets current gains."""
        pos = compute_irs_netting(
            gains_st=D("10000"), losses_st=D("0"),
            gains_lt=D("0"), losses_lt=D("0"),
            carryforward_st=D("8000"),
        )
        assert pos.net_st == D("2000")  # 10K - 8K CF
        assert pos.overall_net == D("2000")
        assert pos.tax_owed == D("2000") * D("0.32")

    def test_carryforward_exceeds_gains(self):
        """Carryforward larger than gains → loss year."""
        pos = compute_irs_netting(
            gains_st=D("5000"), losses_st=D("0"),
            gains_lt=D("0"), losses_lt=D("0"),
            carryforward_st=D("20000"),
        )
        assert pos.net_st == D("-15000")
        assert pos.overall_net == D("-15000")
        assert pos.ordinary_offset == D("3000")
        assert pos.new_carryforward_st == D("12000")

    def test_zero_everything(self):
        """All zeros → no tax, no carryforward."""
        pos = compute_irs_netting(
            gains_st=D("0"), losses_st=D("0"),
            gains_lt=D("0"), losses_lt=D("0"),
        )
        assert pos.overall_net == D("0")
        assert pos.tax_owed == D("0")
        assert pos.new_carryforward_st == D("0")
        assert pos.new_carryforward_lt == D("0")

    def test_exact_cap(self):
        """Total loss exactly $3K → all used for ordinary offset."""
        pos = compute_irs_netting(
            gains_st=D("0"), losses_st=D("3000"),
            gains_lt=D("0"), losses_lt=D("0"),
        )
        assert pos.ordinary_offset == D("3000")
        assert pos.new_carryforward_st == D("0")

    def test_both_loss_categories_carry_forward(self):
        """Invented losses use the ST category first for the ordinary offset."""
        pos = compute_irs_netting(
            gains_st=D("2000"), losses_st=D("7000"),
            gains_lt=D("300"), losses_lt=D("1000"),
            rate_st=D("0.32"), rate_lt=D("0.24"),
        )
        assert pos.net_st == D("-5000")
        assert pos.net_lt == D("-700")
        assert pos.overall_net == D("-5700")
        assert pos.ordinary_offset == D("3000")
        # ST loss used first: min(5000, 3000) = 3000
        assert pos.new_carryforward_st == D("2000")
        assert pos.new_carryforward_lt == D("700")


class TestMarginalLossRate:
    """Tests for compute_marginal_loss_rate."""

    def test_in_gain_territory(self):
        """Currently in gains → loss directly offsets at ST rate."""
        rate = compute_marginal_loss_rate(
            current_overall=D("10000"),
            expected_future_gains=D("0"),
            rate_st=D("0.32"),
        )
        assert rate == D("0.32")

    def test_in_ordinary_offset_range(self):
        """Overall between -$3K and 0 → ordinary offset at ST rate."""
        rate = compute_marginal_loss_rate(
            current_overall=D("-1000"),
            expected_future_gains=D("0"),
            rate_st=D("0.32"),
        )
        assert rate == D("0.32")

    def test_carryforward_with_future_gains(self):
        """Deep loss with expected future gains → discounted LT rate."""
        rate = compute_marginal_loss_rate(
            current_overall=D("-25000"),
            expected_future_gains=D("80000"),
            rate_st=D("0.32"),
            rate_lt=D("0.24"),
            discount_rate=D("0.05"),
        )
        # carryforward = 25000 - 3000 = 22000 < 80000 → rate_lt × δ
        d = D("1") / D("1.05")
        assert rate == D("0.24") * d

    def test_carryforward_beyond_future_gains(self):
        """Carryforward exceeds expected gains → low drip rate."""
        rate = compute_marginal_loss_rate(
            current_overall=D("-200000"),
            expected_future_gains=D("80000"),
            rate_st=D("0.32"),
            rate_lt=D("0.24"),
            discount_rate=D("0.05"),
        )
        # carryforward = 200000 - 3000 = 197000 > 80000
        # excess = 117000, years = 117000/3000 + 2 = 41
        # rate = 0.32 × δ^41 → very small
        assert rate < D("0.05")

    def test_at_boundary(self):
        """Exactly at -$3000 boundary."""
        rate = compute_marginal_loss_rate(
            current_overall=D("-3000"),
            expected_future_gains=D("0"),
            rate_st=D("0.32"),
        )
        assert rate == D("0.32")


class TestCarryforwardRate:
    """Tests for compute_carryforward_rate."""

    def test_not_in_carryforward(self):
        """When not deep in losses, returns ST rate."""
        rate = compute_carryforward_rate(
            starting_overall=D("-1000"),
            expected_future_gains=D("0"),
            rate_st=D("0.32"),
        )
        assert rate == D("0.32")

    def test_in_carryforward_with_gains(self):
        """Deep loss with future gains → discounted LT rate."""
        rate = compute_carryforward_rate(
            starting_overall=D("-25000"),
            expected_future_gains=D("80000"),
            rate_st=D("0.32"),
            rate_lt=D("0.24"),
            discount_rate=D("0.05"),
        )
        d = D("1") / D("1.05")
        assert rate == D("0.24") * d

    def test_users_position(self):
        """The user's current state: -$25K overall, $80K expected gains."""
        rate = compute_carryforward_rate(
            starting_overall=D("-25409"),
            expected_future_gains=D("80000"),
            rate_st=D("0.32"),
            rate_lt=D("0.24"),
            discount_rate=D("0.05"),
        )
        # carryforward = 25409 - 3000 = 22409 < 80000
        d = D("1") / D("1.05")
        assert rate == D("0.24") * d
