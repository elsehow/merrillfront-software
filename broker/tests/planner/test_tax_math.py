"""Tests for marginal loss-rate computation."""

from decimal import Decimal

import pytest

from src.planner.tax_math import (
    compute_carryforward_rate,
    compute_marginal_loss_rate,
)

D = Decimal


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
