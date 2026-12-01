"""Tests for drawdown-aware rebalancing logic.

Tests the pure compute_drawdown function with deterministic inputs.
No network calls — fetch_vt_drawdown (IO wrapper) is not tested here.
"""

import pytest

from src.planner.optimizer.market_state import MarketDrawdown, compute_drawdown


class TestComputeDrawdown:
    """Test the pure drawdown computation."""

    def test_no_drawdown_at_peak(self):
        """Price at 52-week high → 0% drawdown, no suppression."""
        result = compute_drawdown(current_price=120, peak_price=120)
        assert result.drawdown_pct == pytest.approx(0.0)
        assert result.suppress_rebal is False

    def test_above_peak(self):
        """Price above recorded peak (intraday vs close) → no suppression."""
        result = compute_drawdown(current_price=125, peak_price=120)
        assert result.drawdown_pct == pytest.approx(5 / 120)
        assert result.suppress_rebal is False

    def test_minor_drawdown_no_suppress(self):
        """10% drawdown — below threshold, no suppression."""
        result = compute_drawdown(current_price=108, peak_price=120)
        assert result.drawdown_pct == pytest.approx(-0.1, abs=0.01)
        assert result.suppress_rebal is False

    def test_at_threshold_no_suppress(self):
        """Exactly at -20% threshold — not exceeded, no suppression.

        The condition is strict less-than: drawdown must be WORSE than
        threshold to trigger. At exactly -20%, we don't suppress.
        """
        result = compute_drawdown(current_price=96, peak_price=120)
        assert result.drawdown_pct == pytest.approx(-0.20)
        assert result.suppress_rebal is False

    def test_just_past_threshold_suppresses(self):
        """21% drawdown — past threshold, rebalancing suppressed."""
        result = compute_drawdown(current_price=94.8, peak_price=120)
        assert result.drawdown_pct == pytest.approx(-0.21, abs=0.01)
        assert result.suppress_rebal is True

    def test_severe_crash_suppresses(self):
        """40% drawdown — deep crash, definitely suppressed."""
        result = compute_drawdown(current_price=72, peak_price=120)
        assert result.drawdown_pct == pytest.approx(-0.40)
        assert result.suppress_rebal is True

    def test_custom_threshold_tighter(self):
        """Custom -0.15 threshold triggers earlier."""
        # 16% drawdown: past -15% but not past default -20%
        result = compute_drawdown(current_price=100.8, peak_price=120, threshold=-0.15)
        assert result.suppress_rebal is True

    def test_custom_threshold_looser(self):
        """Custom -0.30 threshold triggers later."""
        # 25% drawdown: past default -20% but not past -30%
        result = compute_drawdown(current_price=90, peak_price=120, threshold=-0.30)
        assert result.suppress_rebal is False

    def test_zero_peak_price_safe(self):
        """Zero peak price (bad data) → no suppression, no crash."""
        result = compute_drawdown(current_price=100, peak_price=0)
        assert result.drawdown_pct == 0.0
        assert result.suppress_rebal is False

    def test_negative_peak_price_safe(self):
        """Negative peak price (bad data) → no suppression."""
        result = compute_drawdown(current_price=100, peak_price=-10)
        assert result.drawdown_pct == 0.0
        assert result.suppress_rebal is False

    def test_return_type(self):
        """Returns a frozen MarketDrawdown dataclass."""
        result = compute_drawdown(current_price=100, peak_price=120)
        assert isinstance(result, MarketDrawdown)
        with pytest.raises(AttributeError):
            result.suppress_rebal = True  # frozen

    def test_preserves_prices(self):
        """Input prices are preserved in the result for logging/display."""
        result = compute_drawdown(current_price=95.5, peak_price=118.3)
        assert result.current_price == 95.5
        assert result.peak_price == 118.3
