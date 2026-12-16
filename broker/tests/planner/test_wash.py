"""Tests for wash sale detection utilities."""

from datetime import date, timedelta
from decimal import Decimal

import pytest

from src.planner.config import Equivalents
from src.planner.types import RealizedTrade
from src.planner.wash import build_recent_sells, is_wash_restricted, wash_clears_date


def test_replacement_screen_has_no_python_fallback(monkeypatch, tmp_path):
    from src.planner.merrillfront_tax import TaxEngineUnavailable
    monkeypatch.setenv("MERRILLFRONT_TAX_BIN", str(tmp_path / "missing"))
    with pytest.raises(TaxEngineUnavailable, match="Build Merrillfront"):
        is_wash_restricted("VTI", _empty_equivalents(), {}, as_of=date(2026, 3, 31))


def test_replacement_screen_rejects_invalid_native_policy():
    from src.planner.merrillfront_tax import TaxEngineUnavailable
    with pytest.raises(TaxEngineUnavailable):
        is_wash_restricted("VTI", _empty_equivalents(), {}, as_of=date(2026, 3, 31), wash_window=-1)


def test_replacement_screen_evaluates_one_batch_for_all_symbols(monkeypatch):
    from src.planner import merrillfront_tax as tax
    tax._evaluate_bridge.cache_clear()
    original = tax.subprocess.run
    calls = []
    def run(*args, **kwargs):
        calls.append(kwargs["input"])
        return original(*args, **kwargs)
    monkeypatch.setattr(tax.subprocess, "run", run)
    recent = {"VTI": [date(2026, 3, 1)], "BND": [date(2026, 1, 1)]}
    as_of = date(2026, 3, 31)
    assert is_wash_restricted("VTI", _empty_equivalents(), recent, as_of)
    assert not is_wash_restricted("BND", _empty_equivalents(), recent, as_of)
    assert wash_clears_date("VTI", _empty_equivalents(), recent, as_of) == date(2026, 4, 2)
    assert len(calls) == 1


# ── Fixtures ──────────────────────────────────────────────────────────────


def _equivalents() -> Equivalents:
    return Equivalents(_pairs={"VTI": "ITOT", "ITOT": "VTI", "BND": "AGG", "AGG": "BND"})


def _empty_equivalents() -> Equivalents:
    return Equivalents(_pairs={})


def _trade(symbol: str, trade_date: date) -> RealizedTrade:
    return RealizedTrade(
        symbol=symbol,
        trade_date=trade_date,
        quantity=Decimal("10"),
        realized_pnl=Decimal("-100"),
        cost_basis=Decimal("0"),
        open_date=date(2025, 1, 1),
    )


# ── build_recent_sells ────────────────────────────────────────────────────


class TestBuildRecentSells:

    def test_empty_trades(self):
        result = build_recent_sells(())
        assert result == {}

    def test_single_trade(self):
        trades = (_trade("VTI", date(2026, 3, 10)),)
        result = build_recent_sells(trades)
        assert result == {"VTI": [date(2026, 3, 10)]}

    def test_multiple_trades_same_symbol(self):
        trades = (
            _trade("VTI", date(2026, 3, 1)),
            _trade("VTI", date(2026, 3, 15)),
        )
        result = build_recent_sells(trades)
        assert result == {"VTI": [date(2026, 3, 1), date(2026, 3, 15)]}

    def test_multiple_symbols(self):
        trades = (
            _trade("VTI", date(2026, 3, 1)),
            _trade("BND", date(2026, 3, 5)),
            _trade("VTI", date(2026, 3, 10)),
        )
        result = build_recent_sells(trades)
        assert set(result.keys()) == {"VTI", "BND"}
        assert len(result["VTI"]) == 2
        assert len(result["BND"]) == 1


# ── is_wash_restricted ────────────────────────────────────────────────────


class TestIsWashRestricted:

    def test_not_restricted_no_sells(self):
        """No sells at all -> not restricted."""
        assert not is_wash_restricted(
            "VTI", _equivalents(), {}, as_of=date(2026, 3, 28)
        )

    def test_restricted_direct_sell_within_window(self):
        """Sold VTI 10 days ago -> VTI is restricted."""
        as_of = date(2026, 3, 28)
        recent = {"VTI": [date(2026, 3, 18)]}
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_restricted_equivalent_sell_within_window(self):
        """Sold VTI 10 days ago -> ITOT (equivalent) is also restricted."""
        as_of = date(2026, 3, 28)
        recent = {"VTI": [date(2026, 3, 18)]}
        assert is_wash_restricted("ITOT", _equivalents(), recent, as_of=as_of)

    def test_not_restricted_sell_outside_window(self):
        """Sold VTI 35 days ago -> outside 31-day window -> not restricted."""
        as_of = date(2026, 3, 28)
        recent = {"VTI": [date(2026, 2, 20)]}  # 36 days ago
        assert not is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_boundary_exactly_31_days(self):
        """Sold exactly 31 days ago -> still restricted (abs <= 31)."""
        as_of = date(2026, 3, 28)
        sell_date = as_of - timedelta(days=31)
        recent = {"VTI": [sell_date]}
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_boundary_32_days_clears(self):
        """Sold 32 days ago -> no longer restricted."""
        as_of = date(2026, 3, 28)
        sell_date = as_of - timedelta(days=32)
        recent = {"VTI": [sell_date]}
        assert not is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_unrelated_symbol_not_restricted(self):
        """Sold VTI -> BND should NOT be restricted (not equivalent)."""
        as_of = date(2026, 3, 28)
        recent = {"VTI": [date(2026, 3, 18)]}
        assert not is_wash_restricted("BND", _equivalents(), recent, as_of=as_of)

    def test_no_equivalents_only_direct(self):
        """With empty equivalents, only direct symbol match matters."""
        as_of = date(2026, 3, 28)
        recent = {"VTI": [date(2026, 3, 18)]}
        assert is_wash_restricted("VTI", _empty_equivalents(), recent, as_of=as_of)
        assert not is_wash_restricted("ITOT", _empty_equivalents(), recent, as_of=as_of)

    def test_custom_wash_window(self):
        """Custom window of 10 days -> sell 15 days ago is not restricted."""
        as_of = date(2026, 3, 28)
        recent = {"VTI": [date(2026, 3, 13)]}  # 15 days ago
        assert not is_wash_restricted(
            "VTI", _equivalents(), recent, as_of=as_of, wash_window=10
        )
        # But within 10 days -> restricted
        recent2 = {"VTI": [date(2026, 3, 20)]}  # 8 days ago
        assert is_wash_restricted(
            "VTI", _equivalents(), recent2, as_of=as_of, wash_window=10
        )

    def test_future_sell_within_window(self):
        """A sell date ahead of as_of within window counts (abs check)."""
        as_of = date(2026, 3, 15)
        recent = {"VTI": [date(2026, 3, 25)]}  # 10 days in the future
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    # ── Window directionality and IRS rule conformance ──────────────

    def test_backward_window_day_30(self):
        """Sold 30 days ago → restricted (IRS: 30 days after sale)."""
        as_of = date(2026, 3, 31)
        sell_date = as_of - timedelta(days=30)
        recent = {"VTI": [sell_date]}
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_backward_window_day_31(self):
        """Sold 31 days ago → still restricted (code uses <= 31, conservative)."""
        as_of = date(2026, 3, 31)
        sell_date = as_of - timedelta(days=31)
        recent = {"VTI": [sell_date]}
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_forward_window_day_30(self):
        """Sell scheduled 30 days from now → restricted (abs check catches it)."""
        as_of = date(2026, 3, 1)
        sell_date = as_of + timedelta(days=30)
        recent = {"VTI": [sell_date]}
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_forward_window_day_31(self):
        """Sell scheduled 31 days from now → still restricted (abs <= 31)."""
        as_of = date(2026, 3, 1)
        sell_date = as_of + timedelta(days=31)
        recent = {"VTI": [sell_date]}
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_forward_window_day_32_clears(self):
        """Sell scheduled 32 days from now → not restricted."""
        as_of = date(2026, 3, 1)
        sell_date = as_of + timedelta(days=32)
        recent = {"VTI": [sell_date]}
        assert not is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_same_day_sell_restricted(self):
        """Sell on the same day as purchase check → restricted."""
        as_of = date(2026, 3, 15)
        recent = {"VTI": [as_of]}
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

    def test_total_window_is_63_days(self):
        """With default wash_window=31, the total window spans 63 days.

        abs(days) <= 31 means: day -31 through day +31 inclusive = 63 days.
        IRS rule is 30 before + sale day + 30 after = 61 days.
        Code is 1 day wider on each side — conservative (safe).
        """
        as_of = date(2026, 3, 31)
        # Day -31: restricted
        assert is_wash_restricted(
            "VTI", _equivalents(),
            {"VTI": [as_of - timedelta(days=31)]}, as_of=as_of,
        )
        # Day +31: restricted
        assert is_wash_restricted(
            "VTI", _equivalents(),
            {"VTI": [as_of + timedelta(days=31)]}, as_of=as_of,
        )
        # Day -32: NOT restricted
        assert not is_wash_restricted(
            "VTI", _equivalents(),
            {"VTI": [as_of - timedelta(days=32)]}, as_of=as_of,
        )
        # Day +32: NOT restricted
        assert not is_wash_restricted(
            "VTI", _equivalents(),
            {"VTI": [as_of + timedelta(days=32)]}, as_of=as_of,
        )

    def test_irs_30_day_boundary_backward(self):
        """IRS specifies 30 days. With wash_window=30, day -30 is restricted,
        day -31 is not."""
        as_of = date(2026, 3, 31)
        assert is_wash_restricted(
            "VTI", _equivalents(),
            {"VTI": [as_of - timedelta(days=30)]}, as_of=as_of,
            wash_window=30,
        )
        assert not is_wash_restricted(
            "VTI", _equivalents(),
            {"VTI": [as_of - timedelta(days=31)]}, as_of=as_of,
            wash_window=30,
        )

    def test_irs_30_day_boundary_forward(self):
        """IRS specifies 30 days. With wash_window=30, day +30 is restricted,
        day +31 is not."""
        as_of = date(2026, 3, 1)
        assert is_wash_restricted(
            "VTI", _equivalents(),
            {"VTI": [as_of + timedelta(days=30)]}, as_of=as_of,
            wash_window=30,
        )
        assert not is_wash_restricted(
            "VTI", _equivalents(),
            {"VTI": [as_of + timedelta(days=31)]}, as_of=as_of,
            wash_window=30,
        )

    # ── Config integration ───────────────────────────────────────────

    def test_optimizer_uses_hardcoded_31_not_config(self):
        """optimizer.py calls is_wash_restricted without wash_window param,
        so it uses the default 31 regardless of config.wash_sale_window_days.

        This documents the current behavior — the config value is NOT
        passed through in the optimizer path.
        """
        # Sell exactly 31 days ago — should be restricted with default=31
        as_of = date(2026, 3, 31)
        sell_date = as_of - timedelta(days=31)
        recent = {"VTI": [sell_date]}

        # Default wash_window=31: restricted
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)

        # If config said wash_window=30, the optimizer would still use 31
        # (because it doesn't pass wash_window). So day-31 would still be
        # restricted even though the config says 30.
        assert not is_wash_restricted(
            "VTI", _equivalents(), recent, as_of=as_of, wash_window=30,
        )

    def test_multiple_sells_one_in_window(self):
        """If any sell is within window, symbol is restricted."""
        as_of = date(2026, 3, 28)
        recent = {
            "VTI": [
                date(2026, 1, 1),  # way out of window
                date(2026, 3, 20),  # within window
            ]
        }
        assert is_wash_restricted("VTI", _equivalents(), recent, as_of=as_of)


# ── wash_clears_date ──────────────────────────────────────────────────────


class TestWashClearsDate:

    def test_not_restricted_returns_none(self):
        """No restriction -> None."""
        result = wash_clears_date(
            "VTI", _equivalents(), {}, as_of=date(2026, 3, 28)
        )
        assert result is None

    def test_returns_latest_sell_plus_window_plus_one(self):
        """Clears date = latest qualifying sell + window + 1."""
        as_of = date(2026, 3, 28)
        sell_date = date(2026, 3, 18)
        recent = {"VTI": [sell_date]}
        result = wash_clears_date("VTI", _equivalents(), recent, as_of=as_of)
        # 2026-03-18 + 31 + 1 = 2026-04-19
        assert result == date(2026, 4, 19)

    def test_picks_latest_sell_among_multiple(self):
        """Multiple sells in window -> uses the latest one."""
        as_of = date(2026, 3, 28)
        recent = {
            "VTI": [date(2026, 3, 10), date(2026, 3, 20)],
        }
        result = wash_clears_date("VTI", _equivalents(), recent, as_of=as_of)
        # Latest sell in window is 3/20, clears 3/20 + 32 = 4/21
        assert result == date(2026, 4, 21)

    def test_equivalent_sell_considered(self):
        """Sell of equivalent (VTI) affects ITOT clears date."""
        as_of = date(2026, 3, 28)
        recent = {"VTI": [date(2026, 3, 15)]}
        result = wash_clears_date("ITOT", _equivalents(), recent, as_of=as_of)
        assert result == date(2026, 4, 16)

    def test_sell_outside_window_returns_none(self):
        """Sell outside window -> not restricted -> None."""
        as_of = date(2026, 3, 28)
        recent = {"VTI": [date(2026, 2, 1)]}  # 55 days ago
        result = wash_clears_date("VTI", _equivalents(), recent, as_of=as_of)
        assert result is None

    def test_custom_window(self):
        """Custom window of 10 days -> clears at sell + 11."""
        as_of = date(2026, 3, 28)
        sell_date = date(2026, 3, 22)
        recent = {"VTI": [sell_date]}
        result = wash_clears_date(
            "VTI", _equivalents(), recent, as_of=as_of, wash_window=10
        )
        assert result == date(2026, 4, 2)  # 3/22 + 11 = 4/2

    def test_picks_latest_across_equivalents(self):
        """Sell of VTI on 3/10 and ITOT on 3/20 -> ITOT clears from 3/20."""
        as_of = date(2026, 3, 28)
        recent = {
            "VTI": [date(2026, 3, 10)],
            "ITOT": [date(2026, 3, 20)],
        }
        result = wash_clears_date("VTI", _equivalents(), recent, as_of=as_of)
        # Both VTI and ITOT are checked. Latest in window is 3/20.
        assert result == date(2026, 4, 21)
