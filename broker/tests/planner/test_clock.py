"""Tests for the clock abstraction — mockable today() / now()."""

from __future__ import annotations

from datetime import date, datetime

from src.planner import clock


def test_today_returns_real_date_by_default():
    today = clock.today()
    assert isinstance(today, date)
    # We can't pin to today's exact date deterministically, but we can
    # check that it's recent (within a day of "real" today)
    real_today = __import__("datetime").date.today()
    assert abs((today - real_today).days) <= 1


def test_now_returns_real_datetime_by_default():
    now = clock.now()
    assert isinstance(now, datetime)
    real_now = __import__("datetime").datetime.now()
    assert abs((now - real_now).total_seconds()) < 5


def test_freeze_pins_today_to_specific_date():
    pinned = date(2026, 9, 15)
    with clock.freeze(pinned):
        assert clock.today() == pinned
    # Frozen value cleared after the with-block
    assert clock.today() != pinned or clock.today() == date.today()


def test_freeze_with_datetime_pins_both():
    pinned = datetime(2026, 9, 15, 14, 30, 0)
    with clock.freeze(pinned):
        assert clock.now() == pinned
        assert clock.today() == pinned.date()


def test_freeze_with_date_pins_now_to_midnight():
    pinned = date(2026, 9, 15)
    with clock.freeze(pinned):
        n = clock.now()
        assert n.date() == pinned
        assert n.time().hour == 0
        assert n.time().minute == 0


def test_nested_freeze_restores_inner_then_outer():
    outer = date(2026, 1, 1)
    inner = date(2027, 6, 15)
    with clock.freeze(outer):
        assert clock.today() == outer
        with clock.freeze(inner):
            assert clock.today() == inner
        # After inner exits, outer should still be active
        assert clock.today() == outer


def test_freeze_unwinds_on_exception():
    pinned = date(2026, 9, 15)
    try:
        with clock.freeze(pinned):
            assert clock.today() == pinned
            raise RuntimeError("boom")
    except RuntimeError:
        pass
    # Frozen value cleared
    assert clock.today() != pinned or clock.today() == date.today()


def test_taxlot_uses_clock_when_as_of_omitted():
    """TaxLot.is_long_term should respect the frozen clock when as_of is None."""
    from decimal import Decimal

    from src.planner.types import TaxLot

    lot = TaxLot(
        symbol="VTI",
        quantity=Decimal("100"),
        cost_basis=Decimal("10000"),
        open_date=date(2024, 1, 15),
        market_price=Decimal("120"),
        holding_period_date=date(2024, 1, 15),
    )

    # Frozen at a date >365 days after acquisition → should be long-term
    with clock.freeze(date(2025, 6, 1)):
        assert lot.is_long_term() is True

    # Frozen at a date within 365 days → not long-term
    with clock.freeze(date(2024, 4, 1)):
        assert lot.is_long_term() is False
