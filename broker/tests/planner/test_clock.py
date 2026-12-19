"""Tests for the clock abstraction — mockable today()."""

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


def test_freeze_pins_today_to_specific_date():
    pinned = date(2026, 9, 15)
    with clock.freeze(pinned):
        assert clock.today() == pinned
    # Frozen value cleared after the with-block
    assert clock.today() != pinned or clock.today() == date.today()


def test_freeze_with_datetime_pins_its_date():
    with clock.freeze(datetime(2026, 9, 15, 14, 30, 0)):
        assert clock.today() == date(2026, 9, 15)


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
