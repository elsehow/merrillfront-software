"""Single source of truth for "now" — mockable wall-clock access.

Replaces scattered `date.today()` and `datetime.now()` calls in non-test code.
Tests use `freeze()` as a context manager to pin the clock to a specific
date/datetime without monkeypatching individual modules.

Usage:
    from src.planner import clock

    today = clock.today()        # date.today() but injectable
    now = clock.now()            # datetime.now() but injectable

    # In tests:
    with clock.freeze(date(2026, 1, 1)):
        assert clock.today() == date(2026, 1, 1)
"""

from __future__ import annotations

from contextlib import contextmanager
from contextvars import ContextVar
from datetime import date, datetime
from typing import Iterator

_frozen_date: ContextVar[date | None] = ContextVar('planning_date', default=None)
_frozen_datetime: ContextVar[datetime | None] = ContextVar('planning_datetime', default=None)


def today() -> date:
    return _frozen_date.get() or date.today()


def now() -> datetime:
    return _frozen_datetime.get() or datetime.now()


@contextmanager
def freeze(when: date | datetime) -> Iterator[None]:
    """Pin the clock to a specific date or datetime for the duration of the block.

    A `date` freezes only `today()`; `now()` returns midnight of that day.
    A `datetime` freezes both `today()` (its date component) and `now()`.

    Nested freezes are supported (LIFO).
    """
    instant = when if isinstance(when, datetime) else datetime.combine(when, datetime.min.time())
    date_token = _frozen_date.set(instant.date())
    time_token = _frozen_datetime.set(instant)
    try:
        yield
    finally:
        _frozen_date.reset(date_token)
        _frozen_datetime.reset(time_token)
