"""Single source of truth for "today" — mockable wall-clock access.

Replaces scattered `date.today()` calls in non-test code.
Tests use `freeze()` as a context manager to pin the clock to a specific
date without monkeypatching individual modules.

Usage:
    from src.planner import clock

    today = clock.today()        # date.today() but injectable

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


def today() -> date:
    return _frozen_date.get() or date.today()


@contextmanager
def freeze(when: date | datetime) -> Iterator[None]:
    """Pin the clock to a specific date (or a datetime's date) for the duration of the block.

    Nested freezes are supported (LIFO).
    """
    day = when.date() if isinstance(when, datetime) else when
    token = _frozen_date.set(day)
    try:
        yield
    finally:
        _frozen_date.reset(token)
