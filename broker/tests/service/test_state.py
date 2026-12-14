"""Planning state invalidation drops every derived cache."""
from __future__ import annotations

from src.planner.service import state
import pytest


@pytest.fixture(autouse=True)
def isolated_disk_caches(monkeypatch, tmp_path):
    # Invalidation tests must never delete the user's live quote/history caches.
    for name in ('_price_cache', '_hist_cache'):
        cache = getattr(state, name)
        monkeypatch.setattr(cache, '_path', tmp_path / (name + '.json'))



def test_invalidate_clears_plan_cache():
    sentinel = object()
    state._plan_cache[("mtimes", "target", 25.0)] = sentinel  # type: ignore[assignment]
    try:
        state._invalidate()
        assert state._plan_cache == {}, (
            "_invalidate() left the plan cache populated — planning "
            "will serve a stale plan after observations change"
        )
    finally:
        state._plan_cache.clear()
        state._state = None


def test_invalidate_drops_portfolio_snapshot():
    state._invalidate()
    assert state._state is None


def test_retired_bonus_rejected_before_state_or_engine_access():
    with pytest.raises(ValueError, match='bonuses are retired'):
        state._compute_opt(None, 'test', {}, 150)
