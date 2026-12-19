"""Verify that the broker runtime validates the mode before enabling network work."""

import pytest


@pytest.mark.parametrize('misspelled', ['Demo', 'demo ', '', 'production'])
def test_a_misspelled_mode_is_refused_by_the_one_reader(monkeypatch, misspelled):
    from src.planner import runtime
    monkeypatch.setenv('MERRILLFRONT_MODE', misspelled)
    with pytest.raises(ValueError, match='must be private or demo'):
        runtime.stated_mode()


def test_an_undeclared_mode_is_not_private_and_network_refresh_needs_it_stated(monkeypatch):
    from src.planner import runtime
    from src.planner.rebalance import actions
    monkeypatch.delenv('MERRILLFRONT_MODE', raising=False)
    assert runtime.stated_mode() is None

    class Context:
        composition_status = {}
    with pytest.raises(ValueError, match='requires the private runtime'):
        actions.compositions_refresh(Context(), True)
