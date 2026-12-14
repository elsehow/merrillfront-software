"""Check development isolation and runtime-mode validation."""
import importlib.util
from pathlib import Path

import pytest

BROKER = Path(__file__).resolve().parents[1]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_the_gate_passes_no_household_path_or_credential_to_the_tests():
    gate = load('broker_development_gate', BROKER/'tools/development_gate.py')
    env = gate.environment(dict(PATH='/usr/bin', HOME='/home/invented', LANG='C.UTF-8',
                                MERRILLFRONT_PLAN='/private/plan.yaml', IBKR_FLEX_TOKEN='invented-token',
                                AWS_SECRET_ACCESS_KEY='invented-secret', PYTHONPATH='/private/modules'))
    assert {key for key in env if not key.endswith('_THREADS')} == {'PATH', 'HOME', 'LANG', 'PYTHONDONTWRITEBYTECODE'}


def test_the_gate_refuses_to_run_private_validation():
    gate = load('broker_development_gate', BROKER/'tools/development_gate.py')
    with pytest.raises(ValueError, match='private validation'):
        gate.environment(dict(PATH='/usr/bin', IBKR_PRIVATE_VALIDATION='1'))


@pytest.mark.parametrize('misspelled', ['Demo', 'demo ', '', 'production'])
def test_a_misspelled_mode_is_refused_by_the_one_reader(monkeypatch, misspelled):
    from src.planner import offline, runtime
    monkeypatch.setenv('MERRILLFRONT_MODE', misspelled)
    for guarded in (runtime.mode, runtime.stated_mode, offline.enabled):
        with pytest.raises(ValueError, match='must be private or demo'):
            guarded()


def test_an_undeclared_mode_is_private_but_network_refresh_needs_it_stated(monkeypatch):
    from src.planner import runtime
    from src.planner.rebalance import actions
    monkeypatch.delenv('MERRILLFRONT_MODE', raising=False)
    assert (runtime.mode(), runtime.stated_mode()) == ('private', None)

    class Context:
        composition_status = {}
    with pytest.raises(ValueError, match='requires the private runtime'):
        actions.compositions_refresh(Context(), True)
