"""The two guards between development tooling and a private installation."""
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


@pytest.fixture
def worker(monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_MODE', 'private')
    return load('broker_wsgi', BROKER/'wsgi.py')


@pytest.mark.parametrize('url', ['http://127.0.0.1:8765', 'http://127.0.0.1:8765/', 'http://[::1]:8765'])
def test_the_live_worker_binds_an_explicit_numeric_loopback_endpoint(worker, monkeypatch, url):
    monkeypatch.setenv('MERRILLFRONT_BROKER_URL', url)
    host, port = worker.endpoint()
    assert host in ('127.0.0.1', '::1') and port == 8765


@pytest.mark.parametrize('url', [
    'http://0.0.0.0:8765', 'http://192.168.1.10:8765', 'http://localhost:8765', 'http://example.invalid:8765',
    'https://127.0.0.1:8765', 'http://127.0.0.1', 'http://user:secret@127.0.0.1:8765',
    'http://127.0.0.1:8765/admin', 'http://127.0.0.1:8765/?next=http://example.invalid',
    'http://127.0.0.1:8765/#fragment', 'http://127.0.0.1.example.invalid:8765', '',
])
def test_the_live_worker_refuses_any_other_endpoint(worker, monkeypatch, url):
    monkeypatch.setenv('MERRILLFRONT_BROKER_URL', url)
    with pytest.raises(ValueError):
        worker.endpoint()


def test_the_live_worker_is_unavailable_in_demo_mode(worker, monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_MODE', 'demo')
    monkeypatch.setenv('MERRILLFRONT_BROKER_URL', 'http://127.0.0.1:8765')
    with pytest.raises(ValueError, match='demo mode'):
        worker.endpoint()


@pytest.mark.parametrize('misspelled', ['Demo', 'demo ', '', 'production'])
def test_a_misspelled_mode_is_refused_by_the_one_reader(worker, monkeypatch, misspelled):
    from src.planner import offline, runtime
    monkeypatch.setenv('MERRILLFRONT_MODE', misspelled)
    monkeypatch.setenv('MERRILLFRONT_BROKER_URL', 'http://127.0.0.1:8765')
    for guarded in (runtime.mode, runtime.stated_mode, offline.enabled, worker.endpoint):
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
