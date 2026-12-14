"""Offline production transport has no refresh or order authority."""
from datetime import date
import json
from pathlib import Path
import pytest
from tools.offline_broker import validate, deny_network
from src.planner import offline, clock
from src.planner.prices import _price_cache, fetch_prices


@pytest.fixture
def observations(tmp_path,monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_MODE','demo')
    monkeypatch.delenv('MERRILLFRONT_BROKER_URL',raising=False)
    monkeypatch.delenv('MERRILLFRONT_ENV_FILE',raising=False)
    path=tmp_path/'observations.json'
    value=dict(schema_version=1,invented=True,as_of='2040-05-05',
               caches={'.price_cache.json':{'VTI':['90','2040-05-05']}})
    path.write_text(json.dumps(value))
    monkeypatch.setenv('IBKR_DEMO_OBSERVATIONS',str(path))
    return path,value


def test_invented_quotes_are_date_bound_and_never_read_or_write_live_cache(observations,monkeypatch,tmp_path):
    path,_=observations
    original=path.read_bytes()
    monkeypatch.setattr(_price_cache,'_path',tmp_path/'missing-real-cache')
    with clock.freeze(date(2040,5,5)):
        assert fetch_prices(['VTI'])['VTI']==90
    with pytest.raises(ValueError,match='disabled'):
        fetch_prices(['MISSING'])
    with pytest.raises(ValueError,match='immutable'):
        _price_cache.save({})
    assert path.read_bytes()==original
    assert not (tmp_path/'missing-real-cache').exists()


def test_only_explicit_offline_proposal_operations_are_admitted(observations,monkeypatch):
    validate(dict(path='/api/optimizer/allocation-snapshot',command=None))
    validate(dict(path='/api/optimizer/household-recommendation',command=None,
                  query={'allocation_id':'invented-id','target':'{}'}))
    validate(dict(path='/api/plan/review',command=None,query={'plan_id':'invented-id'}))
    for path in ('/api/refresh','/api/basket/buys','/api/orders','http://127.0.0.1/api/optimizer/allocation-snapshot'):
        with pytest.raises(ValueError):validate(dict(path=path,command=None))
    with pytest.raises(ValueError):validate(dict(path='/api/optimizer/joint-proposals',command=None))
    with pytest.raises(ValueError):validate(dict(path='/api/plan/review',command=None,query={'url':'https://example.invalid'}))
    with pytest.raises(ValueError):validate(dict(path='/api/optimizer/joint-review',command={},query={'target':'{}'}))
    monkeypatch.setenv('MERRILLFRONT_BROKER_URL','http://127.0.0.1:5050')
    with pytest.raises(ValueError,match='live broker'):validate(dict(path='/api/optimizer/allocation-snapshot',command=None))


def test_invalid_observations_have_no_fallback(observations):
    path,value=observations
    value['invented']=False;path.write_text(json.dumps(value))
    with pytest.raises(ValueError,match='Unsupported'):offline.cache('.price_cache.json')
    value['invented']=True;value['caches']['.price_cache.json']['VTI'][0]='NaN'
    path.write_text(json.dumps(value))
    with pytest.raises(ValueError,match='Invalid'):offline.cache('.price_cache.json')
    with pytest.raises(PermissionError):deny_network('socket.connect',())


def test_offline_cli_snapshot_runs_with_flask_imports_forbidden(monkeypatch):
    """Use the gate's invented fixture through the real command entrypoint."""
    import subprocess
    import sys
    broker = Path(__file__).resolve().parents[2]
    monkeypatch.setenv('MERRILLFRONT_MODE', 'demo')
    code = """import importlib.abc, runpy, sys
class NoFlask(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path=None, target=None):
        if fullname == 'flask' or fullname.startswith('flask.'):
            raise AssertionError('Offline CLI attempted to import Flask')
sys.meta_path.insert(0, NoFlask())
sys.argv = ['tools/offline_broker.py', '--http-response']
runpy.run_path('tools/offline_broker.py', run_name='__main__')
"""
    completed = subprocess.run([sys.executable, '-c', code], cwd=broker,
        input=json.dumps(dict(path='/api/optimizer/allocation-snapshot', command=None)),
        text=True, capture_output=True, timeout=30)
    assert completed.returncode == 0, completed.stderr
    result = json.loads(completed.stdout)
    assert result['status'] == 200
    assert result['headers']['Content-Type'] == 'application/json'
    assert result['body']['book_sha256']
    assert result['body']['source_inputs_sha256']
