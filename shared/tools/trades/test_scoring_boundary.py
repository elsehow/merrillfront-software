import json
import subprocess
import pytest
from . import scoring, search


@pytest.mark.parametrize('strategy', ['tpawg-with-housing', 'conditional-plan'])
def test_old_production_transport_cannot_bypass_account_contracts(tmp_path, monkeypatch, strategy):
    config = tmp_path/'config'
    config.mkdir()
    (config/'household_trade_trial.json').write_text(json.dumps(dict(strategy=strategy)))
    monkeypatch.setattr(scoring, 'ROOT', tmp_path)
    def forbidden(*args, **kwargs):
        raise AssertionError('No engine, market calibration or MC should run')
    monkeypatch.setattr(subprocess, 'run', forbidden)
    for operation in [lambda: scoring.identity('plan'),
                      lambda: scoring.evaluate({}, 'plan'),
                      lambda: scoring.ensure_current({'receipt': {}}, 'plan'),
                      lambda: search.recommend({}, 'plan', {}, {}, refine=forbidden)]:
        with pytest.raises(ValueError, match='conditional|Conditional'):
            operation()
