"""Calibration comes from the selected engine, including installed releases."""
from decimal import Decimal
from types import SimpleNamespace

import pytest

from tools.facts import check


def test_calibration_uses_configured_binary_without_source_tree(tmp_path, monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_BIN_DIR', str(tmp_path/'installed binaries'))
    monkeypatch.setattr(check, 'ROOT', tmp_path/'no source')
    def run(command, **kwargs):
        assert command == [str(tmp_path/'installed binaries/finplan'), 'runtime-info']
        assert kwargs['check'] is True and kwargs['timeout'] == 30
        return SimpleNamespace(stdout='{"schema_version":1,"reference_cad_usd":"0.73"}')
    monkeypatch.setattr(check.subprocess, 'run', run)
    assert check.read_fx_pin() == Decimal('0.73')


@pytest.mark.parametrize('response', [
    '{}', '{"schema_version":2,"reference_cad_usd":"0.73"}',
    '{"schema_version":1,"reference_cad_usd":"NaN"}',
    '{"schema_version":1,"reference_cad_usd":"0"}',
    '{"schema_version":1,"reference_cad_usd":null}', 'not json',
])
def test_missing_or_invalid_runtime_calibration_fails_validation(tmp_path, monkeypatch, response):
    monkeypatch.setenv('MERRILLFRONT_BIN_DIR', str(tmp_path))
    monkeypatch.setattr(check.subprocess, 'run', lambda *a, **k: SimpleNamespace(stdout=response))
    failures = []
    monkeypatch.setattr(check, '_failures', failures)
    assert check.read_fx_pin() is None
    assert len(failures) == 1
