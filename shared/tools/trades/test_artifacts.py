"""Retained native evidence survives restarts and detects changed private facts."""
import json
import pytest
from . import artifacts


def test_snapshot_is_independent_and_content_checked(monkeypatch, tmp_path):
    monkeypatch.setattr(artifacts, 'root', lambda: tmp_path/'private')
    source=tmp_path/'source'; source.mkdir()
    (source/'lots.csv').write_text('synthetic lots')
    revision=artifacts.retain_run(source)
    (source/'lots.csv').write_text('changed broker export')
    retained=artifacts.verify_run(revision)
    assert (retained/'lots.csv').read_text()=='synthetic lots'
    (retained/'lots.csv').write_text('changed retained record')
    with pytest.raises(ValueError,match='changed'):
        artifacts.verify_run(revision)


def test_json_receipt_is_immutable_and_order_independent(monkeypatch, tmp_path):
    monkeypatch.setattr(artifacts, 'root', lambda: tmp_path)
    first=artifacts.retain_json('evidence', {'b':2, 'a':1})
    assert artifacts.retain_json('evidence', {'a':1,'b':2})==first
    (tmp_path/'evidence'/f'{first}.json').write_text(json.dumps({'a':3}))
    with pytest.raises(ValueError,match='content identity'):
        artifacts.retain_json('evidence', {'b':2, 'a':1})
