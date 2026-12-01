import json
import pytest
from . import artifacts, audit


def test_invalidated_audit_cannot_be_summarized(tmp_path):
    from .audit_report import summarize
    (tmp_path/'INVALIDATED.json').write_text('{}')
    with pytest.raises(ValueError, match='invalidated'):
        summarize(tmp_path)


def test_incomplete_study_is_not_reported_as_complete(tmp_path):
    from .audit_report import summarize
    (tmp_path/'receipt.json').write_text(json.dumps(dict(
        reference='hold', candidate='harvest', predeclared_paths=[64, 256],
        runs=[], executable_sha256='a'*64, interruption='resource limit')))
    report = summarize(tmp_path)
    assert not report['study']['complete']
    assert report['study']['completed_paths'] == []
    assert report['study']['interruption'] == 'resource limit'


def test_audit_rejects_changed_starting_facts_before_running_engine(monkeypatch, tmp_path):
    monkeypatch.setattr(artifacts, 'root', lambda: tmp_path/'private')
    source = tmp_path / 'source'
    source.mkdir()
    original = dict(cash_usd=100, candidates=[dict(id='reference')])
    (source / 'trades.json').write_text(json.dumps(original))
    revision = artifacts.retain_run(source)
    request = tmp_path / 'request.json'
    request.write_text(json.dumps({**original, 'cash_usd': 101}))
    with pytest.raises(ValueError, match='starting household'):
        audit.run(revision, request, 'hold', 'reference', [64], tmp_path / 'output')
    assert not (tmp_path / 'output').exists()


def test_audit_requires_distinct_comparison_and_predeclared_sizes(monkeypatch, tmp_path):
    monkeypatch.setattr(artifacts, 'root', lambda: tmp_path/'private')
    source = tmp_path / 'source'
    source.mkdir()
    request = source / 'trades.json'
    request.write_text(json.dumps(dict(cash_usd=100, candidates=[dict(id='reference')])))
    revision = artifacts.retain_run(source)
    with pytest.raises(ValueError, match='distinct candidates'):
        audit.run(revision, request, 'hold', 'hold', [64], tmp_path / 'output')
    with pytest.raises(ValueError, match='sample sizes'):
        audit.run(revision, request, 'hold', 'reference', [64,64], tmp_path / 'output')
