"""Native pretrade transport preserves instructions, refusals and limited scope."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

import pytest
from src.planner import pretrade


@pytest.fixture
def case(tmp_path, monkeypatch):
    monkeypatch.setenv('MERRILLFRONT_MODE', 'demo')
    monkeypatch.setenv('MERRILLFRONT_BIN_DIR', str(tmp_path))
    binary = tmp_path / 'finplan'
    binary.write_text('invented executable revision')
    plan, accounting = tmp_path / 'plan.yaml', tmp_path / 'accounting.json'
    plan.write_text('invented plan transport')
    accounting.write_text('{"invented":true}')
    request = dict(schema_version=2, account='invented', candidates=[
        dict(id='basket', sales=[dict(lot=0, fraction=.5)], buys=[], fees_usd=1)])
    def run(arguments, **kwargs):
        assert arguments[:2] == [str(binary), 'pretrade']
        assert '--opening-accounting' in arguments and '--opening-trades' in arguments
        trades = Path(arguments[arguments.index('--opening-trades') + 1])
        assert json.loads(trades.read_bytes()) == request
        assert Path(kwargs['cwd']) == trades.parent
        result = dict(schema_version=1, kind='offline_pretrade', scope='opening_execution_only',
            execution_authority=False, recommendation_eligible=False, worlds_generated=0,
            tax_coverage_status='not_certified',
            binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
            request_sha256=hashlib.sha256(trades.read_bytes()).hexdigest(),
            opening_accounting_sha256=hashlib.sha256(accounting.read_bytes()).hexdigest(),
            all_execution_feasible=True, candidates=[dict(id='hold', status='accepted'),
                dict(id='basket', status='accepted', candidate={'cash_topup_usd':0, **request['candidates'][0]})])
        for row in result['candidates']:
            row['audit'] = dict(opening={}, proved_books={}, positions_after_replacement_matching=[],
                replacement_review=dict(tax_coverage_status='not_certified', final_deductibility_certified=False))
        return SimpleNamespace(returncode=0, stdout=json.dumps(result), stderr='')
    monkeypatch.setattr(pretrade.subprocess, 'run', run)
    return request, plan, accounting, run


def test_exact_request_and_source_evidence_are_transported_without_writes(case):
    request, plan, accounting, _ = case
    original = deepcopy(request)
    result = pretrade.assess(request, plan, accounting)
    assert result['all_execution_feasible'] is True
    assert result['tax_coverage_status'] == 'not_certified'
    assert result['execution_authority'] is False
    assert result['worlds_generated'] == 0
    assert request == original
    assert accounting.read_text() == '{"invented":true}'
    assert plan.read_text() == 'invented plan transport'


def test_native_execution_refusal_remains_a_refusal_with_its_receipt(case, monkeypatch):
    request, plan, accounting, run = case
    def refused(*args, **kwargs):
        value = run(*args, **kwargs)
        result = json.loads(value.stdout)
        result['all_execution_feasible'] = False
        result['candidates'][1].update(status='refused', error='opening trades overspend cash')
        return SimpleNamespace(returncode=1, stdout=json.dumps(result), stderr='refused')
    monkeypatch.setattr(pretrade.subprocess, 'run', refused)
    result = pretrade.assess(request, plan, accounting)
    assert result['all_execution_feasible'] is False
    assert result['candidates'][1]['error'] == 'opening trades overspend cash'


@pytest.mark.parametrize('change', [
    lambda r: r.update(request_sha256='0'*64),
    lambda r: r.update(execution_authority=True),
    lambda r: r.update(tax_coverage_status='certified'),
    lambda r: r.update(worlds_generated=1),
    lambda r: r['candidates'][1]['candidate'].update(fees_usd=0),
    lambda r: r['candidates'][1].pop('audit'),
])
def test_changed_instructions_or_scope_are_refused(case, monkeypatch, change):
    request, plan, accounting, run = case
    def changed(*args, **kwargs):
        result = json.loads(run(*args, **kwargs).stdout)
        change(result)
        return SimpleNamespace(returncode=0, stdout=json.dumps(result), stderr='')
    monkeypatch.setattr(pretrade.subprocess, 'run', changed)
    with pytest.raises(ValueError, match='Native pretrade'):
        pretrade.assess(request, plan, accounting)


def test_offline_adapter_never_defaults_to_private_mode(case, monkeypatch):
    request, plan, accounting, _ = case
    monkeypatch.setenv('MERRILLFRONT_MODE', 'private')
    monkeypatch.setattr(pretrade.subprocess, 'run', lambda *a, **k: pytest.fail('A private pretrade ran'))
    with pytest.raises(ValueError, match='explicit demo'):
        pretrade.assess(request, plan, accounting)


def test_source_admission_error_is_preserved_without_a_fallback(case, monkeypatch):
    request, plan, accounting, _ = case
    monkeypatch.setattr(pretrade.subprocess, 'run', lambda *args, **kwargs:
        SimpleNamespace(returncode=1, stdout='', stderr='missing supplied Canadian cost evidence'))
    with pytest.raises(ValueError, match='missing supplied Canadian cost evidence'):
        pretrade.assess(request, plan, accounting)


def test_offline_joint_review_uses_only_the_retained_reviewed_candidate(case, monkeypatch):
    import src.planner.service as service
    from src.planner import joint_store
    from tools.offline_broker import pretrade_review
    request, plan, accounting, _ = case
    candidate = request['candidates'][0]
    envelope = dict(context_id='invented-context', selection_id='invented-selection',
                    opening_request={**request, 'candidates':[candidate, {**candidate, 'id':'other'}]})
    current = SimpleNamespace(csv_mtimes=('invented-revision',))
    state = SimpleNamespace(CONFIG=SimpleNamespace(facts=SimpleNamespace(plan_path=plan)),
        _get_state=lambda:current, _csv_mtimes=lambda:current.csv_mtimes)
    monkeypatch.setattr(service, 'state', state, raising=False)
    monkeypatch.setattr(joint_store, 'load', lambda *args:({'envelope':envelope}, {}, {}, 'invented-artifact'))
    called = []
    monkeypatch.setattr(pretrade, 'assess', lambda request, plan, accounting:
        called.append((deepcopy(request),plan,accounting)) or {'invented':'native receipt'})
    command = dict(path='/api/optimizer/joint-review', command=dict(proposal_id='invented-proposal'))
    review = dict(artifact='invented-artifact', context_id='invented-context',
                  selection_id='invented-selection', candidate=candidate)
    assert pretrade_review(command, review, accounting) == {'invented':'native receipt'}
    assert called == [(request, plan, accounting)]
    with pytest.raises(ValueError, match='differs from the retained'):
        pretrade_review(command, {**review, 'artifact':'changed'}, accounting)
    assert len(called) == 1
