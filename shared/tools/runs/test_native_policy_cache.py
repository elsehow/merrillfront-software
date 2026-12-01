"""Cache orchestration only; native accounting is tested by the CLI fixture."""
from copy import deepcopy

import pytest

from tools.comparison.contract import seal
from tools.runs import native_policy_cache as cache
from tools.trades import native_jobs
from tools.trades.test_native_jobs import policy_export


def test_current_holdings_require_sources_and_cannot_reuse_a_published_noop(tmp_path, monkeypatch):
    from tools.trades.test_native_jobs import holdings_snapshot
    from tools.comparison.native_audit import sha
    _, executed = setup(monkeypatch)
    opening = native_jobs.current_holdings(holdings_snapshot())
    def evaluate(accounting=None, supplied=opening, **kwargs):
        return cache.evaluate(policy_export(), 'unused', {}, [991,992], tmp_path/'cache',
            phase='synthetic', excluded_worlds=[], opening=supplied, opening_accounting=accounting, **kwargs)
    with pytest.raises(ValueError, match='explicit native accounting'):
        evaluate(allow_compute=True)
    assert not executed and not (tmp_path/'cache').exists()
    path = tmp_path/'accounting.json'; path.write_text('synthetic native source')
    accounting = {'a':dict(path=str(path.resolve()),sha256=sha(path))}
    first = evaluate(accounting, allow_compute=True)
    assert first['opening'] == opening and len(executed) == 1
    assert evaluate(accounting)['cache_hit']
    request = holdings_snapshot()
    request['candidates'] = [dict(id='noop',sales=[],buys=[],fees_usd=0)]
    published = dict(recommendation_id='a'*64,candidate_id='noop',request=request)
    with pytest.raises(cache.CalculationRequired): evaluate(accounting,published)
    changed = holdings_snapshot(); changed['cash_usd'] = 2001.
    with pytest.raises(cache.CalculationRequired): evaluate(accounting,native_jobs.current_holdings(changed))


def setup(monkeypatch):
    admitted, executed = [], []
    def preflight(inputs, binary, settings, worlds, destination, **kwargs):
        destination.mkdir(parents=True)
        binding = seal(dict(inputs=inputs, settings=settings, worlds=worlds))
        (destination/'bound.json').write_text(native_jobs.canonical(binding))
        admitted.extend(inputs['selected'])
        return binding
    def completed(directory):
        import json
        binding = json.loads((directory/'bound.json').read_text())
        if not (directory/'outcomes.json').exists():
            raise ValueError('incomplete')
        return directory,binding,binding['inputs'],seal(dict(complete=True))
    def run(directory):
        if (directory/'started.json').exists():
            raise FileExistsError('Started evaluation is immutable')
        (directory/'started.json').touch()
        (directory/'outcomes.json').touch()
        executed.append(directory)
    monkeypatch.setattr(native_jobs, 'preflight', preflight)
    monkeypatch.setattr(native_jobs, 'completed_policy', completed)
    monkeypatch.setattr(native_jobs, 'run', run)
    return admitted,executed


def test_cache_uses_native_identity_and_reuses_selected_lives(tmp_path, monkeypatch):
    admitted, executed = setup(monkeypatch)
    exported = policy_export()
    second = deepcopy(exported['policies'][0]); second['life'] = 'b'
    exported['policies'].append(second)
    def evaluate(value=exported, **kwargs):
        return cache.evaluate(value, 'unused', {}, [991,992], tmp_path,
                              phase='synthetic', excluded_worlds=[], **kwargs)
    with pytest.raises(cache.CalculationRequired): evaluate()
    assert admitted == ['a','b'] and not executed
    first = evaluate(allow_compute=True)
    assert first['computed_lives'] == ['a','b'] and len(executed) == 2
    again = evaluate()
    assert again['cache_hit'] and again['lives'] == first['lives'] and len(executed) == 2
    selected = dict(exported, policies=[second])
    subset = evaluate(selected)
    assert subset['cache_hit'] and subset['lives'] == first['lives'][1:] and len(executed) == 2
    changed = deepcopy(selected); changed['policies'][0]['params']['spending'] = 'planned_spending'
    with pytest.raises(cache.CalculationRequired): evaluate(changed)
    assert len(executed) == 2


def test_failed_calculation_is_not_retried(tmp_path, monkeypatch):
    setup(monkeypatch)
    def fail(root):
        if (root/'started.json').exists():
            raise FileExistsError('preserve failed attempt')
        (root/'started.json').touch()
        raise ValueError('native failure')
    monkeypatch.setattr(native_jobs, 'run', fail)
    def evaluate():
        return cache.evaluate(policy_export(), 'unused', {}, [991,992], tmp_path,
                              phase='synthetic', excluded_worlds=[], allow_compute=True)
    with pytest.raises(ValueError, match='native failure'): evaluate()
    with pytest.raises(FileExistsError, match='preserve'): evaluate()
    assert len(list(tmp_path.glob('*/started.json'))) == 1


def test_published_basket_and_receipt_identity_are_part_of_cache_admission(tmp_path, monkeypatch):
    _, executed = setup(monkeypatch)
    opening = dict(recommendation_id='a'*64, candidate_id='trade',
                   request=dict(candidates=[dict(id='trade',fees_usd=1)]))
    def evaluate(basket=None, **kwargs):
        return cache.evaluate(policy_export(), 'unused', {}, [991,992], tmp_path,
            phase='synthetic', excluded_worlds=[], opening=basket, **kwargs)
    evaluate(allow_compute=True)
    with pytest.raises(cache.CalculationRequired): evaluate(opening)
    selected = evaluate(opening,allow_compute=True)
    assert selected['opening'] == opening and len(executed) == 2
    assert evaluate(opening)['cache_hit']
    for change in [dict(opening,recommendation_id='b'*64),
                   dict(opening,request=dict(candidates=[dict(id='trade',fees_usd=2)]))]:
        with pytest.raises(cache.CalculationRequired): evaluate(change)
    assert len(executed) == 2


def test_all_lives_are_admitted_before_any_worlds_are_generated(tmp_path, monkeypatch):
    _, executed = setup(monkeypatch)
    real = native_jobs.preflight
    def reject(inputs, *args, **kwargs):
        if inputs['selected'] == ['b']:
            raise ValueError('unsupported accounting')
        return real(inputs, *args, **kwargs)
    monkeypatch.setattr(native_jobs, 'preflight', reject)
    exported = policy_export()
    second = deepcopy(exported['policies'][0]); second['life'] = 'b'
    exported['policies'].append(second)
    with pytest.raises(ValueError, match='unsupported accounting'):
        cache.evaluate(exported, 'unused', {}, [991,992], tmp_path,
                       phase='synthetic', excluded_worlds=[], allow_compute=True)
    assert not executed


def test_refresh_reference_changes_cache_identity_and_is_never_implicitly_adopted(tmp_path, monkeypatch):
    _, executed = setup(monkeypatch)
    exported = policy_export()
    exported['policies'][0]['params']['accounted_reference'] = True
    opening = dict(recommendation_id='a'*64, candidate_id='noop', request=dict(candidates=[dict(id='noop')]))
    path = tmp_path/'reference.json'
    path.write_text('synthetic native transport fixture')
    references = {'a':dict(path=str(path.resolve()), sha256=native_jobs.native_audit.sha(path))}
    def evaluate(refs=None, **kwargs):
        return cache.evaluate(exported, 'unused', {}, [991,992], tmp_path/'cache',
            phase='synthetic', excluded_worlds=[], opening=opening, reference_refreshes=refs, **kwargs)
    ordinary = evaluate(allow_compute=True)
    with pytest.raises(cache.CalculationRequired): evaluate(references)
    restored = evaluate(references, allow_compute=True)
    assert ordinary['lives'] != restored['lives'] and len(executed) == 2
    assert evaluate(references)['cache_hit']
    assert evaluate()['lives'] == ordinary['lives']


def test_accounting_sources_are_required_and_change_cache_identity(tmp_path, monkeypatch):
    _, executed = setup(monkeypatch)
    opening = dict(recommendation_id='a'*64, candidate_id='noop', request=dict(candidates=[dict(id='noop')]))
    path = tmp_path/'accounting.json'
    path.write_text('synthetic source, native admission mocked')
    source = dict(path=str(path.resolve()), sha256=native_jobs.native_audit.sha(path))
    def evaluate(sources=None, **kwargs):
        return cache.evaluate(policy_export(), 'unused', {}, [991,992], tmp_path/'cache',
            phase='synthetic', excluded_worlds=[], opening=opening, opening_accounting=sources, **kwargs)
    original = evaluate(allow_compute=True)
    with pytest.raises(cache.CalculationRequired):
        evaluate({'a': source})
    supplied = evaluate({'a': source}, allow_compute=True)
    assert supplied['opening_accounting'] == {'a': source}
    assert supplied['lives'] != original['lives'] and len(executed) == 2
    assert evaluate({'a': source, 'unused': source})['cache_hit']
    with pytest.raises(ValueError, match='missing a selected life'):
        evaluate({'other': source}, allow_compute=True)
    path.write_text('changed evidence')
    with pytest.raises(ValueError, match='changed after binding'):
        evaluate({'a': source}, allow_compute=True)
    changed = dict(source, sha256=native_jobs.native_audit.sha(path))
    with pytest.raises(cache.CalculationRequired):
        evaluate({'a': changed})
    assert len(executed) == 2


def test_accounting_without_opening_is_rejected_before_native_preflight(tmp_path, monkeypatch):
    admitted, executed = setup(monkeypatch)
    path = tmp_path/'accounting.json'; path.write_text('synthetic')
    source = dict(path=str(path.resolve()), sha256=native_jobs.native_audit.sha(path))
    with pytest.raises(ValueError, match='explicit opening holdings'):
        cache.evaluate(policy_export(), 'unused', {}, [991,992], tmp_path/'cache',
            phase='synthetic', excluded_worlds=[], allow_compute=True, opening_accounting={'a': source})
    assert not admitted and not executed
