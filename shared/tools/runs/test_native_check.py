"""Presentation keeps complete paired evidence; native audit has separate tests."""
from copy import deepcopy

import pytest

from tools.comparison.contract import seal
from tools.runs import native_check as check


def life(mode='planned_spending'):
    params = dict(spending=mode, own_source=dict(fingerprint='source'),
                  accounting=dict(currency=dict(initial_cad_to_usd=.75)))
    return seal(dict(kind='conditional_policy_life_observations', life='a',
        policy=dict(params=params), execution_authority=False,
        provenance=dict(decision=dict(params=params), engine='engine',
                        futures=dict(seed_count=3, seed_digest='worlds'), binding=dict(tax='native')),
        outcome_frame=dict(worlds=dict(evaluation_date='2026-10-05')),
        binding_sha256='binding', completion_sha256='completion',
        paths=[dict(world_id=i, lifespan_months=1, essential_shortfall_usd=0,
            flexible_planned_usd=20, flexible_paid_usd=min(value, 20), terminal_wealth_usd=1000*i,
            opening_budget=dict(current_targets_funded=True, extra_after_scheduled_usd=value,
                essential_target_usd=100, flexible_target_usd=20),
            flexible_spending_periods=[dict(year=2026, month=10, planned_flex=20,
                                            realized_flex_plus_disc=value)])
            for i,value in enumerate([0, 10, 1000])]))


def test_complete_path_quantiles_and_unavailable_opening_budgets():
    original = life()
    result = check.life_case(original)
    assert result['opening']['extra_after_scheduled_usd']['p50'] == 10
    assert result['months'][0]['realized_flexible_usd']['mean'] == pytest.approx(1010/3)
    for budget in [None, dict(original['paths'][0]['opening_budget'],
                            current_targets_funded=False, extra_after_scheduled_usd=None)]:
        changed = deepcopy(original)
        changed['paths'][0]['opening_budget'] = budget
        changed['paths'][0]['essential_shortfall_usd'] = .01
        changed['paths'][0]['flexible_spending_periods'] = []
        result = check.life_case(seal(changed))
        assert result['opening']['extra_after_scheduled_usd'] is None
        assert result['opening']['funded_paths'] == 2
        assert result['opening']['observed_paths'] == (2 if budget is None else 3)
        assert result['essential_shortfall_paths'] == 1
        assert result['months'][0]['alive_paths'] == 2


@pytest.mark.parametrize('supplied', [False, True])
def test_published_trajectory_requires_exact_basket_policy_and_model(tmp_path, supplied):
    from tools.comparison.native_audit import sha
    candidate = dict(id='recommended', sales=[], buys=[], fees_usd=2)
    params = life()['policy']['params']
    settings = dict(market_deck='synthetic')
    record = seal(dict(kind='household_joint_recommendation', recommendation_eligible=True,
        execution_authority=False, evaluation_settings=settings, selected=['a'],
        policy=dict(chains=dict(a=[])), native_policies=dict(a=params),
        candidate=candidate, opening_request=dict(candidates=[deepcopy(candidate)])))
    evaluation = dict(settings=settings)
    if supplied:
        path = tmp_path/'accounting.json'; path.write_text('synthetic source')
        source = dict(path=str(path.resolve()), sha256=sha(path))
        record = seal(dict(record, opening_accounting={'a': source}))
        evaluation['opening_accounting'] = {'a': source, 'other-life': source}
    exports = {mode:dict(policies=[dict(life='a',params=life(mode)['policy']['params'])]) for mode in check.MODES}
    result = check.published_opening(record, exports, evaluation, [])
    assert result['candidate_id'] == 'recommended'
    assert result['recommendation_id'] == record['content_sha256']
    assert result['request']['candidates'] == [candidate]
    for mutate in [lambda r:r['candidate'].update(fees_usd=3),
                   lambda r:r['evaluation_settings'].update(market_deck='other'),
                   lambda r:r['native_policies']['a'].update(expected_wealth_usd=1),
                   lambda r:r['policy']['chains'].update(a=[{'held_stock':.5}]),
                   lambda r:r.update(execution_authority=True)]:
        bad = deepcopy(record); mutate(bad)
        with pytest.raises(ValueError):
            check.published_opening(seal(bad), exports, evaluation, [])
    if supplied:
        with pytest.raises(ValueError, match='accounting evidence differs'):
            check.published_opening(record, exports, dict(settings=settings), [])
        with pytest.raises(ValueError, match='accounting evidence differs'):
            check.published_opening(seal(dict(record, opening_accounting=None)), exports, evaluation, [])
        changed = tmp_path/'other.json'; changed.write_text('different source')
        with pytest.raises(ValueError, match='accounting evidence differs'):
            check.published_opening(record, exports, dict(evaluation,
                opening_accounting={'a':dict(path=str(changed.resolve()), sha256=sha(changed))}), [])
        path.write_text('changed after publication')
        with pytest.raises(ValueError, match='changed after binding'):
            check.published_opening(record, exports, evaluation, [])


def test_each_path_reports_its_flexible_budget_paid_and_end_wealth():
    result = check.life_case(life())
    assert result['flexible_paid_fraction']['p50'] == .5
    assert result['flexible_paid_fraction']['mean'] == pytest.approx(.5)
    assert result['terminal_wealth_usd']['p50'] == 1000
    record = life()
    record['paths'][0]['flexible_planned_usd'] = 0
    record['paths'][0]['flexible_paid_usd'] = 0
    # A path that budgeted nothing was short of nothing.
    assert check.life_case(seal(record))['flexible_paid_fraction']['mean'] == pytest.approx(2.5/3)


@pytest.mark.parametrize('setting', ['lifecycle_template', 'security_risk'])
def test_frozen_model_copy_requires_both_published_content_identities(tmp_path, setting):
    from tools.comparison.native_audit import sha
    original = tmp_path / 'input.yaml'
    frozen = tmp_path / 'frozen.json'
    original.write_text('independently invented model input')
    frozen.write_bytes(original.read_bytes())
    settings = {setting: str(original), 'sequencer': 'proportional'}
    record = dict(evaluation_settings={**settings, setting: str(frozen)},
                  source_files={str(original): sha(original), str(frozen): sha(frozen)})
    assert check.published_settings_match(record, settings)
    assert not check.published_settings_match(record, dict(settings, sequencer='tax-aware'))
    unbound = tmp_path / 'unbound.yaml'
    unbound.write_bytes(original.read_bytes())
    assert not check.published_settings_match(record, {**settings, setting: str(unbound)})
    for changed in (original, frozen):
        before = changed.read_bytes()
        changed.write_text('altered model input')
        assert not check.published_settings_match(record, settings)
        changed.write_bytes(before)
    del record['source_files'][str(original)]
    assert not check.published_settings_match(record, settings)


def test_annual_essentials_uses_lived_calendar_years_and_requires_complete_detail():
    assert check.annual_essentials(life()['paths']) is None
    paths = [dict(lifespan_months=2,
        details=dict(essential_periods=[dict(month=0,need_usd=100,shortfall_usd=2),
                                       dict(month=1,need_usd=1000,shortfall_usd=0)]),
        flexible_spending_periods=[dict(year=2026,month=12),dict(year=2027,month=1)]),
        dict(lifespan_months=0,details=dict(essential_periods=[]),flexible_spending_periods=[])]
    result = check.annual_essentials(paths)
    # Lifetime aggregation would hide the 2% shortfall in December.
    assert result['paths_with_year_above_threshold'] == 1
    assert result['worst_year_fraction']['mean'] == .01
    paths[0]['details']['essential_periods'].pop()
    with pytest.raises(ValueError,match='every lived'):
        check.annual_essentials(paths)


def compare(monkeypatch, lives=None, metadata=None):
    lives = lives or {mode:life(mode) for mode in check.MODES}
    receipts = {mode:dict(selected=['a'], worlds=[0,1,2], cache_hit=True, content_sha256=mode)
                for mode in check.MODES}
    monkeypatch.setattr(check, 'observations', lambda r: iter([lives[r['content_sha256']]]))
    return check.compare(receipts, metadata or dict(cad_usd=.75, as_of='2026-10-05',
        lives=[dict(id='a', title='A', fingerprint='source')]), context_id='context', chain=[])


def test_paired_result_and_metadata_identity(monkeypatch):
    result = compare(monkeypatch)
    assert result['kind'] == 'conditional_check' and result['cache_hit']
    assert result['execution_authority'] is False and result['recommendation_eligible'] is False
    assert result['paths_per_case'] == 3
    for changed in [dict(cad_usd=.76), dict(as_of='2026-10-06'),
                    dict(lives=[dict(id='a', fingerprint='changed')])]:
        metadata = dict(cad_usd=.75, as_of='2026-10-05', lives=[dict(id='a', fingerprint='source')])
        with pytest.raises(ValueError, match='metadata differs'):
            compare(monkeypatch, metadata=dict(metadata, **changed))


@pytest.mark.parametrize('change', ['engine','tax','worlds','policy','lifespans'])
def test_rejects_more_than_a_spending_rule_change(monkeypatch, change):
    lives = {mode:life(mode) for mode in check.MODES}
    altered = lives['tpaw']
    if change == 'engine': altered['provenance']['engine'] = 'different'
    if change == 'tax': altered['provenance']['binding']['tax'] = 'different'
    if change == 'worlds': altered['paths'][0]['world_id'] = 999
    if change == 'policy': altered['policy']['params']['allocation'] = .5
    if change == 'lifespans': altered['paths'][0]['lifespan_months'] = 2
    lives['tpaw'] = seal(altered)
    with pytest.raises(ValueError): compare(monkeypatch, lives)


def test_evaluation_admits_both_rules_before_any_computation(monkeypatch):
    exports = {mode:dict(bundle_sha256='bundle', policies=[dict(params=dict(spending=mode))])
               for mode in check.MODES}
    evaluation = dict(settings={}, worlds=[1,2], phase='synthetic', excluded_worlds=[])
    calls = []
    def get(exported, *args, allow_compute, **kwargs):
        mode = exported['policies'][0]['params']['spending']
        calls.append((mode, allow_compute))
        if mode == 'tpaw': raise ValueError('unsupported accounting')
        raise check.native_policy_cache.CalculationRequired('missing')
    monkeypatch.setattr(check.native_policy_cache, 'evaluate', get)
    with pytest.raises(ValueError, match='unsupported accounting'):
        check.evaluate(exports, {}, 'engine', evaluation, 'unused', context_id='c', chain=[], allow_compute=True)
    assert calls == [('planned_spending', False), ('tpaw', False)]


def test_native_export_hashes_may_differ_only_alongside_the_spending_rule(monkeypatch):
    exports = {mode:dict(bundle_sha256='bundle', policies=[dict(life='a',
        policy_sha256=str(index)*64, params=dict(spending=mode, expected_wealth_usd=100),
        account_continuation=[dict(name='broker')])])
        for index, mode in enumerate(check.MODES)}
    original = deepcopy(exports)
    evaluation = dict(settings={}, worlds=[1,2], phase='synthetic', excluded_worlds=[])
    calls = []
    def get(exported, *args, **kwargs):
        calls.append(deepcopy(exported))
        return exported
    monkeypatch.setattr(check.native_policy_cache, 'evaluate', get)
    monkeypatch.setattr(check, 'compare', lambda receipts, *args, **kwargs: receipts)
    assert check.evaluate(exports, {}, 'engine', evaluation, 'unused',
                          context_id='c', chain=[]) == exports
    assert exports == original and calls == [exports[mode] for mode in check.MODES]
    for change in ('params', 'account_continuation'):
        changed = deepcopy(exports)
        if change == 'params':
            changed['tpaw']['policies'][0]['params']['expected_wealth_usd'] = 99
        else:
            changed['tpaw']['policies'][0]['account_continuation'][0]['name'] = 'other'
        with pytest.raises(ValueError, match='beyond the declared spending rule'):
            check.evaluate(changed, {}, 'engine', evaluation, 'unused', context_id='c', chain=[])
    assert len(calls) == 2


def test_evaluation_forwards_one_accounting_map_to_both_spending_rules(monkeypatch):
    exports = {mode:dict(bundle_sha256='bundle', policies=[dict(life='a', params=dict(spending=mode))])
               for mode in check.MODES}
    sources = {'a': {'path': 'synthetic-forwarding-only', 'sha256': 'a'*64}}
    calls = []
    def evaluate(*args, **kwargs):
        calls.append(kwargs)
        return {}
    monkeypatch.setattr(check.native_policy_cache, 'evaluate', evaluate)
    monkeypatch.setattr(check, 'compare', lambda *args, **kwargs: None)
    check.evaluate(exports, {}, 'engine', dict(settings={}, worlds=[991,992], phase='synthetic',
        excluded_worlds=[], opening_accounting=sources), 'unused', context_id='c', chain=[])
    assert len(calls) == 2 and all(call['opening_accounting'] == sources for call in calls)


@pytest.mark.parametrize('change_during_read', [False, True])
def test_current_holdings_config_is_explicit_shared_and_checked_after_evaluation(tmp_path, monkeypatch, change_during_read):
    import json
    from tools.comparison.native_audit import sha
    from tools.trades.native_jobs import current_holdings
    from tools.trades.test_native_jobs import holdings_snapshot
    snapshot = holdings_snapshot()
    path = tmp_path/'holdings.json'; path.write_text(json.dumps(snapshot))
    declared = dict(path=str(path.resolve()),sha256=sha(path))
    config = dict(settings={},worlds=[991,992],phase='synthetic',excluded_worlds=[],
        current_holdings=declared,opening_accounting={'a':dict(path='forwarding-only',sha256='a'*64)})
    assert check.current_opening({}) is None
    assert check.current_opening(config) == current_holdings(snapshot)
    exports = {mode:dict(bundle_sha256='bundle', policies=[dict(life='a',params=dict(spending=mode))])
               for mode in check.MODES}
    calls = []
    def evaluate(*args, **kwargs):
        calls.append(kwargs)
        if change_during_read:
            path.write_text(path.read_text()+'\n')
        return {}
    monkeypatch.setattr(check.native_policy_cache, 'evaluate', evaluate)
    monkeypatch.setattr(check, 'compare', lambda *args, **kwargs: 'checked')
    def run(**kwargs):
        return check.evaluate(exports, {}, 'engine', config, 'unused',context_id='c',chain=[],**kwargs)
    if change_during_read:
        with pytest.raises(ValueError,match='changed after binding'):
            run()
    else:
        assert run() == 'checked'
    assert len(calls) == 2 and all(call['opening'] == current_holdings(snapshot) for call in calls)
    # An explicitly selected publication keeps its own basket; it must never
    # silently switch to current holdings just because that file is configured.
    calls.clear()
    published = dict(recommendation_id='a'*64,candidate_id='published',request={'candidates':[{'id':'published'}]})
    assert run(opening=published) == 'checked'
    assert all(call['opening'] == published for call in calls)


def test_comparison_rejects_different_accounting_sources_before_reading_observations(monkeypatch):
    monkeypatch.setattr(check, 'observations', lambda *args: pytest.fail('Mismatched inputs reached observations'))
    receipts = {mode: dict(opening_accounting={'a':mode}) for mode in check.MODES}
    for value in receipts.values():
        value.update(selected=['a'], worlds=[991,992])
    with pytest.raises(ValueError, match='same accounting evidence'):
        check.compare(receipts, {}, context_id='c', chain=[])


def test_original_source_is_shared_by_both_rules_and_publication_keeps_its_prepared_files(tmp_path, monkeypatch):
    from tools.trades.test_native_accounting_prepare import setup, declared_source
    from tools.trades import native_accounting_prepare
    inputs, run, _ = setup(tmp_path, monkeypatch)
    _, prepared = run()
    original = declared_source(tmp_path)
    evaluation = dict(settings={},worlds=[991,992],phase='synthetic',excluded_worlds=[],
                      opening_accounting_source=original)
    record = dict(opening_accounting=prepared['opening_accounting'])
    resolved = check.published_evaluation(record,evaluation)
    assert resolved['opening_accounting'] == record['opening_accounting']
    assert 'opening_accounting_source' not in resolved
    assert evaluation['opening_accounting_source'] == original
    assert native_accounting_prepare.require_origin(resolved['opening_accounting'],original)
    calls=[]
    monkeypatch.setattr(check.native_policy_cache,'evaluate',lambda *a,**kw: calls.append(kw) or {})
    monkeypatch.setattr(check,'compare',lambda *a,**kw: None)
    exports={mode:dict(bundle_sha256='same',policies=[dict(life='a',params=dict(spending=mode))]) for mode in check.MODES}
    check.evaluate(exports,{},'engine',evaluation,'unused',context_id='c',chain=[],opening=inputs['jobs'][0]['opening'])
    assert len(calls)==2 and all(c['opening_accounting_source']==original for c in calls)
    with pytest.raises(ValueError,match='not both'):
        check.published_evaluation(record,dict(evaluation,opening_accounting=record['opening_accounting']))
    bad=deepcopy(original)
    bad['evidence']=original['plan']  # Valid bytes, wrong original evidence.
    with pytest.raises(ValueError,match='differs from the configured'):
        check.published_evaluation(record,dict(evaluation,opening_accounting_source=bad))


@pytest.mark.parametrize('value', [None, True, '', '   ', 4])
def test_shared_lot_policy_requires_a_declared_name(value):
    with pytest.raises(ValueError, match='explicit policy name'):
        check.configured_lot_selection(dict(lot_selection=value))


def test_shared_lot_policy_is_checked_before_reading_or_running_either_trajectory(monkeypatch):
    exports = {mode:dict(bundle_sha256='bundle', policies=[dict(life='a', params=dict(spending=mode))])
               for mode in check.MODES}
    evaluation = dict(settings={}, worlds=[1, 2], phase='synthetic', excluded_worlds=[],
                      lot_selection='us_highest_basis_within_security')
    calls = []
    monkeypatch.setattr(check.native_policy_cache, 'evaluate', lambda *a, **k: calls.append(a[0]) or {})
    monkeypatch.setattr(check, 'compare', lambda *a, **k: 'verified')
    with pytest.raises(ValueError, match='lot-selection policy differs'):
        check.evaluate(exports, {}, 'engine', evaluation, 'unused', context_id='c', chain=[], allow_compute=True)
    assert calls == []
    for exported in exports.values():
        exported['policies'][0]['params']['accounting'] = dict(lot_selection=evaluation['lot_selection'])
    assert check.evaluate(exports, {}, 'engine', evaluation, 'unused', context_id='c', chain=[]) == 'verified'
    assert calls == [exports[mode] for mode in check.MODES]
