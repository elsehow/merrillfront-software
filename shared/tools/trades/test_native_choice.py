from copy import deepcopy
import json

import pytest
from . import native_choice, native_jobs, native_risk, joint
from .test_joint import fixture
from .identity import digest
from tools.comparison.native_audit import sha


def result(value, supported=True, eligible=True):
    """A comparison whose every path ends with `value` more wealth than the reference."""
    wealth = value if isinstance(value, list) else [value, value]
    differences = [dict(essential_shortfall_usd=0., flexible_paid_fraction=0., terminal_wealth_usd=float(w))
                   for w in wealth]
    return dict(comparison=dict(supported_improvement=supported, differences=differences),
                claim_eligibility=dict(matched_exposure_claim=eligible))


def test_native_choice_does_not_pool_selected_lives_or_weigh_conflicting_candidates():
    chosen = ('x', 'supported_improvement_at_least_as_good_on_every_path')
    cases = dict(a=dict(x=result(100), y=result(50)), b=dict(x=result(70), y=result(20)))
    assert native_choice.common_choice(cases, 'baseline') == chosen
    cases['b']['y'] = result(80)
    assert native_choice.common_choice(cases, 'baseline') == ('baseline', 'supported_candidates_need_a_person_to_weigh')
    cases['b']['y'] = result(80, eligible=False)
    assert native_choice.common_choice(cases, 'baseline')[0] == 'x'
    cases['b']['x'] = result(70, supported=False)
    assert native_choice.common_choice(cases, 'baseline') == ('baseline', 'no_supported_challenger')
    with pytest.raises(ValueError): native_choice.common_choice({}, 'baseline')


def test_single_executable_baseline_yields_no_comparison_or_superiority_claim(tmp_path, monkeypatch):
    request = dict(candidates=[dict(id='baseline')])
    validation = []
    for label in ('hold', 'baseline'):
        opening = dict(id=label)
        validation.append(dict(kind='conditional_comparison_validation', worlds_generated=0,
            execution_authority=False, opening_trade=opening,
            provenance=dict(decision=dict(opening_trade=opening, params={}))))
    designs = native_jobs.designs(validation, request, 'baseline', [991, 992])
    assert designs == {}
    with pytest.raises(ValueError, match='declared reference'):
        native_jobs.designs(validation, request, 'missing', [991, 992])

    folder = tmp_path / 'life-000'
    folder.mkdir()
    path = folder / 'validation.jsonl'
    path.write_text(''.join(json.dumps(row) + '\n' for row in validation))
    binding = dict(phase='synthetic', content_sha256='binding', jobs=[
        dict(life='a', folder=folder.name, validation_sha256=sha(path), designs=designs)])
    inputs = dict(inputs_id='inputs', request=request, reference='baseline', jobs=[dict(life='a')])
    outcomes = dict(content_sha256='outcomes', outcomes=dict(a={}))
    monkeypatch.setattr(native_choice, 'load_run', lambda _: (tmp_path, binding, inputs, outcomes))

    decision = native_choice.screen(tmp_path)
    assert decision['comparisons'] == {'a': {}}
    assert decision['provisional_id'] == 'baseline'
    assert decision['reason'] == 'no_supported_challenger'
    assert decision['confirmation_required'] is False
    risk_cases = {scale: decision['comparisons'] for scale in native_risk.SCALES}
    assert native_risk.reduce(risk_cases, 'baseline') == ('baseline', 'no_supported_challenger', [])


def test_a_candidate_is_chosen_over_another_only_path_by_path():
    # The same median, but x is no worse on any path and better on one.
    cases = dict(a=dict(x=result([10, 10]), y=result([10, 5])))
    assert native_choice.common_choice(cases, 'baseline')[0] == 'x'
    # Each is better on a different path: that trade is a person's to weigh.
    cases = dict(a=dict(x=result([10, 0]), y=result([0, 10])))
    assert native_choice.common_choice(cases, 'baseline')[0] == 'baseline'
    # An essential shortfall a cent larger on one path is worse.
    y = result([10, 10]); y['comparison']['differences'][0]['essential_shortfall_usd'] = .02
    cases = dict(a=dict(x=result([10, 10]), y=y))
    assert native_choice.common_choice(cases, 'baseline')[0] == 'x'
    # Unsupported candidates never compete.
    assert native_choice.common_choice(dict(a=dict(x=result(10, supported=False))), 'baseline')[0] == 'baseline'


def test_confirmation_subset_preserves_exact_basket_and_every_selected_life_policy():
    handoffs, request, roots = fixture()
    inputs = joint.bind(handoffs, request, roots, 'baseline')
    before = deepcopy(inputs)
    subset = native_choice.subset(inputs, 'alternate')
    assert inputs == before
    assert subset['request'] == inputs['request']
    assert subset['jobs'] == inputs['jobs']
    assert subset['confirmation'] == dict(parent_inputs_id=inputs['inputs_id'], winner='alternate')
    assert subset['inputs_id'] == digest({k:v for k,v in subset.items() if k != 'inputs_id'})
    with pytest.raises(ValueError): native_choice.subset(inputs, 'baseline')
    with pytest.raises(ValueError): native_choice.subset(inputs, 'unknown')
    inputs['request']['candidates'].append(dict(id='other', sales=[], buys=[], fees_usd=99))
    inputs['arm_roots']['other'] = '60'
    for job in inputs['jobs']:
        job['conditional_policies']['policies'].append(dict(id='other', params=deepcopy(job['trial']['params'])))
    selected = native_choice.subset(inputs, 'alternate')
    assert selected['request'] == before['request'] and selected['jobs'] == before['jobs']


def test_confirmation_reserves_exploration_worlds_and_freezes_choice_before_preflight(tmp_path, monkeypatch):
    from tools.comparison.contract import seal
    from tools.comparison.study import write
    handoffs, request, roots = fixture()
    inputs = joint.bind(handoffs, request, roots, 'baseline')
    binding = dict(content_sha256='binding', phase='exploration', engine='native', settings={},
                   excluded_worlds=[1000], world_ids=[991,992])
    outcomes = dict(content_sha256='outcomes')
    monkeypatch.setattr(native_choice, 'load_run', lambda _: (tmp_path, binding, inputs, outcomes))
    screen = seal(dict(kind='selected_life_native_screen', binding_sha256='binding',
        outcomes_sha256='outcomes', inputs_id=inputs['inputs_id'], provisional_id='alternate', confirmation_required=True))
    write(tmp_path/'screen.json', screen)
    calls = []
    def preflight(*args, **kwargs):
        calls.append((args, kwargs))
        return 'prepared'
    monkeypatch.setattr(native_choice.native_jobs, 'preflight', preflight)
    assert native_choice.prepare_confirmation(tmp_path, [993,994], tmp_path/'confirm') == 'prepared'
    args, kwargs = calls[0]
    assert args[0]['request'] == inputs['request']
    assert args[0]['confirmation']['screen_sha256'] == screen['content_sha256']
    assert kwargs == dict(phase='confirmation', excluded_worlds=[991,992,1000])
    binding['phase'] = 'confirmation'
    with pytest.raises(ValueError, match='exploratory choice'):
        native_choice.prepare_confirmation(tmp_path, [995,996], tmp_path/'second')
    assert len(calls) == 1


def test_confirmation_rejects_changed_model_roster_or_frozen_basket(tmp_path, monkeypatch):
    from tools.comparison.contract import seal
    from tools.comparison.study import write
    handoffs, request, roots = fixture()
    parent_inputs = joint.bind(handoffs, request, roots, 'baseline')
    parent_root = tmp_path/'explore'; parent_root.mkdir()
    parent_binding = dict(content_sha256='parent-binding', phase='exploration', engine='native', settings=dict(market='same'), sources=dict(source='hash'), world_ids=[991,992], excluded_worlds=[1000])
    parent_outcomes = dict(content_sha256='parent-outcomes')
    decision = seal(dict(kind='selected_life_native_screen', provisional_id='alternate',
        outcomes_sha256='parent-outcomes', binding_sha256='parent-binding',
        inputs_id=parent_inputs['inputs_id'], confirmation_required=True))
    write(parent_root/'screen.json', decision)
    inputs = native_choice.confirmation_inputs(parent_inputs, decision, parent_root/'screen.json')
    binding = dict(parent_binding, phase='confirmation', world_ids=[993,994], content_sha256='child-binding')
    outcomes = dict(content_sha256='child-outcomes')
    comparisons = {life: dict(alternate=result(100)) for life in inputs['selected']}
    child = tmp_path/'confirm'; child.mkdir()
    state = [child,binding,inputs,outcomes,comparisons]
    monkeypatch.setattr(native_choice, 'load_run', lambda path: tuple(state[:4]) if path == child
                        else (parent_root,parent_binding,parent_inputs,parent_outcomes))
    monkeypatch.setattr(native_choice, 'compare_run', lambda _: tuple(state))
    report = native_choice.confirm(child)
    assert report['passed'] and report['winner'] == 'alternate'
    assert not report['recommendation_eligible'] and not report['execution_authority']
    for changed in [dict(binding, world_ids=[992,993]), dict(binding, world_ids=[999,1000]), dict(binding, settings=dict(market='other')),
                    dict(binding, engine='other'), dict(binding, sources=dict(source='changed'))]:
        state[1] = changed
        with pytest.raises(ValueError, match='exploratory choice'): native_choice.confirm(child)
    state[1] = binding
    changed_inputs = deepcopy(inputs)
    changed_inputs['request']['candidates'][1]['fees_usd'] += 1
    state[2] = changed_inputs
    with pytest.raises(ValueError, match='frozen basket'): native_choice.confirm(child)
