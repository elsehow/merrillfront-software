"""Lifecycle tests; native search/accounting correctness lives in its own suites."""
from copy import deepcopy
import json

import pytest

from . import allocation, native_coordinator as c, native_search
from .test_native_search import setup
from tools.comparison.contract import seal
from tools.comparison.study import write, read_sealed


def fixture(tmp_path, monkeypatch, *, blockers=()):
    inputs,binary,settings,models=setup(tmp_path,monkeypatch)
    context=dict(id='context',binary=binary)
    saved=dict(context_id='context',selected=inputs['selected'],generation=1)
    selection=allocation.selection_id(saved)
    inputs['selection_id']=selection
    inputs['context_id']='context'
    inputs.pop('inputs_id');inputs['inputs_id']=allocation.digest(inputs)
    monkeypatch.setattr(allocation,'root',lambda _:tmp_path/'planning')
    monkeypatch.setattr(allocation,'context',lambda *a:context)
    monkeypatch.setattr(c.recommendation,'selection',lambda *a:saved)
    monkeypatch.setattr(c.joint,'prepare_current',lambda *a:deepcopy(inputs))
    monkeypatch.setattr(c,'model_review',lambda design:dict(blockers=list(blockers), assumptions=[], native_scopes={}))
    evaluation=tmp_path/'evaluation.json'
    write(evaluation,dict(settings=dict(settings,security_risk=str(models[1.])),
                          worlds=[100,101],excluded_worlds=[999]))
    reserved=tmp_path/'reserved.json'
    write(reserved,seal(dict(world_ids=list(range(5000,9096)))))
    config=tmp_path/'search-config.json'
    write(config,dict(schema_version=1,risk_models={str(k):str(v) for k,v in models.items()},
        exploration=[991,992],confirmation=[993,994],reserved_rosters=[str(reserved)],path_budget=10000))
    monkeypatch.setenv('MERRILLFRONT_NATIVE_EVALUATION',str(evaluation))
    monkeypatch.setenv('MERRILLFRONT_NATIVE_SEARCH',str(config))
    return context,saved,selection,config,evaluation,inputs


def test_preparation_is_zero_world_and_unsupported_accounting_never_runs(tmp_path,monkeypatch):
    _,_,selection,_,_,_=fixture(tmp_path,monkeypatch,blockers=['fund model not validated'])
    monkeypatch.setattr(native_search,'run',lambda *a,**k:pytest.fail('Unsupported model generated worlds'))
    record=c.prepare('plan','context',selection)
    assert record['worlds_generated']==0
    assert record['ready'] is False and record['recommendation_eligible'] is False
    assert record['blockers']==['fund model not validated']
    assert c.prepare('plan','context',selection)==record
    with pytest.raises(ValueError,match='Cannot run this recommendation model'):
        c.run('plan',record['attempt_id'])
    assert not (allocation.root('plan')/'native-searches/world-claims.json').exists()


@pytest.mark.parametrize('original_bundle', [False, True])
def test_shared_evidence_is_bound_before_preparation_and_changes_revoke_it(tmp_path, monkeypatch, original_bundle):
    from . import native_accounting, native_jobs
    from .test_native_accounting import receipt
    from tools.comparison.native_audit import sha
    _, _, selection, _, evaluation, inputs = fixture(tmp_path, monkeypatch)
    path = tmp_path/'accounting.json'; path.write_text('synthetic transport evidence')
    source = dict(path=str(path.resolve()), sha256=sha(path))
    sources = {life:source for life in inputs['selected']}
    configured = json.loads(evaluation.read_text())
    if original_bundle:
        plan = tmp_path/'source.yaml'; plan.write_text('synthetic original plan')
        declared = dict(schema_version=1,plan=dict(path=str(plan.resolve()),sha256=sha(plan)),evidence=source)
        evaluation.write_text(json.dumps(dict(configured,opening_accounting_source=declared)))
        def materialize(value, binary, bundle, directory, **kwargs):
            assert value['selected'] == inputs['selected'] and bundle == declared
            return native_accounting.bind(value,sources), {}
        monkeypatch.setattr(c.native_accounting_prepare,'cached',materialize)
    else:
        evaluation.write_text(json.dumps(dict(configured, opening_accounting=dict(sources, unselected=source))))
    original = native_jobs.preflight
    admitted = []
    def preflight(inputs, binary, settings, worlds, root, **options):
        assert native_accounting.from_jobs(inputs['jobs']) == sources
        binding = original(inputs, binary, settings, worlds, root, **options)
        binding['sources'].update(native_accounting.files(inputs['jobs']))
        for job in binding['jobs']:
            validation = root/job['folder']/'validation.jsonl'
            validation.write_text(json.dumps(dict(provenance=dict(household=dict(opening_accounting=receipt(source)))))+'\n')
            job['validation_sha256'] = sha(validation)
        binding = seal(binding)
        (root/'binding.json').write_text(json.dumps(binding))
        admitted.append(inputs)
        return binding
    monkeypatch.setattr(native_jobs, 'preflight', preflight)
    record = c.prepare('plan', 'context', selection)
    assert len(admitted) == 4 and record['worlds_generated'] == 0
    assert record['configuration']['source_files'][source['path']] == source['sha256']
    c.admitted('plan', record['attempt_id'])
    path.write_text('changed evidence')
    with pytest.raises(ValueError, match='changed after binding'):
        c.admitted('plan', record['attempt_id'])
    assert len(admitted) == 4


def test_check_model_and_protected_rosters_are_bound_before_preparation(tmp_path,monkeypatch):
    _,_,selection,config,evaluation,_=fixture(tmp_path,monkeypatch)
    monkeypatch.setattr(c.joint,'prepare_current',lambda *a:pytest.fail('Invalid configuration reached broker'))
    value=json.loads(config.read_text())
    for protected in (100,999,5000,9095):
        config.write_text(json.dumps(dict(value,confirmation=[protected,protected+1])))
        with pytest.raises(ValueError,match='disjoint'):
            c.prepare('plan','context',selection)
    config.write_text(json.dumps(value))
    model=json.loads(evaluation.read_text())
    model['settings']['security_risk']=value['risk_models']['0.5']
    evaluation.write_text(json.dumps(model))
    with pytest.raises(ValueError,match='same nominal'):
        c.prepare('plan','context',selection)
    assert not (allocation.root('plan')/'native-searches').exists()


def test_changed_configuration_or_selection_cannot_start_prepared_search(tmp_path,monkeypatch):
    _,saved,selection,config,_,_=fixture(tmp_path,monkeypatch)
    record=c.prepare('plan','context',selection)
    monkeypatch.setattr(native_search,'run',lambda *a,**k:pytest.fail('Stale preparation ran'))
    original=config.read_bytes();config.write_bytes(original+b' ')
    with pytest.raises(ValueError,match='configuration changed'):
        c.run('plan',record['attempt_id'])
    config.write_bytes(original)
    saved['generation']=2
    with pytest.raises(ValueError,match='selected lives changed'):
        c.run('plan',record['attempt_id'])


def test_failed_attempt_cannot_reuse_confirmation_even_after_config_change(tmp_path,monkeypatch):
    _,_,selection,config,_,_=fixture(tmp_path,monkeypatch)
    record=c.prepare('plan','context',selection)
    calls=[]
    def fail(*a,**k):
        calls.append('run')
        raise RuntimeError('interrupted calculation')
    monkeypatch.setattr(native_search,'run',fail)
    with pytest.raises(RuntimeError,match='interrupted'):
        c.run('plan',record['attempt_id'])
    with pytest.raises(ValueError,match='already claimed'):
        c.run('plan',record['attempt_id'])
    value=json.loads(config.read_text());value['path_budget']+=1
    config.write_text(json.dumps(value))
    newer=c.prepare('plan','context',selection)
    assert newer['attempt_id']!=record['attempt_id']
    with pytest.raises(ValueError,match='already claimed'):
        c.run('plan',newer['attempt_id'])
    assert calls==['run']


def test_completed_search_is_reviewed_and_published_without_rerunning_worlds(tmp_path,monkeypatch):
    _,_,selection,_,_,inputs=fixture(tmp_path,monkeypatch)
    record=c.prepare('plan','context',selection)
    events=[]
    result=dict(proposal_id='proposal',candidate=dict(id='winner'))
    def run(root,*,refine):
        claims=read_sealed(allocation.root('plan')/'native-searches/world-claims.json')
        assert claims['attempts'][record['attempt_id']]==[991,992,993,994]
        events.append('run')
        assert refine(inputs,'center') is None
        write(root/'result.json',result)
    monkeypatch.setattr(native_search,'run',run)
    monkeypatch.setattr(c.joint,'refine_current',lambda i,center:events.append('refine'))
    monkeypatch.setattr(native_search,'completed',lambda root:(root,None,None,result,None))
    def review(*args):
        assert args==('context',selection,'proposal','winner')
        events.append('review');return {'exact':'review'}
    monkeypatch.setattr(c.joint,'review_current',review)
    def prepare(plan,root,review,*,expected_selection_id):
        assert review=={'exact':'review'} and expected_selection_id==selection
        events.append('validate publication');return {'native':'publication'}
    monkeypatch.setattr(c.recommendation,'prepare',prepare)
    monkeypatch.setattr(c.recommendation,'publish',lambda p,v:(events.append('publish'),v)[1])
    assert c.run('plan',record['attempt_id'])=={'native':'publication'}
    assert events==['run','refine','review','validate publication','publish']
    c.run('plan',record['attempt_id'])
    assert events.count('run')==1 and events.count('publish')==2


@pytest.mark.parametrize('changed_during_scout', [False, True])
def test_coordinator_runs_the_actual_search_and_refinement_connection(tmp_path, monkeypatch, changed_during_scout):
    """Keep both orchestration layers real; substitute only synthetic work.

    Separate coordinator/search tests had incompatible callback contracts and
    missed a failure after the first scout. No broker, MC or publication here.
    """
    from pathlib import Path
    from . import native_choice, native_jobs, native_risk

    context, _, selection, _, _, inputs = fixture(tmp_path, monkeypatch)
    prepared = c.prepare('plan', 'context', selection)
    runs, refinements = [], []

    def run_case(folder):
        folder = Path(folder)
        runs.append(folder.name)
        binding = read_sealed(folder/'binding.json')
        write(folder/'started.json', {})
        write(folder/'outcomes.json', seal(dict(kind='selected_life_joint_outcomes',
            binding_sha256=binding['content_sha256'], inputs_id=inputs['inputs_id'],
            outcomes={life:{} for life in inputs['selected']})))
        if changed_during_scout:
            context['id'] = 'changed-after-scout'

    def scout(folder):
        binding = read_sealed(folder/'binding.json')
        outcomes = read_sealed(folder/'outcomes.json')
        screen = seal(dict(kind='selected_life_native_refinement_screen', center_id='alternate',
            binding_sha256=binding['content_sha256'], outcomes_sha256=outcomes['content_sha256']))
        write(folder/'refinement-screen.json', screen)
        return screen

    def refine(actual, center):
        assert actual == inputs and center == 'alternate'
        refinements.append(actual['broker_proposals']['proposal_id'])
        return None

    def completed(folder):
        # Financial comparison auditing is tested separately; inspect the real
        # orchestration artifacts at its boundary without certifying a model.
        _, design, actual = native_search.check(folder)
        native_search.check_refinement(folder, design, actual)
        return folder, design, actual, read_sealed(folder/'result.json'), {}

    monkeypatch.setattr(native_jobs, 'run', run_case)
    monkeypatch.setattr(native_choice, 'refinement_screen', scout)
    monkeypatch.setattr(c.joint, 'refine_current', refine)
    monkeypatch.setattr(native_risk, 'screen', lambda *a: dict(provisional_id='baseline',
        confirmation_required=False, reason='no_supported_challenger', content_sha256='synthetic'))
    monkeypatch.setattr(native_search, 'completed', completed)
    monkeypatch.setattr(c.joint, 'review_current', lambda *a: dict(candidate=a[-1]))
    monkeypatch.setattr(c.recommendation, 'prepare', lambda p, folder, review, **k: review)
    monkeypatch.setattr(c.recommendation, 'publish', lambda p, review: review)
    if changed_during_scout:
        with pytest.raises(ValueError, match='selected lives changed'):
            c.run('plan', prepared['attempt_id'])
        assert runs == ['scout'] and not refinements
    else:
        assert c.run('plan', prepared['attempt_id']) == dict(candidate='baseline')
        assert runs == ['scout', 'exploration-0.5', 'exploration-1.0', 'exploration-2.0']
        assert refinements == [inputs['broker_proposals']['proposal_id']]


def test_changed_household_after_calculation_cannot_publish(tmp_path,monkeypatch):
    context,_,selection,_,_,_=fixture(tmp_path,monkeypatch)
    record=c.prepare('plan','context',selection)
    def run(*a,**k):context['id']='refreshed'
    monkeypatch.setattr(native_search,'run',run)
    monkeypatch.setattr(c.recommendation,'publish',lambda *a:pytest.fail('Stale result published'))
    with pytest.raises(ValueError,match='selected lives changed'):
        c.run('plan',record['attempt_id'])


def test_changed_search_configuration_after_calculation_cannot_publish(tmp_path,monkeypatch):
    _,_,selection,config,_,_=fixture(tmp_path,monkeypatch)
    record=c.prepare('plan','context',selection)
    def run(*a,**k):config.write_bytes(config.read_bytes()+b' ')
    monkeypatch.setattr(native_search,'run',run)
    monkeypatch.setattr(c.recommendation,'publish',lambda *a:pytest.fail('Changed configuration published'))
    with pytest.raises(ValueError,match='configuration changed'):
        c.run('plan',record['attempt_id'])


def test_planning_dispatch_uses_the_native_coordinator(tmp_path,monkeypatch):
    _,_,selection,_,_,_=fixture(tmp_path,monkeypatch)
    calls=[]
    monkeypatch.setattr(c,'prepare',lambda *args:(calls.append(args),{'ready':False})[1])
    monkeypatch.setattr(c,'run',lambda *args:(calls.append(args),{'published':True})[1])
    assert allocation.execute('plan',dict(action='native-search-prepare',context_id='context',
        selection_id=selection))=={'ready':False}
    assert allocation.execute('plan',dict(action='native-search-run',context_id='context',
        attempt_id='prepared'))=={'published':True}
    assert calls==[('plan','context',selection),('plan','prepared')]


def test_native_plan_and_pending_target_do_not_use_preview_bands(tmp_path,monkeypatch):
    context,saved,selection,_,_,_=fixture(tmp_path,monkeypatch)
    catalogue=dict(kind='conditional_fork_inputs',lives={life:{} for life in saved['selected']})
    monkeypatch.setattr(allocation,'ensure_policy_inputs',lambda *a:catalogue)
    monkeypatch.setattr(c.recommendation,'current',lambda *a:None)
    monkeypatch.setattr(allocation,'run_preview',lambda *a,**k:pytest.fail('Pending plan ran Check'))
    assert allocation.execute('plan',dict(action='forks'))==catalogue
    target=allocation.selected_target('plan',context,saved)
    assert target['kind']=='native_recommendation_pending' and target['selection_id']==selection
    assert target['recommendation_eligible'] is False and 'weights' not in target
    allocation.atomic(allocation.root('plan')/'selection.json',saved)
    with pytest.raises(ValueError,match='Publish the shared native recommendation'):
        allocation.execute('plan',dict(action='preview',context_id='context',recommendation_id=None))


def test_shared_lot_policy_is_bound_and_cannot_change_after_preparation(tmp_path, monkeypatch):
    _, _, selection, _, evaluation, _ = fixture(tmp_path, monkeypatch)
    original = json.loads(evaluation.read_text())
    evaluation.write_text(json.dumps(dict(original, lot_selection='proportional')))
    record = c.prepare('plan', 'context', selection)
    assert record['configuration']['lot_selection'] == 'proportional'
    evaluation.write_text(json.dumps(dict(original, lot_selection='us_highest_basis_within_security')))
    monkeypatch.setattr(native_search, 'run', lambda *a, **k: pytest.fail('Changed policy ran'))
    with pytest.raises(ValueError, match='configuration changed'):
        c.run('plan', record['attempt_id'])


def test_joint_preparation_rejects_policy_defaulting_before_preflight(tmp_path, monkeypatch):
    _, _, selection, _, evaluation, _ = fixture(tmp_path, monkeypatch)
    declared = dict(json.loads(evaluation.read_text()), lot_selection='us_highest_basis_within_security')
    evaluation.write_text(json.dumps(declared))
    monkeypatch.setattr(native_search, 'prepare', lambda *a, **k: pytest.fail('Mismatched policy reached preflight'))
    with pytest.raises(ValueError, match='lot-selection policy differs'):
        c.prepare('plan', 'context', selection)
