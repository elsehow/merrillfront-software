"""Publication/invalidation contract; native evidence is tested by the CLI suite."""
from copy import deepcopy
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path

import pytest

from . import allocation, recommendation as r, native_search
from .test_allocation import fixture, catalogue, declared_policy
from .test_native_tax_evidence import fixture as tax_fixture, change as change_tax
from .test_native_tax_evidence import inherited_loss
from tools.comparison.native_audit import sha


def prepared(tmp_path, monkeypatch, *, accounting=False):
    plan, snapshot = fixture()
    snapshot['book_sha256'] = 'book'
    context = dict(id='context', snapshot=snapshot, directory=tmp_path/'context')
    allocation.atomic(context['directory']/'planning-inputs.json', catalogue()[0])
    monkeypatch.setattr(allocation, 'root', lambda _: tmp_path)
    monkeypatch.setattr(allocation, 'context', lambda *a: context)
    saved = dict(context_id='context', selected=['a'], version=1, generation=1)
    allocation.atomic(tmp_path/'selection.json', saved)
    search = tmp_path/'search'; (search/'life').mkdir(parents=True)
    engine = search/'finplan'; engine.write_text('synthetic engine identity')
    _, tax_binding, _, tax_completion = tax_fixture(search, arms=('hold', 'higher'))
    validation = search/'life/validation.jsonl'
    candidate = dict(id='higher', sales=[], buys=[], fees_usd=0)
    inputs = dict(inputs_id='inputs', request=dict(candidates=[candidate]), broker_proposals=dict(broker_book_sha256='book'),
        policy_roots={'80':declared_policy(plan,['a'],'80')},
        jobs=[dict(life='a', conditional_policies=dict(policies=[dict(id='higher', params={'share':.8})]))])
    if accounting:
        source = tmp_path/'accounting.json'; source.write_text('synthetic transport evidence')
        inputs['jobs'][0]['opening_accounting'] = dict(path=str(source.resolve()), sha256=sha(source))
        if accounting == 'prepared':
            original = tmp_path/'original-accounting.json'; original.write_text('original supplied costs')
            native = tmp_path/'preparation.json'
            native.write_text(json.dumps(dict(schema_version=1,kind='selected_life_accounting_preparation',
                scope='opening_custody_and_account_contracts',worlds_generated=0,
                independently_verified=False,recommendation_eligible=False,execution_authority=False,
                source_files={str(original.resolve()):sha(original)},
                missing_source_files=[str((tmp_path/'optional-template.yaml').resolve())],
                targets={'a':dict(sha256=sha(source))})))
            inputs['jobs'][0]['opening_accounting']['preparation'] = dict(path=str(native.resolve()),sha256=sha(native))
    monkeypatch.setattr(allocation,'declared_native_policy',lambda *args,**kwargs: dict(
        policy=declared_policy(plan,['a'],'80'),
        exports=[dict(policies=[dict(life='a',params={'share':.8})])]))
    result = dict(context_id='context', selection_id=allocation.selection_id(saved), selected=['a'], root_label='80', candidate=candidate,
        proposal_id='proposal', content_sha256='result', reason='confirmed_native_resource_improvement')
    binding = dict(tax_binding, sources={str(engine):sha(engine)}, settings={'synthetic':True})
    cases = {scale: (search, binding, inputs, tax_completion) for scale in (.5,1.,2.)}
    monkeypatch.setattr(r.native_choice, 'load_run', lambda _: cases[1.])
    reference_id = 'a'*64
    observations = json.dumps(dict(binding=reference_id, months=[dict(source=0, data={})]))
    receipt = dict(input_sha256=reference_id, months=1, reference_worlds_generated=1,
        scoring_futures_used=False, observation_sha256=hashlib.sha256(observations.encode()).hexdigest(),
        inputs=dict(policy={'share':.8}))
    artifact = search/'audit'/'accounted-references'/f'{reference_id}.json'
    allocation.atomic(artifact, dict(schema_version=1, kind='conditional_accounted_reference',
                                    receipt=receipt, observations_json=observations))
    def projection(case, candidate, *, require_reference):
        assert require_reference is True
        return dict(a=dict(ess=1.,goal=97.,detail=None,
            evidence=dict(kind='native_opening_trajectories',candidate_id=candidate,
                accounted_reference=r.native_reference.retained(search,receipt,required=True))))
    monkeypatch.setattr(r.native_plan,'from_case',projection)
    design = dict(source_inputs={str(engine):sha(engine)})
    monkeypatch.setattr(native_search, 'completed', lambda _: (search, design, inputs, result, cases))
    review = dict(kind='joint_broker_review', context_id='context', proposal_id='proposal',
        selection_id=allocation.selection_id(saved),
        candidate=candidate, broker_book_sha256='book', execution_authority=False,
        target_weights=allocation.target_at_share(plan,['a'],snapshot,80)['weights'])
    retained=dict(schema_version=1,kind='retained_joint_broker_proposals',source_files={str(engine):sha(engine)},
        envelope={**{k:review[k] for k in ('context_id','proposal_id','selection_id','broker_book_sha256')},
                  'opening_request':{'candidates':[candidate]}})
    identity=allocation.digest(retained)
    artifact=tmp_path/'broker-proposals'/f'{identity}.json';allocation.atomic(artifact,retained)
    review.update(artifact=dict(path=str(artifact),sha256=sha(artifact),identity=identity),source_files=retained['source_files'])
    monkeypatch.setattr(r.joint,'review_current',lambda *a:deepcopy(review))
    record = r.prepare('plan', search, review, expected_selection_id=allocation.selection_id(saved))
    return context, saved, search, validation, review, record


def test_one_receipt_switches_target_and_revokes_on_evidence_or_selection_change(tmp_path, monkeypatch):
    c, saved, search, _, _, record = prepared(tmp_path, monkeypatch)
    assert allocation.active_target('plan')['kind'] == 'native_recommendation_pending'
    r.publish('plan', record)
    active = allocation.active_target('plan')
    assert active['household_stock_percent'] == 80
    assert active['recommendation_id'] == record['content_sha256']
    assert active['conditional_policy']['chains']['a'][0]['held_stock']==.8
    assert active['policy_projection']['out']['a']['goal'] == 97.
    assert active['policy_projection']['out']['a']['evidence']['candidate_id'] == 'higher'
    assert r.current('plan',c,saved)['candidate']['id'] == 'higher'
    newer = dict(saved,version=2,generation=2)
    allocation.atomic(tmp_path/'selection.json',newer)
    assert r.current('plan',c,newer) is None
    assert allocation.active_target('plan')['kind'] == 'native_recommendation_pending'
    (search/'finplan').write_text('changed engine')
    assert r.current('plan',c,saved) is None


def test_actual_unresolved_tax_queue_blocks_publication_despite_general_validation(tmp_path, monkeypatch):
    _, saved, search, _, review, _ = prepared(tmp_path, monkeypatch)
    case = r.native_choice.load_run(search/'scout')
    change_tax(case, lambda rows: rows[1]['canadian_finalization'].update(closed_unresolved_sales=1), arm='higher')
    with pytest.raises(ValueError, match='Cannot publish this model:.*unresolved closed sales'):
        r.prepare('plan', search, review, expected_selection_id=allocation.selection_id(saved))
    assert not (tmp_path/'recommendation.json').exists()


def test_confirmation_tax_failure_is_checked_across_all_risk_cases(tmp_path, monkeypatch):
    _, saved, search, _, review, _ = prepared(tmp_path, monkeypatch)
    _, _, _, result, _ = native_search.completed(search)
    result['confirmation_sha256'] = 'f'*64
    prior = r.native_choice.load_run
    confirmation = {scale: tax_fixture(search/'confirmation'/f'risk-{scale}', arms=('hold', 'higher'))
                    for scale in (.5, 1., 2.)}
    change_tax(confirmation[2.], lambda rows: rows[0]['canadian_finalization'].update(open_sale_windows=1), arm='hold')
    loaded = []
    def load(path):
        loaded.append(path)
        return next((case for case in confirmation.values() if case[0] == path), prior(path))
    monkeypatch.setattr(r.native_choice, 'load_run', load)
    with pytest.raises(ValueError, match='Cannot publish this model:.*remain open'):
        r.prepare('plan', search, review, expected_selection_id=allocation.selection_id(saved))
    assert all(case[0] in loaded for case in confirmation.values())
    assert not (tmp_path/'recommendation.json').exists()


def test_published_receipt_retains_tax_evidence_and_revokes_if_it_changes(tmp_path, monkeypatch):
    context, saved, search, _, _, record = prepared(tmp_path, monkeypatch)
    evidence = record['execution_tax_evidence']
    assert not evidence['blockers'] and evidence['certifies_tax_scope'] is False
    assert all(record['source_files'][p] == value for p,value in evidence['files_sha256'].items())
    r.publish('plan', record)
    change_tax(r.native_choice.load_run(search/'scout'), lambda rows: rows.pop(), arm='higher', rebind=False)
    assert r.current('plan', context, saved) is None


def test_unresolved_inheritance_prevents_atomic_recommendation_publication(tmp_path, monkeypatch):
    _, saved, search, _, review, _ = prepared(tmp_path, monkeypatch)
    change_tax(r.native_choice.load_run(search/'scout'),
        lambda rows: rows[0].update(unresolved_inherited_losses=[inherited_loss()]), arm='hold')
    with pytest.raises(ValueError, match='Cannot publish this model:.*after inheritance'):
        r.prepare('plan', search, review, expected_selection_id=allocation.selection_id(saved))
    assert not (tmp_path/'recommendation.json').exists()


def test_selection_race_and_changed_broker_orders_cannot_publish(tmp_path, monkeypatch):
    c,saved,search,_,review,record=prepared(tmp_path,monkeypatch)
    bad=deepcopy(review);bad['candidate']['fees_usd']=10
    with pytest.raises(ValueError,match='Broker review'):
        r.prepare('plan',search,bad,expected_selection_id=allocation.selection_id(saved))
    allocation.atomic(tmp_path/'selection.json',dict(saved,version=2,generation=2))
    with pytest.raises(ValueError,match='changed during search'):
        r.publish('plan',record)
    assert not (tmp_path/'recommendation.json').exists()


@pytest.mark.parametrize('previous_publication', [False, True])
@pytest.mark.parametrize('changed', ['finplan', 'optional-template.yaml'])
def test_sources_changing_while_waiting_for_publication_lock_do_not_switch_pointer(
        tmp_path, monkeypatch, previous_publication, changed):
    _, _, search, _, _, record = prepared(tmp_path, monkeypatch, accounting='prepared')
    pointer = tmp_path/'recommendation.json'
    if previous_publication:
        r.publish('plan', record)
    original = pointer.read_bytes() if pointer.exists() else None
    acquire = r.selection_lock

    @contextmanager
    def change_while_waiting(plan):
        with acquire(plan) as directory:
            path = search/'finplan' if changed == 'finplan' else tmp_path/changed
            path.write_text('changed after the complete pre-publication review')
            yield directory

    monkeypatch.setattr(r, 'selection_lock', change_while_waiting)
    with pytest.raises(ValueError):
        r.publish('plan', record)
    assert (pointer.read_bytes() if pointer.exists() else None) == original


def test_publication_retains_actual_accounting_and_revokes_on_source_change(tmp_path, monkeypatch):
    context, saved, _, _, _, record = prepared(tmp_path, monkeypatch, accounting=True)
    source = record['opening_accounting']['a']
    assert record['source_files'][source['path']] == source['sha256']
    r.publish('plan', record)
    assert r.current('plan', context, saved) == record
    Path(source['path']).write_text('changed source evidence')
    assert r.current('plan', context, saved) is None
    # Historical reference observations retain their lineage, without authority.
    assert r.reference_lineage('plan')['execution_authority'] is False


@pytest.mark.parametrize('changed', ['original-accounting.json', 'optional-template.yaml'])
def test_publication_revokes_on_original_dependency_changes_without_changing_derived_bytes(tmp_path, monkeypatch, changed):
    context, saved, _, _, _, record = prepared(tmp_path, monkeypatch, accounting='prepared')
    source = record['opening_accounting']['a']
    parent = tmp_path/'original-accounting.json'
    assert record['source_files'][str(parent.resolve())] == sha(parent)
    assert record['source_files'][source['preparation']['path']] == source['preparation']['sha256']
    r.publish('plan', record)
    assert r.current('plan', context, saved) == record
    path = tmp_path/changed
    path.write_bytes((path.read_bytes() if path.exists() else b'')+b'\n')
    assert sha(source['path']) == source['sha256']
    assert r.current('plan', context, saved) is None


@pytest.mark.parametrize('compute', [False, True])
def test_check_binds_current_publication_and_rechecks_it_after_calculation(tmp_path, monkeypatch, compute):
    _, saved, _, _, _, record = prepared(tmp_path, monkeypatch)
    r.publish('plan', record)
    request = dict(action='preview', context_id='context', selected=['a'], chain=[],
                   recommendation_id=record['content_sha256'])
    calls = []
    request['compute'] = compute
    def preview(plan, context, payload, *, recommendation, allow_compute):
        assert allow_compute is compute
        calls.append((payload,recommendation))
        return dict(kind='conditional_check', recommendation_id=recommendation['content_sha256'])
    monkeypatch.setattr(allocation,'run_preview',preview)
    result = allocation.execute('plan', request)
    assert result['recommendation_id'] == record['content_sha256']
    assert calls == [(dict(selected=['a'],chain=[]),record)]
    with pytest.raises(ValueError,match='shared recommendation changed'):
        allocation.execute('plan',dict(request,recommendation_id=None))
    assert len(calls) == 1
    def stale(*args, **kwargs):
        allocation.atomic(tmp_path/'selection.json',dict(saved,generation=2,version=2))
        return result
    monkeypatch.setattr(allocation,'run_preview',stale)
    with pytest.raises(ValueError,match='changed during Check'):
        allocation.execute('plan',request)



def test_check_reloads_household_context_after_calculation(tmp_path, monkeypatch):
    context, saved, _, _, _, record = prepared(tmp_path, monkeypatch)
    r.publish('plan', record)
    request = dict(action='preview', context_id=context['id'], selected=['a'], chain=[],
                   recommendation_id=record['content_sha256'])
    observed = [context]
    monkeypatch.setattr(allocation, 'context', lambda *args: observed[0])

    def preview(*args, **kwargs):
        # A refreshed household context revokes every surface even when the
        # saved selection and previously bound source files remain unchanged.
        observed[0] = dict(context, id='refreshed-household')
        return dict(kind='conditional_check', recommendation_id=record['content_sha256'])

    monkeypatch.setattr(allocation, 'run_preview', preview)
    with pytest.raises(ValueError, match='changed during Check'):
        allocation.execute('plan', request)
    assert r.current('plan', observed[0], saved) is None


def test_changed_continuation_cannot_be_published_with_same_opening_target(tmp_path,monkeypatch):
    _,saved,search,_,review,_=prepared(tmp_path,monkeypatch)
    monkeypatch.setattr(allocation,'declared_native_policy',lambda *args,**kwargs: dict(policy={'status':'complete'},
        exports=[dict(policies=[dict(life='a',params={'share':.6})])]))
    with pytest.raises(ValueError,match='continuation differs'):
        r.prepare('plan',search,review,expected_selection_id=allocation.selection_id(saved))


def test_old_search_cannot_be_rebound_to_a_later_identical_selection(tmp_path,monkeypatch):
    _,saved,search,_,review,_=prepared(tmp_path,monkeypatch)
    later=dict(saved,generation=3,version=3)
    allocation.atomic(tmp_path/'selection.json',later)
    with pytest.raises(ValueError,match='changed during search'):
        r.prepare('plan',search,review,expected_selection_id=allocation.selection_id(later))


def test_changed_artifact_revokes_all_consumers(tmp_path,monkeypatch):
    context,saved,_,_,review,record=prepared(tmp_path,monkeypatch)
    r.publish('plan',record)
    from pathlib import Path
    Path(review['artifact']['path']).write_text('{}')
    assert r.current('plan',context,saved) is None
    assert 'recommendation_id' not in allocation.active_target('plan')


def test_reload_preserves_joint_target_but_leaving_and_returning_revokes_it(tmp_path,monkeypatch):
    _,saved,_,_,_,record=prepared(tmp_path,monkeypatch)
    r.publish('plan',record)
    request=dict(action='target',context_id='context',selected=['a'],selection_version=2)
    reloaded=allocation.execute('plan',request)
    assert reloaded['household_stock_percent']==80
    assert reloaded['selection_id']==allocation.selection_id(saved)
    assert reloaded['recommendation_id']==record['content_sha256']
    allocation.execute('plan',dict(request,selected=['a','b'],selection_version=3))
    returned=allocation.execute('plan',dict(request,selection_version=4))
    assert returned['kind']=='native_recommendation_pending'
    assert 'household_stock_percent' not in returned
    assert returned['selection_id']!=reloaded['selection_id']
    assert 'recommendation_id' not in returned
    with pytest.raises(ValueError,match='newer'):
        allocation.execute('plan',dict(request,selection_version=3))


def test_unsupported_native_accounting_or_missing_capabilities_blocks_before_pointer(tmp_path,monkeypatch):
    _,saved,search,validation,review,_=prepared(tmp_path,monkeypatch)
    for capabilities in ({}, {'tax_reference_validated':False},
                         {'tax_reference_validated':True,'limitations':['unmodeled actual fund']}):
        validation.write_text(json.dumps({'provenance':{'binding':{'investment_accounting':capabilities}}})+'\n')
        with pytest.raises(ValueError,match='Cannot publish this model'):
            r.prepare('plan',search,review,expected_selection_id=allocation.selection_id(saved))
    assert r.accounting_blockers({})
    assert not (tmp_path/'recommendation.json').exists()


def test_missing_captured_reference_blocks_publication(tmp_path, monkeypatch):
    _,saved,search,_,review,_=prepared(tmp_path,monkeypatch)
    def missing(*args, **kwargs):
        assert kwargs['require_reference'] is True
        raise ValueError('Captured native reference observations are missing')
    monkeypatch.setattr(r.native_plan,'from_case',missing)
    with pytest.raises(ValueError,match='reference observations are missing'):
        r.prepare('plan',search,review,expected_selection_id=allocation.selection_id(saved))
    assert not (tmp_path/'recommendation.json').exists()


def test_reference_survives_refresh_selection_and_cache_deletion_without_order_authority(tmp_path, monkeypatch):
    context,saved,search,_,_,record=prepared(tmp_path,monkeypatch)
    r.publish('plan',record)
    original=r.reference_lineage('plan')
    assert original['references']==record['accounted_references']
    assert original['publication_id']==record['content_sha256']
    assert original['recommendation_eligible'] is False
    assert original['execution_authority'] is False
    assert original['refresh_admitted'] is False
    assert 'candidate' not in original and 'opening_request' not in original
    refreshed=dict(context,id='new-holdings-context')
    assert r.current('plan',refreshed,saved) is None
    assert r.reference_lineage('plan')==original
    changed_selection=dict(saved,selected=['b'],generation=2)
    assert r.current('plan',context,changed_selection) is None
    assert r.reference_lineage('plan')['selected']==['a']
    descriptor=record['policy_projection']['out']['a']['evidence']['accounted_reference']
    Path(descriptor['path']).unlink()
    (search/'finplan').write_text('new engine')
    assert r.current('plan',context,saved) is None
    assert r.reference_lineage('plan')==original


def test_new_publication_moves_reference_and_recommendation_together(tmp_path, monkeypatch):
    context,saved,search,_,review,record=prepared(tmp_path,monkeypatch)
    r.publish('plan',record)
    old_path=tmp_path/'recommendations'/f"{record['content_sha256']}.json"
    old_bytes=old_path.read_bytes()
    # A new independently validated native outcome is represented by the mock;
    # production prepare still re-audits the completed search and broker review.
    original_completed=native_search.completed
    def new_completed(directory):
        root,design,inputs,result,cases=original_completed(directory)
        return root,design,inputs,dict(result,content_sha256='new-result'),cases
    monkeypatch.setattr(native_search,'completed',new_completed)
    newer=r.prepare('plan',search,review,expected_selection_id=allocation.selection_id(saved))
    r.publish('plan',newer)
    assert r.current('plan',context,saved)['content_sha256']==newer['content_sha256']
    assert r.reference_lineage('plan')['publication_id']==newer['content_sha256']
    assert newer['content_sha256']!=record['content_sha256']
    assert old_path.read_bytes()==old_bytes


@pytest.mark.parametrize('change', ['bytes','policy','descriptor'])
def test_changed_embedded_reference_is_not_a_valid_lineage(tmp_path,monkeypatch,change):
    context,saved,_,_,_,record=prepared(tmp_path,monkeypatch)
    r.publish('plan',record)
    changed=deepcopy(record)
    if change=='bytes':
        changed['accounted_references']['a']['observations_json']+=' '
    elif change=='policy':
        changed['native_policies']['a']['share']=.6
    else:
        changed['policy_projection']['out']['a']['evidence']['accounted_reference']['months']=2
    # Even a newly sealed malformed transport must fail its native evidence
    # consistency checks, not merely depend on detecting an edited outer hash.
    changed=r.seal(changed)
    path=tmp_path/'recommendations'/f"{changed['content_sha256']}.json"
    allocation.atomic(path,changed)
    allocation.atomic(tmp_path/'recommendation.json',dict(receipt=path.name))
    assert r.reference_lineage('plan') is None
    assert r.current('plan',context,saved) is None


def test_native_publication_does_not_reselect_using_preview_bands(tmp_path, monkeypatch):
    context,saved,search,_,review,record=prepared(tmp_path,monkeypatch)
    # Retained preview evidence has no production reader and cannot vote.
    legacy, _ = fixture()
    legacy['results']['root']['']['80']['a']['goal'] = 0
    allocation.atomic(context['directory']/'forks.json', legacy)
    # Retain the real declared schedule in the mock export, without invoking
    # the old chooser which the publication is specifically replacing.
    monkeypatch.setattr(allocation,'declared_native_policy',lambda *args,**kwargs: dict(
        policy=record['policy'],exports=[dict(policies=[dict(life='a',params={'share':.8})])]))
    current=r.prepare('plan',search,review,expected_selection_id=allocation.selection_id(saved))
    assert current['target']==record['target']
    assert current['policy_projection']==record['policy_projection']
    choices=current['target']['acceptable_allocations']
    assert choices['selection_rule']=='native_household_resource_comparison'
    assert 'tolerance' not in choices and 'root_evidence' not in choices['candidates'][0]
