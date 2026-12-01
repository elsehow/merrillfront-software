from copy import deepcopy
import pytest

from tools.trades import allocation, joint


def fixture():
    handoffs = {}
    for root, share in [('60', .6), ('80', .8)]:
        policy = dict(schema_version=1, context_id='context', root_label=root,
            selected=['a', 'b'], chains={life: [dict(life=life, until_year=2027, held_stock=share)]
                                      for life in ['a', 'b']}, status='complete', missing=[])
        policy['policy_id'] = allocation.digest(policy)
        exports = []
        for life in ['a', 'b']:
            source = dict(path=f'{life}.yaml', fingerprint=life*64)
            params = dict(schema_version=1, own_source=source, own=dict(income=[1 if life == 'a' else 2]),
                          shared=[dict(until_month=12, held_stock=share)])
            native = dict(life=life, plan=source['path'], plan_fingerprint=source['fingerprint'],
                          strategy='conditional-plan', params=params)
            exports.append(dict(schema_version=1, kind='conditional_native_policy_inputs',
                as_of='2026-10-07', bundle_sha256='bundle', policies=[native], recommendation_eligible=False))
        handoff = dict(schema_version=1, kind='selected_native_policy_inputs', context_id='context',
                       policy=policy, exports=exports, recommendation_eligible=False)
        handoff['handoff_id'] = allocation.digest(handoff)
        handoffs[root] = handoff
    request = dict(as_of='2026-10-07', account='broker', source_revision='context', lots=[dict(symbol='TEST', basis_usd=100)],
        candidates=[dict(id='baseline', sales=[], buys=[], fees_usd=0),
                    dict(id='alternate', sales=[dict(lot=0, fraction=.5)], buys=[], fees_usd=1)])
    roots = dict(hold='60', baseline='60', alternate='80')
    return handoffs, request, roots


def context():
    return dict(id='context', snapshot=dict(book_sha256='book', as_of='2026-10-07', valuation=dict(account='broker')))


def reseal(h):
    p = h['policy']; p.pop('policy_id', None); p['policy_id'] = allocation.digest(p)
    h.pop('handoff_id', None); h['handoff_id'] = allocation.digest(h)


def test_each_selected_life_gets_same_exact_baskets_and_its_own_conditional_policies():
    handoffs, request, roots = fixture()
    result = joint.bind(handoffs, request, roots, 'baseline')
    assert result['selected'] == ['a', 'b']
    assert result['personal_life_probabilities'] is None
    assert not result['recommendation_eligible'] and not result['execution_authority']
    assert result['request'] == request
    assert result['policy_roots'] == {root:h['policy'] for root,h in handoffs.items()}
    for life, job in zip(result['selected'], result['jobs']):
        assert job['life'] == life and job['plan'] == f'{life}.yaml'
        assert 'seeds' not in job['trial']  # Binding does not allocate/sample futures.
        arms = job['conditional_policies']['policies']
        assert [x['id'] for x in arms] == ['hold', 'baseline', 'alternate']
        assert [x['params']['shared'][0]['held_stock'] for x in arms] == [.6, .6, .8]
        assert all(x['params']['own_source']['path'] == job['plan'] for x in arms)
        assert arms[0]['params'] == job['trial']['params']
    assert result['jobs'][0]['trial']['params']['own'] != result['jobs'][1]['trial']['params']['own']
    with pytest.raises(ValueError, match='current Plan/broker context'):
        joint.bind(handoffs, dict(request, source_revision='old'), roots, 'baseline')
    request['candidates'][0]['fees_usd'] = 5
    assert result['request']['candidates'][0]['fees_usd'] == 0
    assert joint.bind(handoffs, request, roots, 'baseline')['inputs_id'] != result['inputs_id']


@pytest.mark.parametrize('mutation', [
    lambda h: h['80'].update(context_id='other'),
    lambda h: h['80']['policy'].update(status='continuation_not_evaluated'),
    lambda h: h['80']['policy'].update(root_label='60'),
    lambda h: h['80']['policy'].update(selected=['b']),
    lambda h: h['80']['exports'][0].update(bundle_sha256='other'),
    lambda h: h['80']['exports'][0].update(as_of='2026-10-06'),
    lambda h: h['80']['exports'].pop(),
    lambda h: h['80']['exports'][0]['policies'][0].update(plan='different-life.yaml'),
    lambda h: h['80']['exports'][0]['policies'][0]['params']['own_source'].update(fingerprint='changed'),
])
def test_mismatched_selected_life_context_cannot_be_joined(mutation):
    handoffs, request, roots = fixture()
    mutation(handoffs)
    reseal(handoffs['80'])  # Even coherent hashes cannot bypass semantic checks.
    with pytest.raises(ValueError): joint.bind(handoffs, request, roots, 'baseline')


def test_exact_membership_no_cash_probes_and_no_changed_handoff():
    handoffs, request, roots = fixture()
    for assignments in [dict(roots, extra='60'), dict(roots, hold='80'), {'hold': '60'}]:
        with pytest.raises(ValueError): joint.bind(handoffs, request, assignments, 'baseline')
    with pytest.raises(ValueError): joint.bind({'60': handoffs['60']}, request, roots, 'baseline')
    request['candidates'][1]['cash_topup_usd'] = 100
    with pytest.raises(ValueError): joint.bind(handoffs, request, roots, 'baseline')
    request['candidates'][1].pop('cash_topup_usd')
    handoffs['80']['exports'][0]['policies'][0]['params']['own']['income'] = [99]
    with pytest.raises(ValueError, match='Changed'): joint.bind(handoffs, request, roots, 'baseline')


def test_preparation_reads_complete_exports_and_checks_context_again(monkeypatch):
    handoffs, request, roots = fixture()
    calls = []
    def export(plan, context, policy):
        calls.append((policy['selected'], policy['root_label']))
        assert policy == handoffs[policy['root_label']]['policy']
        return deepcopy(handoffs[policy['root_label']])
    saved = dict(context_id='context', selected=['a', 'b'], acceptable_allocations=dict(
        candidates=[dict(label=root, policy=h['policy']) for root,h in handoffs.items()]))
    monkeypatch.setattr(allocation, 'active_target', lambda *args: saved)
    monkeypatch.setattr(allocation, 'declared_native_policy', export)
    monkeypatch.setattr(allocation, 'context', lambda _: context())
    with pytest.raises(ValueError, match='brokerage snapshot'):
        joint.prepare('plan', context(), ['a', 'b'], request, roots, 'baseline', 'old-book')
    assert not calls
    result = joint.prepare('plan', context(), ['a', 'b'], request, roots, 'baseline', 'book')
    assert calls == [(['a', 'b'], '60'), (['a', 'b'], '80')]
    assert len(result['jobs']) == 2
    assert result['broker_book_sha256'] == 'book'
    assert result['inputs_id'] == allocation.digest({k: v for k, v in result.items() if k != 'inputs_id'})
    with pytest.raises(ValueError, match='personal lives'):
        joint.prepare('plan', context(), ['a'], request, roots, 'baseline', 'book')
    monkeypatch.setattr(allocation, 'context', lambda _: dict(id='changed'))
    with pytest.raises(ValueError, match='changed during'):
        joint.prepare('plan', context(), ['a', 'b'], request, roots, 'baseline', 'book')


def test_existing_coordinator_exposes_preparation_only_and_rejects_stale_context(monkeypatch):
    _, request, roots = fixture()
    monkeypatch.setattr(allocation, 'context', lambda _: context())
    calls = []
    def prepare(*args):
        calls.append(args)
        return dict(kind='selected_life_joint_inputs', recommendation_eligible=False)
    monkeypatch.setattr(joint, 'prepare', prepare)
    command = dict(action='joint-inputs', context_id='context', selected=['a', 'b'],
                   opening_request=request, arm_roots=roots, reference='baseline', book_sha256='book')
    result = allocation.execute('plan', command)
    assert not result['recommendation_eligible']
    assert calls == [('plan', context(), ['a', 'b'], request, roots, 'baseline', 'book')]
    with pytest.raises(ValueError, match='stale'):
        allocation.execute('plan', dict(command, context_id='old'))
    assert len(calls) == 1
    # The real backend launches allocation.py by path, without a package context.
    import runpy
    script = runpy.run_path(str(allocation.ROOT/'tools/trades/allocation.py'))
    execute = script['execute']
    execute.__globals__['context'] = lambda _: context()
    assert execute('plan', command)['recommendation_eligible'] is False
    assert len(calls) == 2


def test_proposal_handoff_checks_targets_and_selection_before_native_preparation(monkeypatch):
    handoffs, request, roots = fixture()
    receipt = dict(context_id='context', allocation_id='allocation', selection_id='selection', selected=['a', 'b'],
                   household_stock_percent=60, acceptable_allocations=dict(candidates=[]))
    for label, share in [('60', .6), ('80', .8)]:
        receipt['acceptable_allocations']['candidates'].append(dict(label=label,
            household_stock_percent=share*100, feasible=True, policy=deepcopy(handoffs[label]['policy']),
            target=dict(weights=dict(US=share, Bonds=1-share))))
    proposals = dict(schema_version=1, kind='joint_broker_proposals', context_id='context',
        allocation_id='allocation', selection_id='selection', selected=['a', 'b'], recommendation_eligible=False,
        execution_authority=False, opening_request=request, arm_roots=roots, reference='baseline',
        broker_book_sha256='book', families={c['label']: dict(target_weights=c['target']['weights'])
            for c in receipt['acceptable_allocations']['candidates']})
    proposals['proposal_id'] = allocation.digest(proposals)
    monkeypatch.setattr(allocation, 'active_target', lambda *args: receipt)
    def export(plan, context, policy):
        assert policy == handoffs[policy['root_label']]['policy']
        return deepcopy(handoffs[policy['root_label']])
    monkeypatch.setattr(allocation, 'declared_native_policy', export)
    monkeypatch.setattr(allocation, 'context', lambda _: context())
    result = joint.prepare_proposals('plan', context(), receipt, proposals)
    assert result['broker_proposals'] == proposals and len(result['jobs']) == 2
    assert not result['recommendation_eligible']
    # Equal opening percentages do not authorize replacing the reference's
    # future policy. This check precedes native export/broker evaluation.
    same_share = deepcopy(receipt)
    same_share['reference_root'] = '60'
    same_share['acceptable_allocations']['candidates'][1]['household_stock_percent'] = 60
    swapped = deepcopy(proposals)
    swapped['reference'] = 'alternate'
    swapped['arm_roots']['hold'] = '80'
    swapped.pop('proposal_id')
    swapped['proposal_id'] = allocation.digest(swapped)
    with pytest.raises(ValueError, match='different reference'):
        joint.prepare_proposals('plan', context(), same_share, swapped)
    for mutate in [lambda p: p.update(selected=['a']),
                   lambda p: p['families']['80']['target_weights'].update(US=.9),
                   lambda p: p['arm_roots'].update(baseline='80', hold='80'),
                   lambda p: p['families'].update(unknown={})]:
        changed = deepcopy(proposals)
        mutate(changed)
        changed.pop('proposal_id')
        changed['proposal_id'] = allocation.digest(changed)
        with pytest.raises(ValueError):
            joint.prepare_proposals('plan', context(), receipt, changed)
    monkeypatch.setattr(allocation, 'active_target', lambda *args: dict(receipt, allocation_id='changed'))
    with pytest.raises(ValueError, match='selection changed'):
        joint.prepare_proposals('plan', context(), receipt, proposals)


def test_declared_search_preparation_needs_no_preview_outcome_tables(monkeypatch):
    from tools.trades.test_allocation import fixture as plan_fixture, declared_policy
    study, _ = plan_fixture()
    study.update(bundle_sha256='bundle', relative_risk_aversion=allocation.tpaw_preview.risk_aversion())
    # Construct declarations, then remove all preview decision evidence. The
    # actual declared-policy exporter must validate topology and send these
    # exact chains to native export, without re-running the old selection rule.
    study['results']['root']['']['60']['b']['goal'] = 100
    policies = {root: declared_policy(study, ['a','b'], root) for root in ('60','80')}
    del study['results']
    del study['tolerance']
    del study['paths_per_case']
    handoffs, request, roots = fixture()
    calls = []
    def native_export(plan, context, command):
        life = command['selected'][0]
        root = next(root for root,p in policies.items() if p['chains'][life] == command['chain'])
        calls.append((life, root))
        return deepcopy(next(e for e in handoffs[root]['exports'] if e['policies'][0]['life'] == life))
    monkeypatch.setattr(allocation, 'load_policy_inputs', lambda _: study)
    monkeypatch.setattr(allocation, 'run_preview', native_export)
    monkeypatch.setattr(allocation, 'context', lambda _: context())
    result = joint.prepare('plan', context(), ['a','b'], request, roots, 'baseline', 'book', policies=policies)
    assert result['policy_roots'] == policies
    assert calls == [('a','60'), ('b','60'), ('a','80'), ('b','80')]
    for change in ({'60':policies['60']}, {**policies, 'extra':policies['60']},
                   {**policies, '80':dict(policies['80'], selected=['a'])}):
        with pytest.raises(ValueError, match='exactly the requested'):
            joint.prepare('plan', context(), ['a','b'], request, roots, 'baseline', 'book', policies=change)
    assert len(calls) == 4


def test_export_cannot_substitute_another_declared_continuation(monkeypatch):
    handoffs, request, roots = fixture()
    policies = {root:deepcopy(h['policy']) for root,h in handoffs.items()}
    def substituted(plan, context, policy):
        result = deepcopy(handoffs[policy['root_label']])
        result['policy']['chains']['a'][0]['held_stock'] = .7
        reseal(result)
        return result
    monkeypatch.setattr(allocation, 'declared_native_policy', substituted)
    with pytest.raises(ValueError, match='changed the declared continuation'):
        joint.prepare('plan', context(), ['a','b'], request, roots, 'baseline', 'book', policies=policies)
