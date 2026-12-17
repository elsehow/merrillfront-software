import copy
import json
from pathlib import Path
import pytest
from tools.trades import allocation as a


def configure_runtime(tmp_path, monkeypatch):
    (tmp_path/'bin').mkdir()
    (tmp_path/'bin/finplan').write_text('synthetic executable identity')
    monkeypatch.setenv('MERRILLFRONT_BIN_DIR', str(tmp_path/'bin'))
    for key in ('MERRILLFRONT_POLICY_SPACE', 'MERRILLFRONT_LIFE_MODEL', 'MERRILLFRONT_PLANNING_RECIPE', 'MERRILLFRONT_DESCENDANT_TEMPLATE'):
        path=tmp_path/key;path.write_text('{}')
        monkeypatch.setenv(key,str(path))


def fixture():
    accounts=[dict(name='IBKR',balance_usd=1000,equity_usd=600,bond_usd=300,cash_usd=100),
        dict(name='Roth',balance_usd=500,equity_usd=400,bond_usd=100,cash_usd=0),
        dict(name='Other',balance_usd=200,equity_usd=100,bond_usd=0,cash_usd=100)]
    plan=dict(context_id='context',accounts=accounts,portfolio=dict(total_wealth_usd=1700,current_equity_usd=1100,reserved_equity_usd=400,liquid_wealth_usd=1100),
        forks={'root':{'lives':['a','b'],'parent':None,'source':'a','year':2027}},shares={'60':60.,'80':80.},current_stock_percent=60.,
        tolerance=dict(ess=.5,goal=.5,ess_standard_errors=2),paths_per_case=1000,
        results={'root':{'':{'60':{'a':dict(ess=0,goal=100),'b':dict(ess=0,goal=90)},'80':{'a':dict(ess=0,goal=100),'b':dict(ess=0,goal=100)}}}})
    snapshot=dict(valuation=dict(account='IBKR',equity_usd=600,bond_usd=300,cash_usd=100),cash_minimum_usd=100,equity_weights=dict(US=.6,Developed_Intl=.3,Emerging=.1))
    return plan,snapshot



def catalogue():
    study, snapshot = fixture()
    for key in ('results', 'tolerance', 'paths_per_case'):
        study.pop(key)
    study.update(kind='conditional_fork_inputs', schema_version=1,
                 worlds_generated=0, recommendation_eligible=False,
                 lives={life: {} for life in study['forks']['root']['lives']})
    return study, snapshot


def declared_policy(study, selected, label):
    """Synthetic schedule with short labels for transport/publication fixtures."""
    choices={fork:label for fork,spec in study['forks'].items()
             if set(spec['lives']) & set(selected)}
    policy=a.policy_from_choices(study,selected,choices)
    policy['root_label']=label
    policy['policy_id']=a.digest({k:v for k,v in policy.items() if k!='policy_id'})
    return policy


def test_shared_target_excludes_retirement_and_tax_reserve_and_keeps_cash():
    p,s=fixture();t=a.target_at_share(p,['a'],s,60)
    assert t['stock']==560 and t['bond']==340 and t['cash']==100
    assert t['stock']+100==.6*1100
    assert sum(t['weights'].values())==pytest.approx(.9)  # cash is separate, not counted again as bonds
    assert a.target_at_share(p,['a','b'],s,80)['stock']==780
    s['cash_minimum_usd']=20
    assert a.target_at_share(p,['a'],s,60)['bond']==420


def test_search_neighborhood_keeps_incumbent_but_does_not_filter_by_preview_bands(tmp_path, monkeypatch):
    from tools.trades import recommendation
    study, snapshot = fixture()
    study['forks']['later'] = dict(parent='root', lives=['a'], source='a', year=2030)
    reference = a.policy_from_choices(study, ['a'], dict(root='60', later='60'))
    active = dict(context_id='context', selected=['a'], selection_id='selection',
        allocation_id='published-allocation', conditional_policy=reference)
    monkeypatch.setattr(a, 'context', lambda *args: dict(id='context', snapshot=snapshot))
    monkeypatch.setattr(a, 'ensure_policy_inputs', lambda *args: study)
    monkeypatch.setattr(a, 'active_target', lambda *args: copy.deepcopy(active))
    saved = dict(context_id='context', selected=['a'], generation=0)
    monkeypatch.setattr(a, 'load_selection', lambda *args: copy.deepcopy(saved))
    monkeypatch.setattr(recommendation, 'current', lambda *args:
        dict(target=active, policy=reference))
    for key in ('results', 'tolerance', 'paths_per_case'):
        study.pop(key)
    result = a.proposal_target('plan', mode='policy_neighborhood')
    assert result['reference_root'] == reference['root_label']
    assert result['policy_search']['global_optimum_claim'] is False
    assert result['acceptable_allocations']['status'] == 'unevaluated_policy_neighborhood'
    assert len(result['acceptable_allocations']['candidates']) == 3
    assert sorted(c['household_stock_percent'] for c in result['acceptable_allocations']['candidates']) == [60,60,80]
    assert a.proposal_target('plan') == active  # Search cannot replace the published target.
    saved['generation'] += 1
    assert a.proposal_target('plan', mode='policy_neighborhood')['allocation_id'] != result['allocation_id']
    with pytest.raises(ValueError, match='Unsupported'):
        a.proposal_target('plan', mode='unbounded')


def test_first_native_search_uses_holdings_without_preview_scores_or_target(tmp_path, monkeypatch):
    from tools.trades import recommendation
    study, snapshot = fixture()
    current = 100 * 700 / 1100
    study.update(current_stock_percent=current, shares={'now':current, '80':80.})
    study['forks']['later'] = dict(parent='root', lives=['a'], source='a', year=2030)
    for key in ('results', 'tolerance', 'paths_per_case'):
        study.pop(key)
    context = dict(id='context', snapshot=snapshot)
    monkeypatch.setattr(a, 'context', lambda *args: context)
    monkeypatch.setattr(a, 'root', lambda *args: tmp_path)
    monkeypatch.setattr(a, 'ensure_policy_inputs', lambda *args: study)
    monkeypatch.setattr(recommendation, 'current', lambda *args: None)
    def legacy(*args):
        raise AssertionError('Native preparation must not resolve a preview target')
    monkeypatch.setattr(a, 'active_target', legacy)
    saved = dict(context_id='context', selected=['a'], generation=0)
    a.atomic(tmp_path/'selection.json', saved)
    before = (tmp_path/'selection.json').read_bytes()
    result = a.proposal_target('plan', mode='policy_neighborhood')
    candidates = result['acceptable_allocations']['candidates']
    reference = next(c['policy'] for c in candidates if c['label'] == result['reference_root'])
    assert [segment['held_stock'] for segment in reference['chains']['a']] == [current/100]*2
    assert sorted(c['household_stock_percent'] for c in candidates) == [current,current,80]
    assert result['acceptable_allocations']['status'] == 'unevaluated_policy_neighborhood'
    assert (tmp_path/'selection.json').read_bytes() == before
    # No outcomes can move the seed or remove a challenger.
    study['results'] = {'root': {'': {'60': 'invalid', '80': 'invalid'}}}
    assert a.proposal_target('plan', mode='policy_neighborhood') == result
    a.atomic(tmp_path/'selection.json', dict(saved, context_id='old'))
    with pytest.raises(ValueError, match='stale'):
        a.proposal_target('plan', mode='policy_neighborhood')


def test_initial_native_seed_enforces_selection_grid_and_executable_account_limits():
    study, snapshot = fixture()
    current = 100 * 700 / 1100
    study.update(current_stock_percent=current, shares={'now':current, '80':80.})
    saved = dict(context_id='context', selected=['a'], generation=0)
    result = a.initial_search_reference(study, snapshot, saved)
    assert result['household_stock_percent'] == current
    assert result['delta'] == pytest.approx(0)
    assert result['acceptable_allocations']['status'] == 'unevaluated_reference'
    for selected in ([], ['missing'], ['a','a']):
        with pytest.raises(ValueError, match='Select'):
            a.initial_search_reference(study, snapshot, dict(saved, selected=selected))
    for invalid_current in (float('nan'), -1, 101):
        with pytest.raises(ValueError, match='finite percentages'):
            a.initial_search_reference(dict(study, current_stock_percent=invalid_current), snapshot, saved)
    study['current_stock_percent'] = 61.
    with pytest.raises(ValueError, match='current allocation exactly'):
        a.initial_search_reference(study, snapshot, saved)
    study['current_stock_percent'] = current
    changed = copy.deepcopy(study)
    changed['current_stock_percent'] = 80.
    with pytest.raises(ValueError, match='marked stock holdings'):
        a.initial_search_reference(changed, snapshot, saved)
    snapshot['cash_minimum_usd'] = 500
    with pytest.raises(ValueError, match='IBKR alone'):
        a.initial_search_reference(study, snapshot, saved)


def test_native_structure_prepares_without_preview_and_reuses_unchanged_context(tmp_path, monkeypatch):
    study, snapshot = fixture()
    for key in ('results', 'tolerance', 'paths_per_case'):
        study.pop(key)
    study.update(kind='conditional_fork_inputs', schema_version=1,
                 worlds_generated=0, recommendation_eligible=False)
    c = dict(id='context', snapshot=snapshot, directory=tmp_path/'context')
    calls = []
    def prepare(plan, context, request):
        calls.append((plan, context['id'], request))
        return copy.deepcopy(study)
    def forbidden(*args):
        raise AssertionError('Native preparation must not read preview outcomes')
    monkeypatch.setattr(a, 'run_preview', prepare)
    assert a.ensure_policy_inputs('plan', c) == study
    assert a.ensure_policy_inputs('plan', c) == study
    assert a.load_policy_inputs(c) == study
    assert calls == [('plan', 'context', dict(planning_inputs=True))]
    assert not (c['directory']/'forks.json').exists()
    changed = dict(c, id='changed', directory=tmp_path/'changed')
    study['context_id'] = 'changed'
    assert a.ensure_policy_inputs('plan', changed) == study
    assert len(calls) == 2


def test_page_load_without_native_configuration_never_starts_legacy_worlds(tmp_path, monkeypatch):
    monkeypatch.delenv('MERRILLFRONT_NATIVE_EVALUATION', raising=False)
    study, snapshot = fixture()
    for key in ('results', 'tolerance', 'paths_per_case'):
        study.pop(key)
    study.update(kind='conditional_fork_inputs', schema_version=1,
                 worlds_generated=0, recommendation_eligible=False,
                 lives={life: {} for life in study['forks']['root']['lives']})
    context = dict(id='context', snapshot=snapshot, directory=tmp_path/'context')
    monkeypatch.setattr(a, 'context', lambda *args: context)
    monkeypatch.setattr(a, 'root', lambda *args: tmp_path)
    calls = []
    def prepare(plan, c, request):
        assert request == {'planning_inputs': True}, 'A page read launched Monte Carlo'
        calls.append(request)
        return copy.deepcopy(study)
    monkeypatch.setattr(a, 'run_preview', prepare)
    assert a.execute('plan', {'action': 'forks'}) == study
    assert a.execute('plan', {'action': 'forks'}) == study
    target = a.execute('plan', dict(action='target', context_id='context', selected=['a'], selection_version=1))
    assert target['kind'] == 'native_recommendation_pending'
    assert target['selected'] == ['a'] and target['selection_id']
    assert target['recommendation_eligible'] is False
    assert 'allocation_id' not in target
    assert calls == [{'planning_inputs': True}]


def test_retained_legacy_study_cannot_become_the_production_plan(tmp_path, monkeypatch):
    monkeypatch.delenv('MERRILLFRONT_NATIVE_EVALUATION', raising=False)
    legacy, snapshot = fixture()
    native, _ = catalogue()
    context = dict(id='context', snapshot=snapshot, directory=tmp_path)
    monkeypatch.setattr(a, 'context', lambda *args: context)
    calls = []
    def prepare(plan, context, request):
        assert request == {'planning_inputs': True}
        calls.append(request)
        return native
    monkeypatch.setattr(a, 'run_preview', prepare)
    a.atomic(tmp_path/'forks.json', legacy)
    assert a.execute('plan', {'action': 'forks'}) == native
    assert calls == [{'planning_inputs': True}]
    assert json.loads((tmp_path/'forks.json').read_text()) == legacy


@pytest.mark.parametrize('change', [dict(context_id='stale'), dict(worlds_generated=1),
    dict(worlds_generated=False), dict(recommendation_eligible=True), dict(schema_version=2),
    dict(kind='conditional_fork_plan')])
def test_native_structure_rejects_invalid_preparation_and_cache(tmp_path, monkeypatch, change):
    study, snapshot = fixture()
    study.update(kind='conditional_fork_inputs', schema_version=1,
                 worlds_generated=0, recommendation_eligible=False)
    study.update(change)
    c = dict(id='context', snapshot=snapshot, directory=tmp_path)
    monkeypatch.setattr(a, 'run_preview', lambda *args: study)
    with pytest.raises(ValueError, match='stale or have unsupported authority'):
        a.ensure_policy_inputs('plan', c)
    path = tmp_path/'planning-inputs.json'
    assert not path.exists()
    a.atomic(path, study)
    with pytest.raises(ValueError, match='stale or have unsupported authority'):
        a.load_policy_inputs(c)


def test_mismatched_marks_empty_selection_and_unreachable_targets_block():
    p,s=fixture();s['valuation']['equity_usd']=601
    with pytest.raises(ValueError,match='valuations differ'): a.target_at_share(p,['a'],s,60)
    p,s=fixture()
    with pytest.raises(ValueError,match='Select'): a.target_at_share(p,[],s,60)
    p['portfolio']['liquid_wealth_usd']=99999
    with pytest.raises(ValueError,match='IBKR alone'): a.target_at_share(p,['a'],s,60)


def test_selected_receipt_is_rechecked_not_trusted(tmp_path,monkeypatch):
    p,s=catalogue();c=dict(id='context',snapshot=s,directory=tmp_path)
    monkeypatch.setattr(a,'context',lambda *args:c)
    monkeypatch.setattr(a,'root',lambda *args:tmp_path)
    a.atomic(tmp_path/'planning-inputs.json',p)
    a.atomic(tmp_path/'selection.json',dict(context_id='old',selected=['a']))
    with pytest.raises(ValueError,match='stale'):a.active_target('plan')
    a.atomic(tmp_path/'selection.json',dict(context_id='context',selected=['a']))
    first=a.active_target('plan')
    a.atomic(tmp_path/'selection.json',dict(context_id='context',selected=['a','b']))
    assert first['kind']=='native_recommendation_pending'
    assert a.active_target('plan')['selection_id']!=first['selection_id']
    assert 'allocation_id' not in first


def test_empty_selection_revokes_previous_target_and_late_selection_cannot_overwrite(tmp_path,monkeypatch):
    p,s=catalogue();c=dict(id='context',snapshot=s,directory=tmp_path)
    monkeypatch.setattr(a,'context',lambda *args:c);monkeypatch.setattr(a,'root',lambda *args:tmp_path)
    a.atomic(tmp_path/'planning-inputs.json',p)
    request=dict(action='target',context_id='context',selected=['a'],selection_version=2)
    a.execute('plan',request)
    with pytest.raises(ValueError,match='newer'):a.execute('plan',dict(request,selected=['b'],selection_version=1))
    with pytest.raises(ValueError,match='newer'):a.execute('plan',dict(request,selected=['b'],selection_version=2))
    a.execute('plan',request)  # An identical retry is idempotent.
    a.execute('plan',dict(request,selected=[],selection_version=3))
    target=a.active_target('plan')
    assert target['selected']==[] and target['reason']=='Select a life path in Plan'
    assert target['recommendation_eligible'] is False


def test_context_binds_engine_household_and_full_broker_book(tmp_path,monkeypatch):
    configure_runtime(tmp_path,monkeypatch)
    monkeypatch.setattr(a,'input_revision',lambda path:'inputs')
    monkeypatch.setattr(a.one_tool,'sha',lambda path:'engine')
    s=dict(source_inputs_sha256='inputs',book_sha256='book',as_of='2026-10-06')
    first=a.context(tmp_path/'plan',s)['id']
    monkeypatch.setattr(a,'__file__',str(a.ROOT/'tools/runs/../trades/allocation.py'))
    assert a.context(tmp_path/'plan',s)['id']==first
    assert a.context(tmp_path/'plan',dict(s,book_sha256='newbook'))['id']!=first
    monkeypatch.setattr(a.one_tool,'sha',lambda path:'newengine')
    assert a.context(tmp_path/'plan',s)['id']!=first
    with pytest.raises(ValueError,match='different household'):a.context(tmp_path/'plan',dict(s,source_inputs_sha256='old'))


def test_context_binds_native_settings_and_external_model_files(tmp_path,monkeypatch):
    configure_runtime(tmp_path,monkeypatch)
    monkeypatch.setattr(a,'input_revision',lambda path:'inputs')
    risk=tmp_path/'risk.json'; risk.write_text('first')
    config=tmp_path/'native.json'
    config.write_text(json.dumps(dict(settings=dict(lifecycle_template=None,security_risk=str(risk)))))
    def hashed(path):
        return path.read_text() if path in (config,risk) else 'code'
    monkeypatch.setattr(a.one_tool,'sha',hashed)
    snapshot=dict(source_inputs_sha256='inputs')
    prior=a.context(tmp_path/'plan',snapshot)['id']
    monkeypatch.setenv('MERRILLFRONT_NATIVE_EVALUATION',str(config))
    enabled=a.context(tmp_path/'plan',snapshot)['id']
    assert enabled != prior
    risk.write_text('second')
    assert a.context(tmp_path/'plan',snapshot)['id'] != enabled


def test_context_binds_dated_manifest_and_every_native_dependency(tmp_path,monkeypatch):
    configure_runtime(tmp_path,monkeypatch)
    from tools.trades import native_market
    from tools.trades.test_native_market import fixture
    receipt=fixture(tmp_path)
    config=tmp_path/'native.json'
    config.write_text(json.dumps(dict(settings=dict(lifecycle_template=None,security_risk=None,
        market_inputs=receipt['manifest']['path']))))
    monkeypatch.setenv('MERRILLFRONT_NATIVE_EVALUATION',str(config))
    monkeypatch.setattr(a,'input_revision',lambda path:'inputs')
    original_hash=a.one_tool.sha
    monkeypatch.setattr(a.one_tool,'sha',lambda p:original_hash(p) if p.is_relative_to(tmp_path) else 'code')
    monkeypatch.setattr(native_market,'inspect',lambda *args:copy.deepcopy(receipt))
    snapshot=dict(source_inputs_sha256='inputs')
    first=a.context(tmp_path/'plan',snapshot)
    assert first['identity']['market_inputs']==receipt
    for module in ('native_plan', 'native_reference', 'native_check', 'study_transport'):
        assert f'tools/runs/{module}.py' in first['identity']['engine_inputs']
    assert all(first['identity']['engine_inputs'][p]==h for p,h in native_market.files(receipt).items())
    quote=Path(receipt['sources']['quotes']['path'])
    quote.write_text('updated quotes')
    with pytest.raises(ValueError,match='source changed'):
        a.context(tmp_path/'plan',snapshot)
    # A complete native refresh changes the page context as well as job keys.
    receipt['sources']['quotes']['sha256']=native_market.sha(quote)
    Path(receipt['manifest']['path']).write_text('updated source declaration')
    receipt['manifest']['sha256']=native_market.sha(receipt['manifest']['path'])
    assert a.context(tmp_path/'plan',snapshot)['id'] != first['id']
    def changing_config(*args):
        config.write_text(config.read_text()+'\n')
        return copy.deepcopy(receipt)
    monkeypatch.setattr(native_market,'inspect',changing_config)
    with pytest.raises(ValueError,match='configuration changed'):
        a.context(tmp_path/'plan',snapshot)






def test_native_handoff_binds_each_life_without_scoring_or_publication(monkeypatch):
    p,_=fixture()
    p.update(relative_risk_aversion=a.tpaw_preview.risk_aversion(),bundle_sha256='prepared')
    c=dict(id='context')
    monkeypatch.setattr(a,'load_policy_inputs',lambda _:p)
    requests=[]
    def export(plan,context,request):
        requests.append(request)
        return dict(kind='conditional_native_policy_inputs',recommendation_eligible=False,
                    bundle_sha256='prepared',policies=[dict(life=request['selected'][0],params={})])
    monkeypatch.setattr(a,'run_preview',export)
    result=a.declared_native_policy('plan',c,declared_policy(p,['b','a'],'80'))
    assert [r['selected'] for r in requests]==[['a'],['b']]
    assert all(r['native_policy'] is True and 'paths' not in r for r in requests)
    assert all(r['chain'][0]['held_stock']==.8 for r in requests)
    assert result['recommendation_eligible'] is False
    assert result['policy']['selected']==['a','b']
    assert a.declared_native_policy('plan',c,declared_policy(p,['a'],'60'))['handoff_id']!=result['handoff_id']
    p['bundle_sha256']='changed'
    with pytest.raises(ValueError,match='different prepared inputs'):
        a.declared_native_policy('plan',c,declared_policy(p,['a'],'60'))


def test_native_handoff_rejects_changed_preferences_or_wrong_selected_life(monkeypatch):
    p,_=fixture(); c=dict(id='context')
    monkeypatch.setattr(a,'load_policy_inputs',lambda _:p)
    with pytest.raises(ValueError,match='preferences changed'):
        a.declared_native_policy('plan',c,declared_policy(p,['a'],'60'))
    p['relative_risk_aversion']=a.tpaw_preview.risk_aversion()
    monkeypatch.setattr(a,'run_preview',lambda *args:dict(recommendation_eligible=False,policies=[dict(life='b')]))
    with pytest.raises(ValueError,match='selected life'):
        a.declared_native_policy('plan',c,declared_policy(p,['a'],'60'))










def test_declared_policy_export_uses_exact_schedule_without_preview_outcomes(monkeypatch):
    p,_=fixture()
    p.update(relative_risk_aversion=a.tpaw_preview.risk_aversion(),bundle_sha256='prepared')
    policy=declared_policy(p,['a'],'80')
    del p['results']
    monkeypatch.setattr(a,'load_policy_inputs',lambda _:p)
    calls=[]
    def export(plan,context,request):
        calls.append(request)
        return dict(kind='conditional_native_policy_inputs',recommendation_eligible=False,
                    bundle_sha256='prepared',policies=[dict(life='a',params={})])
    monkeypatch.setattr(a,'run_preview',export)
    result=a.declared_native_policy('plan',dict(id='context'),policy)
    assert result['policy']==policy
    assert calls==[dict(native_policy=True,selected=['a'],chain=policy['chains']['a'])]
    for mutate in [lambda v:v['chains']['a'][0].update(life='b'),
                   lambda v:v['chains']['a'][0].update(until_year=2028),
                   lambda v:v['chains']['a'].append(copy.deepcopy(v['chains']['a'][0])),
                   lambda v:v.update(root_share_label='60')]:
        changed=copy.deepcopy(policy);mutate(changed)
        changed['policy_id']=a.digest({k:v for k,v in changed.items() if k!='policy_id'})
        with pytest.raises(ValueError):a.declared_native_policy('plan',dict(id='context'),changed)
    assert len(calls)==1


def test_native_target_uses_evaluated_schedule_and_preserves_broker_feasibility():
    p,s=fixture()
    policies={root:declared_policy(p,['a'],root) for root in ('60','80')}
    del p['results']
    target=a.native_receipt(p,['a'],s,policies,'80',{'inputs_id':'native'})
    assert target['stock']==780 and target['cash']==100
    assert target['reference_root']=='80'
    assert [c['label'] for c in target['acceptable_allocations']['candidates']]==['60','80']
    s['valuation']['equity_usd']+=1
    with pytest.raises(ValueError,match='executable allocation'):
        a.native_receipt(p,['a'],s,policies,'80',{'inputs_id':'native'})


def test_declared_export_preserves_evaluated_reference_and_spending(monkeypatch):
    p,_=fixture()
    p.update(relative_risk_aversion=a.tpaw_preview.risk_aversion(),bundle_sha256='prepared')
    policy=declared_policy(p,['a'],'80')
    monkeypatch.setattr(a,'load_policy_inputs',lambda _:p)
    calls=[]
    def export(plan,context,request):
        calls.append(request)
        return dict(kind='conditional_native_policy_inputs',recommendation_eligible=False,
                    bundle_sha256='prepared',policies=[dict(life='a',params={})])
    monkeypatch.setattr(a,'run_preview',export)
    a.declared_native_policy('plan',dict(id='context'),policy,evaluated={'a':{'accounted_reference':True}})
    assert calls[0]['accounted_reference'] is True
    assert calls[0]['spending']=='planned_spending'
    with pytest.raises(ValueError,match='spending differs'):
        a.declared_native_policy('plan',dict(id='context'),policy,evaluated={'a':{'spending':'tpaw'}})
    with pytest.raises(ValueError,match='every selected life'):
        a.declared_native_policy('plan',dict(id='context'),policy,evaluated={})
    assert len(calls)==1
    assert calls[0]['lot_selection']=='proportional'
    explicit={'a':{'accounting':{'lot_selection':'us_highest_basis_within_security'}}}
    # A stale exporter must not quietly fall back to the old liquidation rule.
    with pytest.raises(ValueError,match='lot-selection policy'):
        a.declared_native_policy('plan',dict(id='context'),policy,evaluated=explicit)
    assert calls[-1]['lot_selection']=='us_highest_basis_within_security'
    def selected_export(plan,context,request):
        result=export(plan,context,request)
        result['policies'][0]['params']=explicit['a']
        return result
    monkeypatch.setattr(a,'run_preview',selected_export)
    a.declared_native_policy('plan',dict(id='context'),policy,evaluated=explicit)


def test_outcome_free_policy_neighbors_preserve_shared_history_and_unselected_branches():
    p,s=fixture()
    p['forks'].update(a_later=dict(parent='root',lives=['a'],source='a',year=2030),
                      b_later=dict(parent='root',lives=['b'],source='b',year=2030))
    # No band, tolerance, Monte Carlo score or current-percentage anchor enters
    # candidate construction; all later decisions are explicit fork choices.
    for field in ('results','tolerance','paths_per_case','current_stock_percent'):
        p.pop(field)
    # Schedule display still needs the observed opening percentage, not for
    # ranking or pruning. A wildly different value must not change proposals.
    p['current_stock_percent']=99
    baseline=a.policy_from_choices(p,['b','a'],dict(root='60',a_later='60',b_later='80'))
    baseline['spending']='tpaw'
    baseline['policy_id']=a.digest({k:v for k,v in baseline.items() if k!='policy_id'})
    neighbors=a.policy_neighbors(p,baseline)
    assert len(neighbors)==4  # incumbent and every one-coordinate grid move
    assert all(policy['spending']=='tpaw' for policy in neighbors.values())
    for policy in neighbors.values():
        assert policy['chains']['a'][0]==policy['chains']['b'][0]
    same_opening=[x for x in neighbors.values() if x['root_share_label']=='60']
    assert len(same_opening)==3 and len({x['root_label'] for x in same_opening})==3
    later=next(x for x in same_opening if x['chains']['a'][1]['held_stock']==.8)
    assert later['chains']['b']==baseline['chains']['b']
    target=a.native_receipt(p,['a','b'],s,neighbors,later['root_label'],{'inputs_id':'synthetic_evaluated'})
    assert target['reference_root']==later['root_label'] and target['household_stock_percent']==60
    p['current_stock_percent']=1
    assert a.policy_neighbors(p,baseline)==neighbors
    only_a=a.policy_from_choices(p,['a'],dict(root='60',a_later='80'))
    assert all(set(x['chains'])=={'a'} for x in a.policy_neighbors(p,only_a).values())
    with pytest.raises(ValueError,match='exactly once'):
        a.policy_from_choices(p,['a'],dict(root='60',a_later='80',b_later='60'))
    with pytest.raises(ValueError,match='declared stock'):
        a.policy_from_choices(p,['a'],dict(root='65',a_later='80'))
    p['forks']['a_later']['parent']='a_later'
    with pytest.raises(ValueError,match='cyclic'):
        a.policy_from_choices(p,['a'],dict(root='60',a_later='80'))


def test_declared_candidate_export_does_not_reset_spending_rule(monkeypatch):
    p,_=fixture()
    p.update(relative_risk_aversion=a.tpaw_preview.risk_aversion(),bundle_sha256='prepared')
    policy=a.policy_from_choices(p,['a'],dict(root='80'))
    policy['spending']='tpaw'
    policy['policy_id']=a.digest({k:v for k,v in policy.items() if k!='policy_id'})
    monkeypatch.setattr(a,'load_policy_inputs',lambda _:p)
    calls=[]
    def export(plan,context,request):
        calls.append(request)
        return dict(kind='conditional_native_policy_inputs',recommendation_eligible=False,
                    bundle_sha256='prepared',policies=[dict(life='a',params={})])
    monkeypatch.setattr(a,'run_preview',export)
    a.declared_native_policy('plan',dict(id='context'),policy)
    assert calls[0]['spending']=='tpaw'


def test_native_catalogue_never_falls_back_to_retained_preview(tmp_path):
    legacy, _ = fixture()
    a.atomic(tmp_path/'forks.json', legacy)
    with pytest.raises(ValueError, match='Prepare the native planning inputs'):
        a.load_policy_inputs(dict(id='context', directory=tmp_path))
    assert json.loads((tmp_path/'forks.json').read_text()) == legacy


@pytest.mark.parametrize('action', ['policy', 'native-policy'])
def test_retired_policy_selection_actions_cannot_run_worlds(action, monkeypatch):
    monkeypatch.setattr(a, 'context', lambda *args: dict(id='context'))
    monkeypatch.setattr(a, 'run_preview', lambda *args: pytest.fail('Legacy simulation invoked'))
    with pytest.raises(ValueError, match='Unsupported planning action'):
        a.execute('plan', dict(action=action, context_id='context', selected=['a'], root_label='80'))


def test_projection_uses_native_outcomes_and_declared_schedule():
    study, _ = catalogue()
    study['forks']['later'] = dict(parent='root', lives=['a'], source='a', year=2030)
    policy = a.policy_from_choices(study, ['a'], dict(root='80', later='60'))
    outcomes = {'a':dict(ess=2.,goal=None,detail=None,evidence=dict(candidate_id='chosen'))}
    displayed = a.policy_projection(study, policy, native_outcomes=outcomes)
    assert displayed['forks']['root']['share'] == 80
    assert displayed['forks']['later']['share'] == 60
    assert displayed['out'] == outcomes
    assert policy['personal_life_probabilities'] is None
    with pytest.raises(ValueError, match='every selected life'):
        a.policy_projection(study, policy, native_outcomes={})


@pytest.mark.parametrize('compute', [False,True])
def test_shared_check_launch_only_computes_on_explicit_request(tmp_path,monkeypatch,compute):
    from types import SimpleNamespace
    c=dict(id='context',binary=tmp_path/'finplan',directory=tmp_path)
    monkeypatch.setattr(a,'context',lambda *args:c)
    monkeypatch.setattr(a,'root',lambda *args:tmp_path)
    monkeypatch.setattr(a,'ensure_study',lambda *args:tmp_path/'study')
    monkeypatch.setenv('MERRILLFRONT_NATIVE_EVALUATION',str(tmp_path/'evaluation.json'))
    commands=[]
    def run(command,**kwargs):
        commands.append(command)
        assert json.loads(kwargs['input']) == dict(selected=['a'])
        return SimpleNamespace(returncode=0,stdout='{"kind":"conditional_check"}')
    monkeypatch.setattr(a.subprocess,'run',run)
    a.run_preview('plan',c,dict(selected=['a']),recommendation=dict(content_sha256='published'),allow_compute=compute)
    assert ('--compute-native' in commands[0]) is compute
    assert '--recommendation' in commands[0] and '--native-evaluation' in commands[0]
    with pytest.raises(ValueError,match='explicit published'):
        a.run_preview('plan',c,{},allow_compute=True)
    with pytest.raises(ValueError,match='explicit published'):
        a.run_preview('plan',c,{},allow_compute='true')
    assert len(commands)==1


@pytest.mark.parametrize('selected',[['a'],[]])
def test_forks_restore_shared_selection_without_mutation_or_worlds(tmp_path,monkeypatch,selected):
    study,snapshot=catalogue()
    context=dict(id='context',snapshot=snapshot,directory=tmp_path/'context')
    monkeypatch.setattr(a,'context',lambda *args:context)
    monkeypatch.setattr(a,'root',lambda *args:tmp_path)
    monkeypatch.setattr(a,'ensure_policy_inputs',lambda *args:study)
    saved=dict(context_id='context',selected=selected,generation=17,version=123)
    path=tmp_path/'selection.json';a.atomic(path,saved);before=path.read_bytes()
    result=a.execute('plan',{'action':'forks'})
    assert result['saved_selection']==dict(context_id='context',selected=selected)
    assert 'saved_selection' not in study
    assert path.read_bytes()==before
    from tools.trades import recommendation
    monkeypatch.setattr(recommendation,'current',lambda *args:None)
    target=a.execute('plan',{'action':'active-target'})
    assert target['selected']==selected and target['selection_id']==a.selection_id(saved)
    assert path.read_bytes()==before
