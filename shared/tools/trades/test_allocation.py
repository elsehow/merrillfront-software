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


def test_shared_target_excludes_retirement_and_tax_reserve_and_keeps_cash():
    p,s=fixture();t=a.target_at_share(p,['a'],s,60)
    assert t['stock']==560 and t['bond']==340 and t['cash']==100
    assert t['stock']+100==.6*1100
    assert sum(t['weights'].values())==pytest.approx(.9)  # cash is separate, not counted again as bonds
    assert a.target_at_share(p,['a','b'],s,80)['stock']==780
    s['cash_minimum_usd']=20
    assert a.target_at_share(p,['a'],s,60)['bond']==420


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
    for module in ('native_reference', 'native_check', 'study_transport'):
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


def test_outcome_free_policy_choices_preserve_shared_history_and_unselected_branches():
    p,s=fixture()
    p['forks'].update(a_later=dict(parent='root',lives=['a'],source='a',year=2030),
                      b_later=dict(parent='root',lives=['b'],source='b',year=2030))
    # No band, tolerance, Monte Carlo score or current-percentage anchor enters
    # candidate construction; all later decisions are explicit fork choices.
    for field in ('results','tolerance','paths_per_case','current_stock_percent'):
        p.pop(field)
    p['current_stock_percent']=99
    baseline=a.policy_from_choices(p,['b','a'],dict(root='60',a_later='60',b_later='80'))
    baseline['spending']='tpaw'
    baseline['policy_id']=a.digest({k:v for k,v in baseline.items() if k!='policy_id'})
    moved=a.policy_from_choices(p,['b','a'],dict(root='60',a_later='80',b_later='80'),template=baseline)
    assert moved['spending']=='tpaw' and moved['root_label']!=baseline['root_label']
    assert moved['chains']['a'][0]==moved['chains']['b'][0]
    assert moved['chains']['b']==baseline['chains']['b']
    p['current_stock_percent']=1
    assert a.policy_from_choices(p,['b','a'],dict(root='60',a_later='80',b_later='80'),template=baseline)==moved
    only_a=a.policy_from_choices(p,['a'],dict(root='60',a_later='80'))
    assert set(only_a['chains'])=={'a'}
    with pytest.raises(ValueError,match='exactly once'):
        a.policy_from_choices(p,['a'],dict(root='60',a_later='80',b_later='60'))
    with pytest.raises(ValueError,match='declared stock'):
        a.policy_from_choices(p,['a'],dict(root='65',a_later='80'))
    p['forks']['a_later']['parent']='a_later'
    with pytest.raises(ValueError,match='cyclic'):
        a.policy_from_choices(p,['a'],dict(root='60',a_later='80'))


def test_native_catalogue_never_falls_back_to_retained_preview(tmp_path):
    legacy, _ = fixture()
    a.atomic(tmp_path/'forks.json', legacy)
    with pytest.raises(ValueError, match='Prepare the native planning inputs'):
        a.load_policy_inputs(dict(id='context', directory=tmp_path))
    assert json.loads((tmp_path/'forks.json').read_text()) == legacy


@pytest.mark.parametrize('action', ['policy', 'native-policy', 'native-search-start', 'joint-inputs'])
def test_retired_policy_selection_actions_cannot_run_worlds(action, monkeypatch):
    monkeypatch.setattr(a, 'context', lambda *args: dict(id='context'))
    monkeypatch.setattr(a, 'run_preview', lambda *args: pytest.fail('Legacy simulation invoked'))
    with pytest.raises(ValueError, match='Unsupported planning action'):
        a.execute('plan', dict(action=action, context_id='context', selected=['a'], root_label='80'))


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
