"""Shared native input preparation and Check dispatch contracts."""
import copy
import json
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import io
import pytest

from tools.runs import tpaw_preview as preview






@pytest.fixture(autouse=True)
def explicit_invented_policy_space(tmp_path, monkeypatch):
    path=tmp_path/'policy-space.json'
    path.write_text(json.dumps(dict(schema_version=1,relative_risk_aversion=2,shares=[20,50,80],
        forks=dict(root=dict(parent=None,year=2040,lives=['career','leisure','study']),
                   later=dict(parent='root',year=2045,lives=['career','study'])))))
    monkeypatch.setenv('MERRILLFRONT_POLICY_SPACE',str(path))


def test_native_export_preserves_the_requested_spending_rule(tmp_path, monkeypatch, capsys):
    import pytest
    study = tmp_path/'study'; study.mkdir()
    (study/'manifest.json').write_text('{}')
    binary = tmp_path/'finplan'; binary.write_text('engine')
    args = SimpleNamespace(study=study, bin=binary, out=tmp_path/'cache')
    monkeypatch.setattr(preview, 'verify', lambda *a: None)
    monkeypatch.setattr(preview, 'life_specs', lambda *a: [{'id':'a'}])
    calls = []
    def cli(command, **kwargs):
        if command[2] == 'prepare': return '{}'
        assert command[2] == 'native-policy'
        payload = json.loads(kwargs['input']); calls.append(payload)
        bundle = Path(command[command.index('--bundle')+1])
        return json.dumps(dict(kind='conditional_native_policy_inputs',
            recommendation_eligible=False, bundle_sha256=preview.sha(bundle), spending=payload['spending'],
            accounted_reference=payload.get('accounted_reference', False)))
    monkeypatch.setattr(preview.subprocess, 'check_output', cli)
    def run(extra):
        with patch('sys.stdin', io.StringIO(json.dumps(dict(selected=['a'], native_policy=True, **extra)))):
            preview.run(args)
        return json.loads(capsys.readouterr().out)
    assert run({})['spending'] == 'planned_spending'
    assert run({'spending':'tpaw'})['spending'] == 'tpaw'
    assert run({'accounted_reference':True})['accounted_reference'] is True
    with pytest.raises(ValueError, match='boolean'):
        run({'accounted_reference':'true'})
    assert len(calls) == 3
    with pytest.raises(ValueError, match='spending'):
        run({'spending':'unknown'})
    assert len(calls) == 3
    source = tmp_path/'market.json'
    run({'market_inputs':str(source)})
    assert calls[-1]['market_inputs'] == str(source.resolve())
    with pytest.raises(ValueError, match='manifest path'):
        run({'market_inputs':True})
    assert len(calls) == 4
    configuration = tmp_path/'native.json'
    configuration.write_text(json.dumps(dict(settings=dict(market_inputs=str(source)))))
    args.native_evaluation = configuration
    assert run({})['accounted_reference'] is True
    assert calls[-1]['market_inputs'] == str(source.resolve())
    assert run({'accounted_reference':False})['accounted_reference'] is False
    with pytest.raises(ValueError, match='shared evaluation configuration'):
        run({'market_inputs':str(tmp_path/'other.json')})
    assert len(calls) == 6
    def changed_configuration(command, **kwargs):
        output = cli(command, **kwargs)
        configuration.write_text('{}')
        return output
    monkeypatch.setattr(preview.subprocess, 'check_output', changed_configuration)
    with pytest.raises(ValueError, match='configuration changed during export'):
        run({})
    monkeypatch.setattr(preview.subprocess, 'check_output', cli)
    args.native_evaluation = None
    run({'lot_selection':'us_highest_basis_within_security'})
    assert calls[-1]['lot_selection'] == 'us_highest_basis_within_security'
    assert 'lot_selection' not in calls[0]




def test_native_opening_drives_preparation_and_invalidates_cached_bundle(tmp_path, monkeypatch, capsys):
    study = tmp_path/'study'; study.mkdir()
    (study/'manifest.json').write_text('{}')
    (study/'account-valuation.json').write_text('{"cash_usd":999}')
    binary = tmp_path/'finplan'; binary.write_text('engine')
    snapshot = tmp_path/'opening.json'
    evidence = tmp_path/'evidence.json'
    plan = tmp_path/'plan.yaml'; plan.write_text('plan')
    configuration = tmp_path/'native.json'
    snapshot.write_text(json.dumps(dict(account='broker', cad_per_usd=1.4)))
    report = dict(reported_at='2026-10-02', positions_sha256='a'*64, cad_to_usd='0.7')
    evidence.write_text(json.dumps(dict(broker_cash={'broker':dict(report, cad={'cost_usd':'secret-cost'})})))
    def descriptor(path):
        return dict(path=str(path), sha256=preview.sha(path))
    def configure():
        configuration.write_text(json.dumps(dict(settings={}, current_holdings=descriptor(snapshot),
            opening_accounting_source=dict(schema_version=1, plan=descriptor(plan), evidence=descriptor(evidence)))))
    configure()
    args = SimpleNamespace(study=study, bin=binary, out=tmp_path/'cache', native_evaluation=configuration)
    monkeypatch.setattr(preview, 'verify', lambda *a: None)
    monkeypatch.setattr(preview, 'life_specs', lambda *a: [{'id':'a'}])
    preparations = []
    def cli(command, **kwargs):
        if command[2] == 'prepare':
            preparations.append(json.loads(kwargs['input']))
            return json.dumps(dict(opening_valuation=dict(kind='native_opening_valuation',
                request_sha256=preview.sha(snapshot), worlds_generated=0, accounting_admitted=False)))
        assert command[2] == 'native-policy'
        return json.dumps(dict(kind='conditional_native_policy_inputs', recommendation_eligible=False,
            opening_valuation={'kind':'native_opening_valuation'},
            bundle_sha256=preview.sha(Path(command[command.index('--bundle')+1]))))
    monkeypatch.setattr(preview.subprocess, 'check_output', cli)
    def run():
        with patch('sys.stdin', io.StringIO(json.dumps(dict(native_policy=True, selected=['a'])))):
            preview.run(args)
        return json.loads(capsys.readouterr().out)
    first = run()
    assert first['opening_valuation'] == {'kind':'native_opening_valuation'}
    assert preparations == [dict(lives=[{'id':'a'}], opening_request=str(snapshot), opening_cash_report=report)]
    assert run()['opening_valuation_sources'] == first['opening_valuation_sources']
    assert len(preparations) == 1
    snapshot.write_text(json.dumps(dict(account='broker', cad_per_usd=1.5)))
    with pytest.raises(ValueError, match='changed after binding'):
        run()
    assert len(preparations) == 1
    configure()
    assert run()['opening_valuation_sources'] != first['opening_valuation_sources']
    assert len(preparations) == 2
    # A cached bundle cannot claim source identity from an unrelated snapshot.
    for bundle in args.out.glob('*.bundle.json'):
        value = json.loads(bundle.read_text())
        value['opening_valuation']['request_sha256'] = '0'*64
        bundle.write_text(json.dumps(value))
    with pytest.raises(ValueError, match='opening valuation source'):
        run()
    assert len(preparations) == 2


@pytest.mark.parametrize('configured_lots', [None, 'us_highest_basis_within_security'])
@pytest.mark.parametrize('dated', [False, True])
@pytest.mark.parametrize('retained_reference', [None, False, True])
@pytest.mark.parametrize('selected', [['a'],['a','b']])
def test_native_check_route_uses_shared_worker_and_no_preview_simulation(tmp_path, monkeypatch, capsys, dated, retained_reference, selected, configured_lots):
    from tools.runs import native_check
    study=tmp_path/'study'; study.mkdir()
    (study/'manifest.json').write_text('{}')
    binary=tmp_path/'finplan'; binary.write_text('engine')
    settings = {'market_inputs':str(tmp_path/'market.json')} if dated else {}
    configuration=tmp_path/'native.json'; configuration.write_text(json.dumps(dict(settings=settings, **({'lot_selection':configured_lots} if configured_lots else {}))))
    args=SimpleNamespace(study=study,bin=binary,out=tmp_path/'cache',
                         native_evaluation=configuration,compute_native=False)
    if retained_reference is not None:
        from tools.comparison.contract import seal
        recommendation=tmp_path/'recommendation.json'
        recommendation.write_text(json.dumps(seal(dict(native_policies={
            life:dict(accounted_reference=retained_reference, accounting=dict(lot_selection='us_highest_basis_within_security')) for life in selected}))))
        args.recommendation=recommendation
        def published_opening(record,exports,*other):
            assert all(v['params']['accounted_reference'] is retained_reference for v in exports.values())
            return None
        monkeypatch.setattr(native_check,'published_opening',published_opening)
    monkeypatch.setattr(preview,'verify',lambda *a: None)
    monkeypatch.setattr(preview,'life_specs',lambda *a: [{'id':life} for life in selected])
    calls=[]
    def cli(command, **kwargs):
        calls.append(command[2])
        if command[2]=='prepare':
            return json.dumps(dict(as_of='2026-10-05',cad_usd=.75,
                                   lives=[dict(spec=dict(id=life,title=life.upper()),fingerprint='source') for life in selected]))
        assert command[2]=='native-policy'
        return json.dumps(dict(bundle_sha256=preview.sha(Path(command[command.index('--bundle')+1])),
                               params=json.loads(kwargs['input'])))
    monkeypatch.setattr(preview.subprocess,'check_output',cli)
    def evaluate(exports, metadata, engine, evaluation, directory, **kwargs):
        assert set(exports)=={'planned_spending','tpaw'}
        assert metadata['lives']==[dict(id=life,title=life.upper(),fingerprint='source') for life in selected]
        expected_evaluation = {'settings':settings}
        if configured_lots is not None:
            expected_evaluation['lot_selection'] = configured_lots
        assert evaluation == expected_evaluation and kwargs['allow_compute'] is False
        for value in exports.values():
            assert value['params'].get('market_inputs') == settings.get('market_inputs')
            assert value['params']['accounted_reference'] is (True if retained_reference is None else retained_reference)
            assert value['params'].get('lot_selection') == (configured_lots if retained_reference is None else 'us_highest_basis_within_security')
        return dict(kind='conditional_check')
    monkeypatch.setattr(native_check,'evaluate',evaluate)
    with patch('sys.stdin',io.StringIO(json.dumps(dict(selected=selected)))):
        preview.run(args)
    assert json.loads(capsys.readouterr().out)['kind']=='conditional_check'
    assert calls==['prepare','native-policy','native-policy']
    if retained_reference is not None and configured_lots is not None:
        recommendation.write_text(json.dumps(seal(dict(native_policies={
            life:dict(accounted_reference=retained_reference,
                      accounting=dict(lot_selection='proportional')) for life in selected}))))
        with patch('sys.stdin',io.StringIO(json.dumps(dict(selected=selected)))):
            with pytest.raises(ValueError,match='lot-selection policy differs'):
                preview.run(args)
        assert calls==['prepare','native-policy','native-policy']
    if retained_reference is not None and len(selected)>1:
        recommendation.write_text(json.dumps(seal(dict(native_policies=dict(
            a=dict(accounted_reference=True),b=dict(accounted_reference=False))))))
        with patch('sys.stdin',io.StringIO(json.dumps(dict(selected=selected)))):
            with pytest.raises(ValueError,match='one reference mode'):
                preview.run(args)
        assert calls==['prepare','native-policy','native-policy']
        recommendation.write_text(json.dumps(seal(dict(native_policies=dict(
            a=dict(accounted_reference=True, accounting=dict(lot_selection='proportional')),
            b=dict(accounted_reference=True, accounting=dict(lot_selection='us_highest_basis_within_security')))))))
        with patch('sys.stdin',io.StringIO(json.dumps(dict(selected=selected)))):
            with pytest.raises(ValueError,match='one lot-selection policy'):
                preview.run(args)
        assert calls==['prepare','native-policy','native-policy']


# ---- fork-by-fork stock shares ----------------------------------------------
def specs():
    return [dict(id=name, child_count=1, salary_end_year=2040+i*5, home='rent')
            for i,name in enumerate(['career','leisure','study'])]


def native_planning_inputs():
    return dict(kind='conditional_planning_inputs', worlds_generated=0,
        recommendation_eligible=False, relative_risk_aversion=2, bundle_sha256='bundle',
        as_of='2026-10-01', current_liquid_stock_percent=73.2,
        forecast_budget_scope='scheduled_policy_inputs_only_not_simulated_outcomes_or_captured_accounting_reference',
        accounts=[], portfolio={}, policies=[dict(life=s['id'], plan_fingerprint='fingerprint',
            opening_forecast_budget=dict(extra_monthly_usd=float(i), equity_fraction=.7,
                scheduled_targets_funded=True)) for i,s in enumerate(specs())])


def test_native_fork_structure_has_inputs_and_exact_current_share_without_outcomes():
    inputs = native_planning_inputs()
    before = copy.deepcopy(inputs)
    result = preview.fork_structure(inputs, specs())
    assert inputs == before
    assert result['shares']['now'] == 73.2
    assert result['worlds_generated'] == 0 and result['recommendation_eligible'] is False
    assert not {'results','paths_per_case','tolerance','seed'} & result.keys()
    for fork in result['forks'].values():
        assert fork['source'] == min(fork['lives'], key=lambda life:
            (result['lives'][life]['forecast_budget']['extra_monthly_usd'], life))
    for field,value in [('worlds_generated',1), ('worlds_generated',False),
                        ('recommendation_eligible',True), ('forecast_budget_scope','accounted_reference')]:
        with pytest.raises(ValueError, match='scope or identity'):
            preview.fork_structure(dict(inputs, **{field:value}), specs())
    with pytest.raises(ValueError, match='every declared life'):
        preview.fork_structure(dict(inputs, policies=inputs['policies'][:-1]), specs())
    invalid = copy.deepcopy(inputs)
    invalid['policies'][0]['opening_forecast_budget']['extra_monthly_usd'] = float('nan')
    with pytest.raises(ValueError, match='forecast budget'):
        preview.fork_structure(invalid, specs())


def test_native_fork_input_route_never_calls_simulation_and_retains_shared_configuration(tmp_path, monkeypatch, capsys):
    study = tmp_path/'study'; study.mkdir()
    (study/'manifest.json').write_text('{}')
    binary = tmp_path/'finplan'; binary.write_text('engine')
    configuration = tmp_path/'native.json'
    market = str(tmp_path/'market.json')
    configuration.write_text(json.dumps(dict(settings=dict(market_inputs=market))))
    args = SimpleNamespace(study=study, bin=binary, out=tmp_path/'cache', native_evaluation=configuration)
    monkeypatch.setattr(preview, 'verify', lambda *a: None)
    monkeypatch.setattr(preview, 'life_specs', lambda *a: specs())
    calls = []
    selections = []
    def cli(command, **kwargs):
        calls.append(command[2])
        if command[2] == 'prepare': return '{}'
        assert command[2] == 'planning-inputs'
        payload = json.loads(kwargs['input'])
        selections.append(payload.get('lot_selection'))
        assert payload['selected'] == sorted(s['id'] for s in specs())
        assert payload['chain'] == [] and payload['market_inputs'] == market
        assert payload['accounted_reference'] is True
        output = native_planning_inputs()
        output['bundle_sha256'] = preview.sha(Path(command[command.index('--bundle')+1]))
        output['market_inputs'] = {'declared_source':'retained'}
        return json.dumps(output)
    monkeypatch.setattr(preview.subprocess, 'check_output', cli)
    for selection in [None, 'us_highest_basis_within_security']:
        request = dict(planning_inputs=True)
        if selection is not None:
            request['lot_selection'] = selection
        with patch('sys.stdin', io.StringIO(json.dumps(request))):
            preview.run(args)
        result = json.loads(capsys.readouterr().out)
        assert result['kind'] == 'conditional_fork_inputs' and result['worlds_generated'] == 0
        assert result['market_inputs'] == {'declared_source':'retained'}
    assert calls == ['prepare','planning-inputs','planning-inputs']
    assert selections == [None, 'us_highest_basis_within_security']
    configuration.write_text(json.dumps(dict(settings=dict(market_inputs=market),
        lot_selection='us_highest_basis_within_security')))
    with patch('sys.stdin', io.StringIO(json.dumps(dict(planning_inputs=True)))):
        preview.run(args)
    capsys.readouterr()
    assert selections[-1] == 'us_highest_basis_within_security'
    before = list(calls)
    with patch('sys.stdin', io.StringIO(json.dumps(dict(planning_inputs=True, lot_selection='proportional')))):
        with pytest.raises(ValueError, match='shared evaluation configuration'):
            preview.run(args)
    assert calls == before


def test_fork_tree_uses_declared_invented_choices():
    forks=preview.fork_tree(specs())
    assert set(forks)=={'root','later'}
    assert forks['root']['lives']==['career','leisure','study']
    assert preview.fork_ancestors(forks,'later')==['root']
    with pytest.raises(ValueError):preview.fork_tree(specs()[:-1])


@pytest.mark.parametrize('command', [dict(forks=True), dict(forks=True,cache_only=True),
    dict(forks=True,prefixes=[]), dict(selected=['a']), dict(selected=['a'],chain=[])])
def test_retired_preview_routes_fail_before_staging_or_simulation(tmp_path, monkeypatch, command):
    args=SimpleNamespace(study=tmp_path/'study', bin=tmp_path/'finplan', out=tmp_path/'cache')
    monkeypatch.setattr(preview.subprocess, 'check_output', lambda *a,**kw: pytest.fail('Legacy simulation invoked'))
    with patch('sys.stdin', io.StringIO(json.dumps(command))), pytest.raises(ValueError,match='retired'):
        preview.run(args)
    assert not args.out.exists()


def test_native_chain_validation_preserves_exact_sequence():
    chain=[dict(life='career',until_year=2040,held_stock=.908),
           dict(life='career',until_year=2045,held_stock=.7)]
    assert preview.checked_chain(chain, specs()) == chain
    for bad in ([dict(chain[0],life='nobody')], [dict(chain[0],held_stock=1.5)],
                [dict(chain[0],until_year=2031)],chain[::-1],
                [dict(chain[0],extra=1)],'chain'):
        with pytest.raises(ValueError):
            preview.checked_chain(bad, specs())
