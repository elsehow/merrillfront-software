from copy import deepcopy
import json
import pytest
from . import native_risk
from .test_native_choice import result
from .test_joint import fixture
from . import joint, native_choice
from pathlib import Path
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed, write


def test_all_cases_support_improvement_but_only_nominal_case_ranks_it():
    values = {scale: dict(a=dict(x=result(100), y=result(50)), b=dict(x=result(80), y=result(40)))
              for scale in native_risk.SCALES}
    values[.5]['a']['y'] = result(1000)
    values[2.]['b']['y'] = result(1000)
    assert native_risk.reduce(values, 'baseline') == ('x', 'supported_improvement_at_least_as_good_on_every_path', ['x','y'])
    values[2.]['b']['x'] = result(80, supported=False)
    assert native_risk.reduce(values, 'baseline')[0] == 'y'
    values[.5]['a']['y'] = result(1000, eligible=False)
    assert native_risk.reduce(values, 'baseline') == ('baseline', 'no_supported_challenger', [])
    with pytest.raises(ValueError): native_risk.reduce({1.: values[1.]}, 'baseline')
    bad = deepcopy(values); bad[2.].pop('b')
    with pytest.raises(ValueError, match='every selected life'): native_risk.reduce(bad, 'baseline')
    bad = deepcopy(values); bad[2.]['a'].pop('x')
    with pytest.raises(ValueError, match='omit'): native_risk.reduce(bad, 'baseline')


def test_legacy_sampler_cannot_enter_a_new_shared_bootstrap_search(tmp_path):
    path = tmp_path/'risk.json'
    path.write_text(json.dumps(dict(method='empirical-relative-gross-v1',
        securities={'VT':[1.,1.]}, provenance={'residual_scale':1.})))
    binding = dict(settings={'security_risk':str(path)}, sources={str(path):sha(path)})
    with pytest.raises(ValueError, match='declared sensitivity'):
        native_risk.model_frame(binding, 1.)


def test_risk_cases_share_inputs_worlds_and_calibration_metadata(tmp_path, monkeypatch):
    loaded = {}
    directories = {}
    for scale in native_risk.SCALES:
        folder = tmp_path/str(scale); folder.mkdir()
        model = folder/'risk.json'
        model.write_text(json.dumps(dict(method='empirical-relative-gross-core-bootstrap-v2', months=['2026-01','2026-02'],
            securities=dict(VTI=[1.+scale*.01,1.-scale*.01]),
            provenance=dict(residual_scale=scale, history_sha256='history', policy_sha256='policy'))))
        binding = dict(engine='engine', settings=dict(market='global', security_risk=str(model)),
            sources={'engine':'hash', str(model):sha(model)}, world_ids=[991,992], excluded_worlds=[1000], phase='exploration')
        loaded[folder] = (folder, binding, dict(inputs_id='inputs'), {})
        directories[scale] = folder
    monkeypatch.setattr(native_risk.native_choice, 'load_run', lambda path: loaded[path])
    _, inputs, frame = native_risk.cases(directories)
    assert inputs['inputs_id'] == 'inputs'
    assert frame['risk']['securities'] == dict(VTI=2)
    loaded[directories[2.]][1]['world_ids'] = [993,994]
    with pytest.raises(ValueError, match='changed the household'): native_risk.cases(directories)
    loaded[directories[2.]][1]['world_ids'] = [991,992]
    binding = loaded[directories[2.]][1]
    from pathlib import Path
    path = Path(binding['settings']['security_risk'])
    model = json.loads(path.read_text()); model['provenance']['history_sha256'] = 'other'
    path.write_text(json.dumps(model)); binding['sources'][str(path)] = sha(path)
    with pytest.raises(ValueError, match='calibration inputs'): native_risk.cases(directories)
    model['provenance']['residual_scale'] = 1
    path.write_text(json.dumps(model)); binding['sources'][str(path)] = sha(path)
    with pytest.raises(ValueError, match='declared sensitivity'): native_risk.cases(directories)


def risk_fixture(tmp_path, monkeypatch):
    handoffs, request, roots = fixture()
    inputs = joint.bind(handoffs, request, roots, 'baseline')
    loaded, directories, values = {}, {}, {}
    for scale in native_risk.SCALES:
        folder = tmp_path/f'explore-{scale}'; folder.mkdir()
        model = folder/'risk.json'
        model.write_text(json.dumps(dict(method='empirical-relative-gross-core-bootstrap-v2',
            securities=dict(VTI=[1.+scale*.01, 1.-scale*.01]),
            provenance=dict(residual_scale=scale, history_sha256='history'))))
        binding = seal(dict(engine='engine', settings=dict(security_risk=str(model)),
            sources={str(model):sha(model)}, world_ids=[991,992], excluded_worlds=[1000],
            inputs_id=inputs['inputs_id'], phase='exploration'))
        loaded[folder] = (folder, binding, inputs, seal(dict(case=scale)))
        directories[scale] = folder
        values[folder] = {life: dict(alternate=result(100)) for life in inputs['selected']}
    monkeypatch.setattr(native_choice, 'load_run', lambda path: loaded[Path(path)])
    monkeypatch.setattr(native_choice, 'compare_run', lambda path: (*loaded[Path(path)], values[Path(path)]))
    def preflight(confirmed, engine, settings, worlds, destination, **kwargs):
        parent = next(p for p in loaded.values() if p[1]['settings'] == settings and p[1]['phase']=='exploration')
        destination.mkdir()
        binding = seal(dict(parent[1], phase='confirmation', world_ids=worlds,
            inputs_id=confirmed['inputs_id'], excluded_worlds=kwargs['excluded_worlds']))
        write(destination/'binding.json', binding); write(destination/'inputs.json', confirmed)
        return binding
    monkeypatch.setattr(native_risk.native_jobs, 'preflight', preflight)
    monkeypatch.setattr(native_risk.native_jobs, 'bound', lambda path: (Path(path),
        read_sealed(Path(path)/'binding.json'), json.loads((Path(path)/'inputs.json').read_text())))
    group = tmp_path/'screen'
    native_risk.screen(directories, group)
    return group, loaded, values


def test_group_confirmation_freezes_one_winner_and_preflights_all_cases(tmp_path, monkeypatch):
    group, loaded, values = risk_fixture(tmp_path, monkeypatch)
    with pytest.raises(ValueError, match='overlap'):
        native_risk.prepare_confirmation(group, [992,993], tmp_path/'overlap')
    assert not (tmp_path/'overlap').exists()
    with pytest.raises(ValueError, match='overlap'):
        native_risk.prepare_confirmation(group, [999,1000], tmp_path/'reserved')
    root = tmp_path/'confirm'
    design = native_risk.prepare_confirmation(group, [993,994], root)
    assert len({r['inputs_id'] for r in design['cases'].values()}) == 1
    assert design['winner'] == 'alternate'
    calls = []
    def run(folder):
        folder = Path(folder)
        # Every preflight is already bound before the first evaluation.
        assert all((Path(r['directory'])/'binding.json').exists() for r in design['cases'].values())
        binding = read_sealed(folder/'binding.json')
        inputs = json.loads((folder/'inputs.json').read_text())
        assert inputs['confirmation']['screen_path'] == str(group/'screen.json')
        assert [c['id'] for c in inputs['request']['candidates']] == ['baseline','alternate']
        write(folder/'started.json', {})
        loaded[folder] = (folder, binding, inputs, seal(dict(complete=str(folder))))
        values[folder] = {life: dict(alternate=result(100, supported=folder.name!='risk-2.0'))
                          for life in inputs['selected']}
        calls.append(folder)
    monkeypatch.setattr(native_risk.native_jobs, 'run', run)
    report = native_risk.run_confirmation(root)
    assert len(calls) == 3
    assert report['winner'] == 'alternate' and not report['passed']
    assert report['cases']['0.5']['passed'] and report['cases']['1.0']['passed']
    assert not report['cases']['2.0']['passed']
    assert not report['execution_authority'] and not report['recommendation_eligible']
    with pytest.raises(FileExistsError, match='already started'): native_risk.run_confirmation(root)
    assert len(calls) == 3


def test_confirmation_rejects_changed_case_before_any_simulations(tmp_path, monkeypatch):
    group, _, _ = risk_fixture(tmp_path, monkeypatch)
    root = tmp_path/'confirm'
    native_risk.prepare_confirmation(group, [993,994], root)
    path = root/'risk-2.0'/'binding.json'
    changed = read_sealed(path); changed['world_ids'] = [995,996]
    path.write_text(json.dumps(seal(changed)))
    calls = []
    monkeypatch.setattr(native_risk.native_jobs, 'run', lambda _: calls.append('run'))
    with pytest.raises(ValueError, match='bound design'): native_risk.run_confirmation(root)
    assert not calls and not (root/'started.json').exists()


def test_frozen_risk_screen_cannot_drop_evidence_or_reselect(tmp_path, monkeypatch):
    group, _, _ = risk_fixture(tmp_path, monkeypatch)
    path = group/'screen.json'; original = read_sealed(path)
    bad = deepcopy(original); bad['comparisons']['2.0']['a'].pop('alternate')
    path.write_text(json.dumps(seal(bad)))
    with pytest.raises(ValueError, match='complete exploratory evidence'): native_risk.load_screen(path)
    bad = deepcopy(original); bad['provisional_id'] = 'baseline'
    path.write_text(json.dumps(seal(bad)))
    with pytest.raises(ValueError, match='selection rule'): native_risk.load_screen(path)


def test_incomplete_confirmation_never_reaches_comparison(tmp_path, monkeypatch):
    group, loaded, _ = risk_fixture(tmp_path, monkeypatch)
    root = tmp_path/'confirm'
    design = native_risk.prepare_confirmation(group, [993,994], root)
    for scale in (.5, 1.):
        folder = Path(design['cases'][str(scale)]['directory'])
        loaded[folder] = (folder, read_sealed(folder/'binding.json'),
            json.loads((folder/'inputs.json').read_text()), seal(dict(complete=scale)))
    calls = []
    monkeypatch.setattr(native_choice, 'confirm', lambda _: calls.append('compared'))
    with pytest.raises(KeyError): native_risk.confirm(root)
    assert not calls and not (root/'confirmation.json').exists()
