from copy import deepcopy
import json
from pathlib import Path

import pytest

from . import joint, native_choice, native_jobs, native_risk, native_search
from .identity import digest
from .test_joint import fixture
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed, write


def setup(tmp_path, monkeypatch):
    handoffs, request, roots = fixture()
    inputs = joint.bind(handoffs, request, roots, 'baseline')
    broker = dict(kind='joint_broker_proposals')
    broker['proposal_id'] = digest(broker)
    inputs['broker_proposals'] = broker
    inputs.pop('inputs_id'); inputs['inputs_id'] = digest(inputs)
    binary = tmp_path/'source-engine'; binary.write_text('engine')
    settings = dict(market_deck='v7-historical', global_safe_asset='nominal-bill',
        sequencer='proportional', lifecycle_template=None, security_risk=None, tail_alpha=.1)
    models = {}
    for scale in native_risk.SCALES:
        path = tmp_path/f'source-risk-{scale}.json'
        path.write_text(json.dumps(dict(method='empirical-relative-gross-core-bootstrap-v2',
            securities=dict(VTI=[1.,1.]), provenance=dict(residual_scale=scale, history='same'))))
        models[scale] = path
    def preflight(inputs, binary, settings, worlds, root, **options):
        root.mkdir()
        write(root/'inputs.json', inputs)
        write(root/'executable.json', dict(valid=True))
        jobs = []
        for index, job in enumerate(inputs['jobs']):
            folder = root/f'life-{index:03d}'
            native_jobs.stage(folder, job, inputs['request'], worlds, settings['tail_alpha'])
            write(folder/'validation.jsonl', {})
            jobs.append(dict(life=job['life'], folder=folder.name, validation_sha256=sha(folder/'validation.jsonl')))
        binding = seal(dict(kind='selected_life_native_evaluation', inputs_id=inputs['inputs_id'],
            engine=str(binary), settings=settings, sources={str(binary):sha(binary), settings['security_risk']:sha(settings['security_risk'])},
            jobs=jobs, phase='exploration', world_ids=worlds, batches=[worlds], excluded_worlds=options['excluded_worlds'],
            executable_validation=dict(path='executable.json', sha256=sha(root/'executable.json'))))
        write(root/'binding.json', binding)
        return binding
    monkeypatch.setattr(native_jobs, 'preflight', preflight)
    return inputs, binary, settings, models


def test_search_rejects_reserved_worlds_and_changed_inputs_before_preflight(tmp_path, monkeypatch):
    inputs, binary, settings, models = setup(tmp_path, monkeypatch)
    def forbidden(*a, **k): raise AssertionError('No native process should start')
    monkeypatch.setattr(native_jobs, 'preflight', forbidden)
    root = tmp_path/'search'
    for exploration, confirmation in [([991,992],[992,993]), ([999,1000],[993,994]), ([991,992],[999,1000])]:
        with pytest.raises(ValueError, match='disjoint'):
            native_search.prepare(inputs,binary,settings,models,exploration,confirmation,[1000],root)
    bad = deepcopy(inputs); bad['request']['candidates'][0]['fees_usd'] += 1
    with pytest.raises(ValueError, match='current exact'):
        native_search.prepare(bad,binary,settings,models,[991,992],[993,994],[1000],root)
    assert not root.exists()


def test_policy_neighborhood_requires_a_bound_compute_ceiling_before_any_preflight(tmp_path, monkeypatch):
    inputs, binary, settings, models = setup(tmp_path, monkeypatch)
    broker = inputs['broker_proposals']
    broker['policy_search'] = dict(neighborhood='all_single_fork_grid_moves')
    broker.pop('proposal_id'); broker['proposal_id'] = digest(broker)
    inputs.pop('inputs_id'); inputs['inputs_id'] = digest(inputs)
    original = native_jobs.preflight
    monkeypatch.setattr(native_jobs, 'preflight', lambda *a, **k: pytest.fail('Over-budget search preflighted'))
    root = tmp_path/'search'
    for limit in (None, 131, 0, True):
        with pytest.raises(ValueError, match='budget'):
            native_search.prepare(inputs,binary,settings,models,[991,992],[993,994],[1000],root,path_budget=limit)
        assert not root.exists()
    monkeypatch.setattr(native_jobs, 'preflight', original)
    design = native_search.prepare(inputs,binary,settings,models,[991,992],[993,994],[1000],root,path_budget=132)
    assert sum(design['maximum_path_evaluations'].values()) == design['path_budget'] == 132
    changed = {k:v for k,v in design.items() if k != 'content_sha256'}
    changed['path_budget'] = 131
    (root/'design.json').write_text(json.dumps(seal(changed)))
    with pytest.raises(ValueError, match='budget'):
        native_search.check(root)


def test_last_case_tampering_blocks_every_world_and_snapshots_survive_rebuild(tmp_path, monkeypatch):
    inputs, binary, settings, models = setup(tmp_path, monkeypatch)
    root = tmp_path/'search'
    design = native_search.prepare(inputs,binary,settings,models,[991,992],[993,994],[1000],root)
    assert design['maximum_path_evaluations'] == dict(scout=12, maximum_exploration=84, maximum_confirmation=36)
    binary.write_text('new build'); models[.5].write_text('new calibration')
    native_search.check(root)  # Historical evaluation retains its immutable inputs.
    path = root/'exploration-2.0/life-001/trades.json'
    changed = json.loads(path.read_text()); changed['candidates'][0]['fees_usd'] += 1
    path.write_text(json.dumps(changed))
    calls = []
    monkeypatch.setattr(native_jobs, 'run', lambda _: calls.append('world'))
    with pytest.raises(ValueError, match='Staged native inputs changed'): native_search.run(root, refine=lambda *_: None)
    assert not calls and not (root/'started.json').exists()


@pytest.mark.parametrize('confirmed', [True, False])
def test_search_never_reselects_after_confirmation(tmp_path, monkeypatch, confirmed):
    inputs, binary, settings, models = setup(tmp_path, monkeypatch)
    root = tmp_path/'search'
    native_search.prepare(inputs,binary,settings,models,[991,992],[993,994],[1000],root)
    calls = []
    def run(path):
        path = Path(path)
        calls.append(Path(path).name)
        write(Path(path)/'started.json', {})
        binding = read_sealed(path/'binding.json')
        write(path/'outcomes.json', seal(dict(kind='selected_life_joint_outcomes', binding_sha256=binding['content_sha256'],
            inputs_id=inputs['inputs_id'], outcomes={life:{} for life in inputs['selected']})))
    monkeypatch.setattr(native_jobs, 'run', run)
    def scout(path):
        binding = read_sealed(path/'binding.json'); outcomes = read_sealed(path/'outcomes.json')
        report = seal(dict(kind='selected_life_native_refinement_screen', center_id='alternate', binding_sha256=binding['content_sha256'], outcomes_sha256=outcomes['content_sha256']))
        write(path/'refinement-screen.json', report)
        return report
    monkeypatch.setattr(native_choice, 'refinement_screen', scout)
    def screen(directories, target):
        assert len(calls) == 4  # One scout, then all three cases before selection.
        return dict(provisional_id='alternate', confirmation_required=True, content_sha256='screen')
    monkeypatch.setattr(native_risk, 'screen', screen)
    def prepare_confirmation(choice, worlds, target):
        assert worlds == [993,994]
        calls.append('confirm-frozen-pair')
    monkeypatch.setattr(native_risk, 'prepare_confirmation', prepare_confirmation)
    monkeypatch.setattr(native_risk, 'run_confirmation', lambda _: dict(passed=confirmed, content_sha256='confirmation'))
    centers = []
    def refine(bound_inputs, center):
        assert bound_inputs == inputs
        centers.append(center)
        # Callback ownership cannot mutate the active bound search in memory.
        bound_inputs['reference'] = 'callback-local-change'
        return None
    result = native_search.run(root, refine=refine)
    assert result['candidate']['id'] == ('alternate' if confirmed else 'baseline')
    assert result['root_label'] == ('80' if confirmed else '60')
    assert not result['execution_authority'] and not result['recommendation_eligible']
    with pytest.raises(FileExistsError): native_search.run(root, refine=refine)
    assert len(calls) == 5 and centers == ['alternate']
    assert read_sealed(root/'result.json') == result
