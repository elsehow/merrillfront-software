from copy import deepcopy
import json

import pytest

from . import joint, native_accounting, native_jobs, native_scenarios
from .identity import digest
from .test_joint import fixture
from .test_native_choice import result
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed, write


def cases(tmp_path):
    handoffs, request, roots = fixture()
    inputs = joint.bind(handoffs, request, roots, 'baseline')
    variants = {}
    for name, cost in [('lower', '80'), ('nominal', '100'), ('upper', '120')]:
        sources = {}
        for life in inputs['selected']:
            path = tmp_path/f'{name}-{life}.json'
            write(path, dict(schema_version=1, provenance=f'Synthetic {name} historical costs',
                usd_currency_cost_cad={'alice': cost},
                cad_cash={'bank': dict(cost_usd=cost, quantity='100')},
                broker_cash={'broker': dict(cad=dict(cost_usd=cost, quantity='100'))},
                securities={'broker': {'immutable_lots': ['unchanged']}},
                acquisition_history={'reported_through': '2026-10-02'},
                currency_treatment='individual_capital_usd', minimum_cash_usd='2000'))
            sources[life] = dict(path=str(path), sha256=sha(path))
        variants[name] = native_accounting.bind(inputs, sources)
    return variants


def change_source(inputs, update):
    source = inputs['jobs'][0]['opening_accounting']
    from pathlib import Path
    path = Path(source['path'])
    value = json.loads(path.read_text()); update(value); path.write_text(json.dumps(value))
    source['sha256'] = sha(path)
    inputs['inputs_id'] = digest({k:v for k,v in inputs.items() if k != 'inputs_id'})


def test_family_only_allows_declared_currency_costs_not_other_household_facts(tmp_path):
    variants = cases(tmp_path)
    original = deepcopy(variants)
    frame, declared = native_scenarios.family(variants, 'nominal')
    assert variants == original
    assert frame['request'] == variants['nominal']['request']
    assert len(declared['lower']['a']) == 3
    assert all(row['value'] == '80' for row in declared['lower']['a'])
    for update in (
        lambda e: e['cad_cash']['bank'].update(quantity='101'),
        lambda e: e['usd_currency_cost_cad'].update(bob='100'),
        lambda e: e.update(currency_treatment='unspecified'),
        lambda e: e['acquisition_history'].update(reported_through='2026-10-11'),
        lambda e: e['securities']['broker'].update(immutable_lots=[]),
    ):
        bad = deepcopy(original)
        path = tmp_path/'lower-a.json'; before = path.read_bytes()
        change_source(bad['lower'], update)
        with pytest.raises(ValueError, match='other than declared historical costs'):
            native_scenarios.family(bad, 'nominal')
        path.write_bytes(before)
    bad = deepcopy(variants); bad['upper']['jobs'][0]['trial']['params']['shared'][0]['held_stock'] = .4
    bad['upper']['inputs_id'] = digest({k:v for k,v in bad['upper'].items() if k != 'inputs_id'})
    with pytest.raises(ValueError, match='other than declared historical costs'):
        native_scenarios.family(bad, 'nominal')


@pytest.mark.parametrize('cost', ['NaN', 'Infinity', '-1', 100, None])
def test_currency_scenarios_require_explicit_finite_nonnegative_costs(tmp_path, cost):
    variants = cases(tmp_path)
    change_source(variants['lower'], lambda e: e['usd_currency_cost_cad'].update(alice=cost))
    with pytest.raises(ValueError, match='nonnegative decimal strings'):
        native_scenarios.family(variants, 'nominal')


def transport(tmp_path, monkeypatch):
    variants = cases(tmp_path)
    binary = tmp_path/'engine'; binary.write_text('synthetic transport test')
    settings = dict(market_deck='global-developed-with-housing', global_safe_asset='nominal-bill',
        sequencer='proportional', lifecycle_template=None, security_risk=None, tail_alpha=.1)
    calls = []
    def preflight(inputs, engine, settings, worlds, folder, **options):
        folder.mkdir()
        write(folder/'inputs.json', inputs)
        binding = seal(dict(engine=str(engine), settings=settings, world_ids=worlds,
            excluded_worlds=sorted(set(options['excluded_worlds'])), phase=options['phase'],
            inputs_id=inputs['inputs_id']))
        write(folder/'binding.json', binding)
        calls.append(folder.name)
        return binding
    def bound(folder):
        from pathlib import Path
        folder = Path(folder).resolve()
        return folder, read_sealed(folder/'binding.json'), json.loads((folder/'inputs.json').read_text())
    monkeypatch.setattr(native_jobs, 'preflight', preflight)
    monkeypatch.setattr(native_jobs, 'bound', bound)
    return variants, binary, settings, calls


def test_all_scenarios_preflight_before_any_world_and_changes_fail_closed(tmp_path, monkeypatch):
    variants, binary, settings, calls = transport(tmp_path, monkeypatch)
    root = tmp_path/'family'
    for worlds, budget in [([991,1000], 36), ([991,992], 35), ([991,992], True)]:
        with pytest.raises(ValueError):
            native_scenarios.prepare(variants, binary, settings, worlds, [1000], root,
                nominal='nominal', path_budget=budget)
        assert not root.exists() and not calls
    design = native_scenarios.prepare(variants, binary, settings, [991,992], [1000], root,
        nominal='nominal', path_budget=36)
    assert calls == ['lower', 'nominal', 'upper'] and design['path_evaluations'] == 36
    assert not list(root.rglob('started.json'))
    binding = read_sealed(root/'upper/binding.json'); binding['world_ids'] = [993,994]
    (root/'upper/binding.json').write_text(json.dumps(seal(binding)))
    monkeypatch.setattr(native_jobs, 'run', lambda _: pytest.fail('Changed family started a world'))
    with pytest.raises(ValueError, match='declared paired design'):
        native_scenarios.run(root)
    assert not list(root.rglob('started.json'))


def test_report_uses_native_choices_and_never_confirms_or_publishes(tmp_path, monkeypatch):
    variants, binary, settings, _ = transport(tmp_path, monkeypatch)
    root = tmp_path/'family'
    native_scenarios.prepare(variants, binary, settings, [991,992], [1000], root,
        nominal='nominal', path_budget=36)
    run_order = []
    def run(folder):
        from pathlib import Path
        folder = Path(folder)
        assert len(list(root.glob('*/binding.json'))) == 3
        run_order.append(folder.name)
        write(folder/'started.json', {})
    def compare(folder):
        path, binding, inputs = native_jobs.bound(folder)
        values = {life: dict(alternate=result(100, supported=path.name != 'lower'))
                  for life in inputs['selected']}
        return path, binding, inputs, seal(dict(case=path.name)), values
    monkeypatch.setattr(native_jobs, 'run', run)
    monkeypatch.setattr(native_scenarios.native_choice, 'compare_run', compare)
    choices = iter(['baseline', 'alternate', 'alternate'])
    def choose(binding, comparisons, reference):
        assert binding['engine'] == str(root/'finplan') and reference == 'baseline'
        assert set(comparisons) == set(variants['nominal']['selected'])
        return dict(provisional_id=next(choices), reason='invented selection rationale')
    monkeypatch.setattr(native_scenarios.native_choice, 'choose', choose)
    report = native_scenarios.run(root)
    assert run_order == ['lower', 'nominal', 'upper']
    assert report['cases']['lower']['provisional_id'] == 'baseline'
    assert report['cases']['nominal']['provisional_id'] == 'alternate'
    assert not report['same_provisional_choice'] and not report['independent_confirmation']
    assert not report['recommendation_eligible'] and not report['execution_authority']
    with pytest.raises(FileExistsError, match='already started'):
        native_scenarios.run(root)
    assert len(run_order) == 3
