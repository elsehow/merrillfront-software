from copy import deepcopy
import hashlib
import json

import pytest

from . import native_accounting_prepare as preparation, native_jobs
from .test_native_accounting import fixture


def setup(tmp_path, monkeypatch, change=None):
    inputs, source, _ = fixture(tmp_path)
    binary = tmp_path/'finplan'
    binary.write_text('synthetic executable identity')
    plan = tmp_path/'source.yaml'
    plan.write_text('synthetic plan')
    for job in inputs['jobs']:
        job['plan'] = str(plan)
    inputs['inputs_id'] = native_jobs.digest({k: v for k, v in inputs.items() if k != 'inputs_id'})
    seen = []
    def invoke(args, output):
        seen.append(args)
        request = (output.parent/'opening.json').read_bytes()
        # Native payload is opaque to Python, including whitespace.
        payload = '{ "native_costs": "unchanged" }\n'
        result = dict(schema_version=1, kind='selected_life_accounting_preparation',
            engine_sha256=preparation.sha(binary), source_plan=str(plan),
            source_admission=dict(sha256=source['sha256']),
            opening_request_sha256=hashlib.sha256(request).hexdigest(),
            scope='opening_custody_and_account_contracts', worlds_generated=0,
            independently_verified=False, recommendation_eligible=False, execution_authority=False,
            source_files={str(p.resolve()):preparation.sha(p) for p in
                          [binary, plan, tmp_path/'source.json', output.parent/'opening.json']},
            missing_source_files=[str((tmp_path/'optional-template.yaml').resolve())],
            targets={'a':dict(plan=str(plan), plan_fingerprint=inputs['jobs'][0]['plan_fingerprint'],
                evidence_json=payload, sha256=hashlib.sha256(payload.encode()).hexdigest())})
        if change:
            change(result)
        output.write_text(json.dumps(result))
    monkeypatch.setattr(native_jobs, 'invoke', invoke)
    def run(value=None):
        return preparation.prepare(inputs if value is None else value, binary, plan,
            source['path'], tmp_path/'prepared')
    return inputs, run, seen


def declared_source(tmp_path):
    return dict(schema_version=1, **{key:dict(path=str((tmp_path/name).resolve()),
        sha256=preparation.sha(tmp_path/name)) for key,name in
        [('plan','source.yaml'),('evidence','source.json')]})


def test_preparation_cache_reuses_custody_across_spending_rules_and_revokes_parents(tmp_path, monkeypatch):
    from . import native_accounting
    inputs, _, seen = setup(tmp_path, monkeypatch)
    declared = declared_source(tmp_path)
    def get(value):
        return preparation.cached(value, tmp_path/'finplan', declared, tmp_path/'cache')
    original, receipt = get(inputs)
    changed = deepcopy(inputs)
    changed['jobs'][0]['trial']['params']['spending'] = 'planned_spending'
    changed['inputs_id'] = native_jobs.digest({k:v for k,v in changed.items() if k != 'inputs_id'})
    second, reused = get(changed)
    assert len(seen) == 1 and receipt == reused
    assert original['inputs_id'] != second['inputs_id']
    assert native_accounting.from_jobs(original['jobs']) == native_accounting.from_jobs(second['jobs'])
    assert preparation.require_origin(receipt['opening_accounting'], declared) == receipt['opening_accounting']
    # The configured plan/evidence have not changed, but a new optional native
    # input still revokes preparation without doing another calculation.
    (tmp_path/'optional-template.yaml').write_text('new template')
    with pytest.raises(ValueError,match='changed after binding'):
        get(inputs)
    assert len(seen) == 1


def test_changed_opening_gets_its_own_preparation_and_incomplete_entries_do_not_retry(tmp_path, monkeypatch):
    inputs, _, seen = setup(tmp_path, monkeypatch)
    declared = declared_source(tmp_path)
    def get(value):
        return preparation.cached(value, tmp_path/'finplan', declared, tmp_path/'cache')
    _, first = get(inputs)
    changed = deepcopy(inputs)
    changed['jobs'][0]['opening']['request']['candidates'][0]['fees_usd'] = 1
    changed['inputs_id'] = native_jobs.digest({k:v for k,v in changed.items() if k != 'inputs_id'})
    _, second = get(changed)
    assert len(seen) == 2 and first != second
    from pathlib import Path
    native = Path(second['opening_accounting']['a']['preparation']['path'])
    (native.parent/'cache.json').unlink()
    with pytest.raises(ValueError,match='incomplete'):
        get(changed)
    assert len(seen) == 2


def test_only_native_bytes_materialize_and_bind_selected_lives(tmp_path, monkeypatch):
    inputs, run, seen = setup(tmp_path, monkeypatch)
    original = deepcopy(inputs)
    bound, receipt = run()
    assert inputs == original
    assert bound['inputs_id'] != original['inputs_id']
    assert receipt['inputs_id'] == bound['inputs_id']
    assert not receipt['execution_authority'] and receipt['worlds_generated'] == 0
    assert (tmp_path/'prepared'/'life-000.json').read_bytes() == b'{ "native_costs": "unchanged" }\n'
    assert seen[0][1] == 'prepare-accounting'
    assert '--target' in seen[0] and '--trial' not in seen[0]
    with pytest.raises(FileExistsError):
        run()


@pytest.mark.parametrize('change', [
    lambda r: r.update(engine_sha256='0'*64),
    lambda r: r.update(opening_request_sha256='0'*64),
    lambda r: r.update(worlds_generated=1),
    lambda r: r.update(independently_verified=True),
    lambda r: r.update(execution_authority=True),
    lambda r: r.update(targets={}),
    lambda r: r['source_admission'].update(sha256='0'*64),
    lambda r: r['targets']['a'].update(plan_fingerprint='0'*64),
    lambda r: r['targets']['a'].update(sha256='0'*64),
    lambda r: r.update(source_files={}),
    lambda r: r.update(source_files=None),
    lambda r: r.update(missing_source_files=None),
])
def test_mismatched_native_receipt_never_materializes_sources(tmp_path, monkeypatch, change):
    _, run, _ = setup(tmp_path, monkeypatch, change)
    with pytest.raises(ValueError):
        run()
    assert not (tmp_path/'prepared'/'life-000.json').exists()
    assert not (tmp_path/'prepared'/'receipt.json').exists()


def test_missing_opening_or_changed_input_rejected_before_native_invocation(tmp_path, monkeypatch):
    inputs, run, seen = setup(tmp_path, monkeypatch)
    inputs['jobs'][0].pop('opening')
    with pytest.raises(ValueError, match='fresh bound'):
        run()
    inputs['inputs_id'] = native_jobs.digest({k: v for k, v in inputs.items() if k != 'inputs_id'})
    with pytest.raises(ValueError, match='explicit opening'):
        run()
    assert seen == [] and not (tmp_path/'prepared').exists()


def test_filesystem_alias_preserves_the_original_policy_path(tmp_path, monkeypatch):
    inputs, run, _ = setup(tmp_path, monkeypatch)
    alias = tmp_path/'alias.yaml'
    alias.symlink_to(tmp_path/'source.yaml')
    inputs['jobs'][0]['plan'] = str(alias)
    inputs['inputs_id'] = native_jobs.digest({k: v for k, v in inputs.items() if k != 'inputs_id'})
    bound, _ = run()
    assert bound['jobs'][0]['plan'] == str(alias)


@pytest.mark.parametrize('changed', ['source.json', 'source.yaml', 'finplan', 'optional-template.yaml',
                                   'prepared/native.json', 'prepared/opening.json'])
def test_original_dependencies_revoke_derived_evidence_even_when_its_bytes_are_unchanged(tmp_path, monkeypatch, changed):
    from . import native_accounting
    _, run, seen = setup(tmp_path, monkeypatch)
    bound, receipt = run()
    job = bound['jobs'][0]
    source = job['opening_accounting']
    derived = preparation.sha(source['path'])
    files = native_accounting.files(bound['jobs'])
    assert receipt['source_files'] == files
    assert files[str((tmp_path/'source.json').resolve())] == preparation.sha(tmp_path/'source.json')
    assert files[source['preparation']['path']] == source['preparation']['sha256']
    assert receipt['inputs_id'] == bound['inputs_id']
    path = tmp_path/changed
    path.write_bytes((path.read_bytes() if path.exists() else b'')+b'\n')
    with pytest.raises(ValueError, match='changed after binding'):
        native_accounting.source(job)
    assert preparation.sha(source['path']) == derived
    assert len(seen) == 1  # Detecting stale evidence never repeats preparation or MC.
