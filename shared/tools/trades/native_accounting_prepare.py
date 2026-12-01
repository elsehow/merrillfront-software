"""Materialize native-validated evidence for the selected scenario inputs.

Rust checks opening custody and preserves supplied costs. This transport never
rewrites household identities or infers costs; it writes native-returned bytes.
Preparation creates no worlds and does not activate a recommendation.
"""
from copy import deepcopy
import hashlib
import json
import fcntl
from pathlib import Path

from . import native_accounting, native_jobs
from .identity import digest
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed, write


def opening_request(inputs):
    if (inputs.get('schema_version') != 1
            or inputs.get('kind') not in ('selected_life_joint_inputs', 'selected_life_policy_inputs')
            or digest({k: v for k, v in inputs.items() if k != 'inputs_id'}) != inputs.get('inputs_id')
            or inputs.get('recommendation_eligible') is not False
            or inputs.get('execution_authority') is not False
            or not inputs.get('selected') or inputs['selected'] != sorted(set(inputs['selected']))
            or [j['life'] for j in inputs['jobs']] != inputs['selected']
            or any('opening_accounting' in j for j in inputs['jobs'])):
        raise ValueError('Source preparation requires fresh bound selected-life inputs')
    if native_jobs.is_policy(inputs):
        openings = [j.get('opening') for j in inputs['jobs']]
        if openings[0] is None or any(o != openings[0] for o in openings):
            raise ValueError('Source preparation requires the same explicit opening snapshot')
        native_jobs.validate_opening(openings[0])
        request = openings[0]['request']
    else:
        request = inputs['request']
    return request


def configuration(value):
    """An explicitly supplied original plan and evidence, never guessed costs."""
    if value is None:
        return None
    if (not isinstance(value, dict) or set(value) != {'schema_version', 'plan', 'evidence'}
            or value['schema_version'] != 1):
        raise ValueError('Declare one native accounting source plan and evidence bundle')
    for key in ('plan', 'evidence'):
        if not isinstance(value[key], dict) or set(value[key]) != {'path', 'sha256'}:
            raise ValueError('Original accounting inputs require exact file identities')
        native_accounting.source(dict(opening_accounting=value[key]))
    return deepcopy(value)


def require_origin(sources, declared):
    """Published evidence must come from the configured original source."""
    declared = configuration(declared)
    sources = native_accounting.sources(sources)
    if declared is None or sources is None:
        raise ValueError('An explicit original accounting source is required')
    for source in sources.values():
        descriptor = source.get('preparation')
        if descriptor is None:
            raise ValueError('Published accounting lacks its original source preparation')
        raw = Path(descriptor['path']).read_bytes()
        if hashlib.sha256(raw).hexdigest() != descriptor['sha256']:
            raise ValueError('Accounting preparation changed while checking its origin')
        receipt = json.loads(raw)
        if (receipt.get('source_plan') != declared['plan']['path']
                or receipt.get('source_admission', {}).get('sha256') != declared['evidence']['sha256']
                or any(receipt['source_files'].get(declared[key]['path']) != declared[key]['sha256']
                       for key in ('plan', 'evidence'))):
            raise ValueError('Published accounting differs from the configured original source')
    return sources


def cached(inputs, binary, declared, directory, *, lifecycle_template=None):
    """Reuse zero-world preparation across spending rules, never across facts.

    The key binds custody inputs and target plans, not spending policy or world
    rosters. Each reuse checks the native dependency receipt; stale/incomplete
    entries are preserved for inspection rather than silently overwritten.
    """
    request = opening_request(inputs)
    declared = configuration(declared)
    if declared is None:
        raise ValueError('Source preparation requires an explicit source bundle')
    binary = Path(binary).resolve(strict=True)
    template = None if lifecycle_template is None else Path(lifecycle_template).resolve(strict=True)
    context = dict(schema_version=1, engine=dict(path=str(binary), sha256=sha(binary)),
        source=declared, opening_request_sha256=hashlib.sha256(native_jobs.canonical(request).encode()).hexdigest(),
        targets=[dict(life=j['life'], plan=str(Path(j['plan']).resolve(strict=True)),
                      plan_fingerprint=j['plan_fingerprint'], plan_sha256=sha(j['plan'])) for j in inputs['jobs']],
        lifecycle_template=None if template is None else dict(path=str(template), sha256=sha(template)))
    key = digest(context)
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    target = directory/key
    with (directory/f'{key}.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not target.exists():
            bound, receipt = prepare(inputs, binary, declared['plan']['path'], declared['evidence']['path'],
                                     target, lifecycle_template=template)
            write(target/'cache.json', seal(dict(context=context, receipt_sha256=sha(target/'receipt.json'))))
        elif not (target/'cache.json').exists():
            raise ValueError('Accounting preparation is incomplete; inspect the retained attempt')
        record = read_sealed(target/'cache.json')
        if record['context'] != context or record['receipt_sha256'] != sha(target/'receipt.json'):
            raise ValueError('Cached accounting preparation changed')
        receipt = read_sealed(target/'receipt.json')
        sources = require_origin(receipt['opening_accounting'], declared)
        if set(sources) != set(inputs['selected']):
            raise ValueError('Cached accounting preparation changed its selected lives')
        bound = native_accounting.bind(inputs, sources)
        if native_accounting.files(bound['jobs']) != receipt['source_files']:
            raise ValueError('Cached accounting preparation omitted a dependency')
        native = json.loads((target/'native.json').read_text())
        if (native['engine_sha256'] != context['engine']['sha256']
                or native['opening_request_sha256'] != context['opening_request_sha256']
                or any(native['targets'][j['life']]['plan'] != j['plan']
                       or native['targets'][j['life']]['plan_fingerprint'] != j['plan_fingerprint']
                       for j in context['targets'])):
            raise ValueError('Cached native preparation differs from the requested custody inputs')
        return bound, receipt


def prepare(inputs, binary, source_plan, evidence, directory, *, lifecycle_template=None):
    request = opening_request(inputs)
    binary, source_plan, evidence = (Path(p).resolve(strict=True) for p in (binary, source_plan, evidence))
    identities = {str(p): sha(p) for p in (binary, source_plan, evidence)}
    for job in inputs['jobs']:
        if not isinstance(job.get('plan_fingerprint'), str) or not Path(job['plan']).is_absolute():
            raise ValueError('Source preparation needs the bound native plan identities')
        target = Path(job['plan']).resolve(strict=True)
        identities[str(target)] = sha(target)
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=False)
    request_bytes = native_jobs.canonical(request).encode()
    (directory/'opening.json').write_bytes(request_bytes)
    args = [str(binary), 'prepare-accounting', '--source-plan', str(source_plan),
            '--evidence', str(evidence), '--opening-trades', str(directory/'opening.json')]
    if lifecycle_template is not None:
        template = Path(lifecycle_template).resolve(strict=True)
        identities[str(template)] = sha(template)
        args.extend(['--lifecycle-template', str(template)])
    for job in inputs['jobs']:
        args.extend(['--target', f"{job['life']}={job['plan']}"])
    native_jobs.invoke(args, directory/'native.json')
    result = json.loads((directory/'native.json').read_text())
    if (result.get('schema_version') != 1 or result.get('kind') != 'selected_life_accounting_preparation'
            or result.get('engine_sha256') != identities[str(binary)]
            or result.get('source_plan') != str(source_plan)
            or result.get('source_admission', {}).get('sha256') != identities[str(evidence)]
            or result.get('opening_request_sha256') != hashlib.sha256(request_bytes).hexdigest()
            or result.get('scope') != 'opening_custody_and_account_contracts'
            or result.get('worlds_generated') != 0 or result.get('independently_verified') is not False
            or result.get('recommendation_eligible') is not False or result.get('execution_authority') is not False
            or set(result.get('targets', {})) != set(inputs['selected'])):
        raise ValueError('Native accounting preparation differs from the requested inputs')
    pending = []
    for index, job in enumerate(inputs['jobs']):
        target = result['targets'][job['life']]
        if (target.get('plan') != str(Path(job['plan']).resolve()) or target.get('plan_fingerprint') != job['plan_fingerprint']
                or not isinstance(target.get('evidence_json'), str)):
            raise ValueError('Prepared accounting differs from the selected native plan')
        data = target['evidence_json'].encode()
        if hashlib.sha256(data).hexdigest() != target.get('sha256'):
            raise ValueError('Prepared accounting bytes differ from native receipt')
        pending.append((job['life'], directory/f'life-{index:03d}.json', data, target['sha256']))
    if any(sha(p) != expected for p, expected in identities.items()):
        raise ValueError('Source inputs changed during native accounting preparation')
    # Native dependency discovery is shared with the plan fingerprint. Python
    # must not maintain another list of financial/report/template inputs.
    dependency_files = result.get('source_files', {})
    if not isinstance(dependency_files, dict):
        raise ValueError('Native accounting preparation omitted its dependency files')
    normalized = {str(Path(p).resolve()): expected for p, expected in dependency_files.items()}
    if any(normalized.get(path) != expected for path, expected in identities.items()):
        raise ValueError('Native accounting preparation omitted a source identity')
    provenance = dict(path=str(directory/'native.json'), sha256=sha(directory/'native.json'))
    native_accounting.preparation_files(dict(sha256=pending[0][3], preparation=provenance))
    sources = {}
    for life, path, data, expected in pending:
        with path.open('xb') as stream:
            stream.write(data)
        sources[life] = dict(path=str(path), sha256=expected, preparation=deepcopy(provenance))
    bound = native_accounting.bind(inputs, sources)
    receipt = seal(dict(schema_version=1, kind='materialized_native_accounting',
        original_inputs_id=inputs['inputs_id'], inputs_id=bound['inputs_id'],
        native_sha256=sha(directory/'native.json'), source_files=native_accounting.files(bound['jobs']),
        missing_source_files=deepcopy(result['missing_source_files']),
        opening_accounting=deepcopy(sources), worlds_generated=0,
        recommendation_eligible=False, execution_authority=False))
    write(directory/'receipt.json', receipt)
    return bound, receipt
