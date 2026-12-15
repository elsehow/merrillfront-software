"""Bound, sequential native evaluation of household policies and joint proposals.

No economic ranking or publication. Preflight generates zero worlds. Execution
uses small independent processes and exports only complete, audited paired
outcomes through the shared native adapter. Personal lives remain separate.
"""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import subprocess

from .identity import digest
from . import native_market, native_accounting
from tools.comparison import batches, joint_native, native_audit
from tools.comparison.contract import seal
from tools.comparison.study import read_sealed, write


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def partition(worlds, size=8, *, maximum=256):
    if (not 2 <= size <= 8 or len(worlds) < 2 or len(worlds) > maximum
            or worlds != sorted(set(worlds))
            or any(type(w) is not int or not 0 <= w < 2**64 for w in worlds)):
        raise ValueError(f'Use 2–{maximum} distinct ordered uint64 worlds and batches of 2–8')
    result = [worlds[i:i+size] for i in range(0, len(worlds), size)]
    if len(result[-1]) == 1:
        if len(result[-2]) < 3:
            raise ValueError('A two-world batch cannot leave a singleton')
        result[-1].insert(0, result[-2].pop())
    return result


def command(binary, job, directory, settings, *, policy_only=False):
    required = {'sequencer', 'lifecycle_template', 'security_risk', 'tail_alpha'}
    dated = native_market.job(job)
    required |= {'market_inputs'} if dated is not None else {'market_deck', 'global_safe_asset'}
    if set(settings) != required or settings['sequencer'] not in ('proportional', 'tax-aware'):
        raise ValueError('Declare the complete native market, tax and risk settings')
    if dated is not None and (not isinstance(settings['market_inputs'], str)
            or str(Path(settings['market_inputs']).resolve()) != dated['manifest']['path']):
        raise ValueError('Market setting differs from the exported native manifest')
    if dated is None and settings['market_deck'] not in ('v7-historical', 'global-developed', 'global-developed-with-housing'):
        raise ValueError('Unsupported native market deck')
    if dated is None and settings['global_safe_asset'] not in ('nominal-bill', 'real-tips'):
        raise ValueError('Unsupported native safe asset')
    if type(settings['tail_alpha']) not in (int, float) or not 0 < settings['tail_alpha'] < 1:
        raise ValueError('Explicit native essential-tail probability required')
    args = [str(binary), 'score', '--plan', job['plan'], '--trial', str(directory/'trial.json'),
        '--emit_per_path', '--per_path_csv', str(directory/'scores.csv')]
    if policy_only:
        args.extend(['--emit_path_outcomes', '--emit_monthly_profile',
                     '--monthly_profile_per_path_csv', str(directory/'monthly.csv')])
        if job.get('opening') is not None:
            args.extend(['--opening_trades', str(directory/'trades.json'),
                         '--opening_arm', job['opening']['candidate_id'],
                         '--offline_conditional_comparison'])
    else:
        args.extend(['--opening_trades', str(directory/'trades.json'),
            '--conditional_policies', str(directory/'policies.json'), '--offline_conditional_comparison',
            '--opening_audit_dir', str(directory/'audit')])
    if native_accounting.source(job) is not None:
        if policy_only and job.get('opening') is None:
            raise ValueError('Accounting evidence requires explicit opening holdings')
        args.extend(['--opening_accounting', str(directory/'accounting.json')])
    elif (job.get('opening') or {}).get('kind') == 'current_holdings':
        raise ValueError('Current holdings require explicit native accounting evidence')
    for key, value in settings.items():
        if value is not None and key != 'tail_alpha':
            args.extend(['--'+key, str(value)])
    reference = reference_source(job)
    if reference is not None:
        if policy_only and job.get('opening') is None:
            raise ValueError('Quote-reference refresh requires explicit opening holdings')
        args.extend(['--reference_refresh', reference['path'], '--reference_refresh_sha256', reference['sha256']])
    return args


def reference_source(job):
    """Bind an explicitly selected artifact; native admission owns eligibility."""
    value = job.get('reference_refresh')
    if value is None:
        return None
    if (not isinstance(value, dict) or set(value) != {'path', 'sha256'}
            or not isinstance(value['path'], str) or not native_market.digest(value['sha256'])
            or str(Path(value['path']).resolve()) != value['path']
            or native_audit.sha(value['path']) != value['sha256']):
        raise ValueError('Retained reference source changed or lacks an exact identity')
    return value


def invoke(args, output):
    # Never retain a whole native run's JSON output in subprocess memory.
    # Use several local cores; an explicit caller limit remains authoritative.
    # Only one small batch runs at once, keeping memory bounded.
    workers = os.environ.get('RAYON_NUM_THREADS', str(min(6, os.cpu_count() or 1)))
    if not workers.isdecimal() or int(workers) < 1:
        raise ValueError('RAYON_NUM_THREADS must be a positive integer')
    error_path = Path(output).with_suffix('.stderr.log')
    with Path(output).open('x') as stream, error_path.open('x') as errors:
        process = subprocess.run(args, stdout=stream, stderr=errors, text=True,
            timeout=1800, env={**os.environ, 'RAYON_NUM_THREADS': workers})
    if process.returncode:
        with error_path.open('rb') as errors:
            errors.seek(max(0, error_path.stat().st_size - 2000))
            detail = errors.read().decode(errors='replace')
        raise ValueError(f'Native household evaluation failed (exit {process.returncode}): '
                         + detail)


def rows(path):
    return native_audit.output_rows(path)


def staged_inputs(job, request, worlds, tail_alpha):
    if set(job['trial']) != {'strategy', 'params'} or job['trial']['strategy'] != 'conditional-plan':
        raise ValueError('The prepared trial must not preselect worlds or another strategy')
    files = dict(trial=dict(job['trial'], seeds=worlds, tail_alpha=tail_alpha))
    if request is not None:
        files.update(trades=request, policies=job['conditional_policies'])
    elif 'conditional_policies' in job:
        raise ValueError('Standalone policy cannot contain opening alternatives')
    elif job.get('opening') is not None:
        files['trades'] = job['opening']['request']
    return files


def stage(directory, job, request, worlds, tail_alpha):
    files = staged_inputs(job, request, worlds, tail_alpha)
    directory.mkdir(parents=True, exist_ok=False)
    for name, value in files.items():
        (directory/f'{name}.json').write_text(canonical(value))
    native_accounting.stage(directory, job)


def policy_inputs(exported, *, opening=None, reference_refreshes=None):
    """Transport a policy with published trades or explicit current holdings."""
    if opening is not None:
        validate_opening(opening)
    if reference_refreshes is not None and opening is None:
        raise ValueError('Quote-reference refresh requires explicit opening holdings')
    if (exported.get('kind') != 'conditional_native_policy_inputs'
            or exported.get('schema_version') != 1
            or exported.get('recommendation_eligible') is not False
            or not exported.get('bundle_sha256') or not exported.get('policies')):
        raise ValueError('Complete native policy export required')
    jobs = []
    market = native_market.exported(exported)
    for policy in sorted(exported['policies'], key=lambda p: p['life']):
        if (policy['strategy'] != 'conditional-plan'
                or policy['params'].get('schema_version') != 2
                or not policy['params'].get('accounting')
                or policy['params'].get('own_source') != dict(path=policy['plan'], fingerprint=policy['plan_fingerprint'])):
            raise ValueError('Native policy must retain its nominal accounting and source')
        jobs.append(dict(life=policy['life'], plan=policy['plan'], plan_fingerprint=policy['plan_fingerprint'],
                         trial=dict(strategy=policy['strategy'], params=deepcopy(policy['params']))))
        if opening is not None:
            jobs[-1]['opening'] = deepcopy(opening)
        if reference_refreshes is not None:
            if policy['params'].get('accounted_reference') is not True or policy['life'] not in reference_refreshes:
                raise ValueError('Every refreshed life requires its explicitly selected native reference')
            jobs[-1]['reference_refresh'] = deepcopy(reference_refreshes[policy['life']])
            reference_source(jobs[-1])
        if market is not None:
            jobs[-1]['market_inputs'] = deepcopy(market)
    selected = [j['life'] for j in jobs]
    if len(set(selected)) != len(selected):
        raise ValueError('Duplicate personal life in native policy export')
    if reference_refreshes is not None and set(reference_refreshes) != set(selected):
        raise ValueError('Retained references differ from the selected lives')
    result = dict(schema_version=1, kind='selected_life_policy_inputs', selected=selected,
        jobs=jobs, bundle_sha256=exported['bundle_sha256'], export_sha256=digest(exported),
        personal_life_probabilities=None, recommendation_eligible=False, execution_authority=False)
    if market is not None:
        result['market_inputs'] = deepcopy(market)
    result['inputs_id'] = digest(result)
    return result


def is_policy(inputs):
    return inputs.get('kind') == 'selected_life_policy_inputs'


def validate_opening(opening):
    """Validate transport identity; native admission owns all financial checks."""
    if opening.get('kind') == 'current_holdings':
        request = opening.get('request')
        required = {'schema_version', 'account', 'as_of', 'source_revision',
                    'cash_usd', 'cad_per_usd', 'lots', 'candidates'}
        if (set(opening) != {'kind', 'snapshot_sha256', 'candidate_id', 'request'}
                or not isinstance(request, dict) or set(request) != required
                or request['schema_version'] != 2 or request['candidates'] != []
                or opening['candidate_id'] != 'hold'
                or opening['snapshot_sha256'] != hashlib.sha256(canonical(request).encode()).hexdigest()):
            raise ValueError('Current holdings require an exact snapshot with no proposed trades')
        return
    if (set(opening) != {'recommendation_id', 'candidate_id', 'request'}
            or not isinstance(opening['recommendation_id'], str)
            or len(opening['recommendation_id']) != 64
            or any(c not in '0123456789abcdef' for c in opening['recommendation_id'])):
        raise ValueError('A published recommendation identity and exact opening request are required')
    candidates = opening['request'].get('candidates', [])
    if (len(candidates) != 1 or candidates[0].get('id') != opening['candidate_id']
            or candidates[0].get('cash_topup_usd', 0) != 0):
        raise ValueError('A recommendation trajectory requires exactly its executable basket')


def current_holdings(request):
    """Bind supplied holdings/quotes unchanged; never fabricate a recommendation."""
    opening = dict(kind='current_holdings', candidate_id='hold', request=deepcopy(request),
                   snapshot_sha256=hashlib.sha256(canonical(request).encode()).hexdigest())
    validate_opening(opening)
    return opening


def opening_receipt(row, job):
    opening = job.get('opening')
    if opening is None:
        return None
    validate_opening(opening)
    request = opening['request']
    candidate = (dict(id='hold', sales=[], buys=[], fees_usd=0.)
                 if opening.get('kind') == 'current_holdings' else dict(request['candidates'][0]))
    candidate.setdefault('cash_topup_usd', 0)
    receipt = row.get('opening_trade')
    if (not isinstance(receipt, dict) or receipt.get('id') != opening['candidate_id']
            or receipt.get('candidate') != candidate
            or receipt.get('request_sha256') != hashlib.sha256(canonical(request).encode()).hexdigest()
            or receipt.get('source_revision') != request['source_revision']
            or receipt.get('as_of') != request['as_of']):
        raise ValueError('Native opening differs from the declared holdings or basket')
    return receipt


def validate_job(rows, inputs, worlds, job):
    native_market.validation(rows, job)
    native_accounting.validation(rows, job)
    expected_reference = reference_source(job)
    for row in rows:
        refresh = row['provenance']['decision'].get('reference_refresh')
        if ((refresh is None) != (expected_reference is None)
                or (refresh is not None and refresh.get('source') != expected_reference)):
            raise ValueError('Native reference refresh differs from the requested retained artifact')
    if is_policy(inputs):
        if len(rows) != 1:
            raise ValueError('Exactly one standalone policy receipt required')
        native_audit.policy_validation(rows[0], worlds, opening_trade=opening_receipt(rows[0], job))
        decision = rows[0]['provenance']['decision']
        if any(decision[key] != job['trial'][key] for key in ('strategy', 'params')):
            raise ValueError('Native validation differs from the requested policy')
        return {}
    return designs(rows, inputs['request'], inputs['reference'], worlds)


def baseline_audit(directory, validation, inputs, worlds):
    """Audit the original hold and one executable baseline without ranking them."""
    reference = inputs['reference']
    if [c['id'] for c in inputs['request']['candidates']] != [reference]:
        raise ValueError('Missing paired designs for multiple executable baskets')
    declared = validation[0]['provenance']['decision']['joint_intervention']['set_sha256']
    design = dict(reference='hold', candidate=reference, request=inputs['request'], world_ids=worlds,
                  audit_baseline=True, scenario_inputs=dict(conditional_policy_set_sha256=declared))
    template = joint_native.template(validation, design)
    audit = native_audit.audit(directory, design, validation)
    packet = joint_native.export(directory, design, template)
    return dict(audit=audit, packet_sha256=packet['content_sha256'])


def designs(validation, request, reference, worlds):
    candidate_ids = [c['id'] for c in request['candidates']]
    if reference not in candidate_ids:
        raise ValueError('Joint evaluation requires a declared reference basket')
    expected = ['hold', *candidate_ids]
    if [r['opening_trade']['id'] for r in validation] != expected:
        raise ValueError('Native preflight returned different or duplicate baskets')
    native_audit.selected_validation(validation, expected)
    for row in validation:
        if row['opening_trade'] != row['provenance']['decision']['opening_trade']:
            raise ValueError('Native preflight opening differs from its receipt')
    receipt = validation[0]['provenance']
    result = {}
    for candidate in request['candidates']:
        if candidate['id'] == reference:
            continue
        design = dict(reference=reference, candidate=candidate['id'], request=request, world_ids=worlds,
            scenario_inputs=dict(conditional_policy_set_sha256=
                receipt['decision']['joint_intervention']['set_sha256']))
        joint_native.template(validation, design)
        result[candidate['id']] = design
    return result


def preflight(inputs, binary, settings, worlds, destination, *, phase, excluded_worlds, batch_size=8):
    """Bind all jobs before any evaluation; never inspect or sample reserved futures."""
    if phase not in ('synthetic', 'exploration', 'confirmation'):
        raise ValueError('Explicit evaluation phase required')
    policy_only = is_policy(inputs)
    partitions = partition(worlds, batch_size, maximum=1000 if policy_only else 256)
    if set(worlds).intersection(excluded_worlds):
        raise ValueError('Requested worlds overlap the excluded/reserved inventory')
    if (digest({k:v for k,v in inputs.items() if k != 'inputs_id'}) != inputs.get('inputs_id')
            or inputs.get('schema_version') != 1
            or inputs.get('kind') not in ('selected_life_joint_inputs', 'selected_life_policy_inputs')
            or inputs.get('execution_authority') is not False
            or inputs.get('recommendation_eligible') is not False
            or not inputs.get('selected') or inputs['selected'] != sorted(set(inputs['selected']))
            or [j['life'] for j in inputs['jobs']] != inputs['selected']):
        raise ValueError('Changed or unsupported selected-life native inputs')
    if policy_only and ('request' in inputs or 'broker_proposals' in inputs
                        or any('conditional_policies' in job for job in inputs['jobs'])):
        raise ValueError('Standalone policies cannot contain brokerage interventions')
    if policy_only:
        openings = [job.get('opening') for job in inputs['jobs']]
        if any(opening != openings[0] for opening in openings):
            raise ValueError('All selected lives must evaluate the same published opening')
        if openings[0] is not None:
            validate_opening(openings[0])
    binary = Path(binary).resolve()
    settings = deepcopy(settings)
    for key in ('security_risk', 'lifecycle_template', 'market_inputs'):
        if settings.get(key) is not None:
            settings[key] = str(Path(settings[key]).resolve())
    # Validate command/settings before creating any output.
    command(binary, inputs['jobs'][0], Path('.'), settings, policy_only=policy_only)
    market = inputs.get('market_inputs')
    if any(native_market.job(job) != market for job in inputs['jobs']):
        raise ValueError('Selected lives must retain one declared native market receipt')
    market_sources = native_market.files(market)
    accounting_sources = native_accounting.files(inputs['jobs'])
    reference_sources = {}
    for job in inputs['jobs']:
        reference = reference_source(job)
        if reference is not None:
            reference_sources[reference['path']] = reference['sha256']
    root = Path(destination).resolve()
    root.mkdir(parents=True, exist_ok=False)
    write(root/'inputs.json', inputs)
    executable = None
    engine_sha256 = native_audit.sha(binary)
    if inputs.get('broker_proposals') is not None:
        # Use the same native mandate/restriction checks as the old boundary.
        # No Python recreation of cash, bond, lot or allocation arithmetic.
        invoke([str(binary), 'trade-recommend', '--input', str(root/'inputs.json'),
                '--validate-only', '--joint-inputs'], root/'executable.json')
        report = json.loads((root/'executable.json').read_text())
        if (report.get('kind') != 'joint_executable_validation' or report.get('valid') is not True
                or report.get('execution_authority') is not False
                or report.get('executable_sha256') != engine_sha256
                or set(report['candidates']) != {c['id'] for c in inputs['request']['candidates']}):
            raise ValueError('Native executable validation differs from the joint baskets')
        executable = dict(path='executable.json', sha256=native_audit.sha(root/'executable.json'))
    sources = {str(binary): engine_sha256}
    sources.update(market_sources)
    sources.update(accounting_sources)
    sources.update(reference_sources)
    from tools.comparison import native
    support = [*Path(native.__file__).parent.glob('*.py'),
               *Path(__file__).parent.glob('native_*.py'), Path(__file__).with_name('identity.py'),
               Path(__file__).with_name('property_evidence.py')]
    for path in support:
        sources[str(path.resolve())] = native_audit.sha(path)
    sources.update({settings[k]: native_audit.sha(settings[k]) for k in ('security_risk', 'lifecycle_template') if settings[k]})
    jobs = []
    for index, job in enumerate(inputs['jobs']):
        folder = root/f'life-{index:03d}'
        stage(folder, job, inputs.get('request'), worlds, settings['tail_alpha'])
        args = command(binary, job, folder, settings, policy_only=policy_only)
        invoke([*args, '--validate_only'], folder/'validation.jsonl')
        native_accounting.check_staged(folder, job)
        validation = rows(folder/'validation.jsonl')
        pairs = validate_job(validation, inputs, worlds, job)
        if any(r['provenance']['engine']['executable_sha256'] != sources[str(binary)] for r in validation):
            raise ValueError('Native engine differs from the requested executable')
        jobs.append(dict(life=job['life'], folder=folder.name, designs=pairs,
                         validation_sha256=native_audit.sha(folder/'validation.jsonl')))
    if any(native_audit.sha(path) != value for path,value in sources.items()):
        raise ValueError('Native engine or declared settings changed during preflight')
    binding = seal(dict(schema_version=1, kind='selected_life_native_evaluation', inputs_id=inputs['inputs_id'],
        engine=str(binary), settings=settings, sources=sources, phase=phase, world_ids=worlds,
        excluded_worlds=sorted(set(excluded_worlds)), batches=partitions, jobs=jobs,
        executable_validation=executable,
        recommendation_eligible=False, execution_authority=False))
    write(root/'binding.json', binding)
    return binding


def bound(destination):
    """Read and verify a complete preflight without generating any worlds."""
    root = Path(destination).resolve()
    binding = read_sealed(root/'binding.json')
    inputs = json.loads((root/'inputs.json').read_text())
    if (binding.get('kind') != 'selected_life_native_evaluation'
            or inputs.get('inputs_id') != binding['inputs_id']
            or digest({k:v for k,v in inputs.items() if k != 'inputs_id'}) != binding['inputs_id']):
        raise ValueError('Evaluation inputs changed after preflight')
    check_executable(root, binding, inputs)
    partition(binding['world_ids'], maximum=1000 if is_policy(inputs) else 256)
    if (any(not 2 <= len(batch) <= 8 for batch in binding['batches'])
            or [w for batch in binding['batches'] for w in batch] != binding['world_ids']
            or set(binding['world_ids']).intersection(binding['excluded_worlds'])):
        raise ValueError('Evaluation batches differ from the bound roster')
    if any(native_audit.sha(path) != value for path,value in binding['sources'].items()):
        raise ValueError('Native engine or settings changed after binding')
    if any(binding['sources'].get(path) != expected for path, expected in native_market.files(inputs.get('market_inputs')).items()):
        raise ValueError('Native binding omitted a dated market source')
    if any(binding['sources'].get(path) != expected for path, expected in native_accounting.files(inputs['jobs']).items()):
        raise ValueError('Native binding omitted an accounting source')
    if (not inputs['selected'] or inputs['selected'] != sorted(set(inputs['selected']))
            or [job['life'] for job in inputs['jobs']] != inputs['selected']):
        raise ValueError('Selected-life preflight membership changed')
    for index, (job, record) in enumerate(zip(inputs['jobs'], binding['jobs'], strict=True)):
        if native_market.job(job) != inputs.get('market_inputs'):
            raise ValueError('Bound job differs from the selected native market')
        folder = root/record['folder']
        if (record['folder'] != f'life-{index:03d}' or record['life'] != job['life']
                or native_audit.sha(folder/'validation.jsonl') != record['validation_sha256']):
            raise ValueError('Selected-life preflight changed')
        files = staged_inputs(job, inputs.get('request'), binding['world_ids'], binding['settings']['tail_alpha'])
        if any(json.loads((folder/f'{name}.json').read_text()) != value for name,value in files.items()):
            raise ValueError('Staged native inputs changed after preflight')
        native_accounting.check_staged(folder, job)
        native_market.validation(rows(folder/'validation.jsonl'), job)
        native_accounting.validation(rows(folder/'validation.jsonl'), job)
    return root, binding, inputs


def retain_execution_tax_files(root, validation, completed):
    """Bind actual exported queues to completed batches before publication."""
    return [dict(directory=str(batch.relative_to(root)), world_ids=worlds,
        files_sha256={f'audit/tax.{row["opening_trade"]["id"]}.json': native_audit.sha(
            batch/'audit'/f'tax.{row["opening_trade"]["id"]}.json') for row in validation})
        for batch, worlds in completed]


def run(destination):
    """Explicit expensive operation. No partial analysis, retries or implicit MC."""
    if (Path(destination)/'started.json').exists():
        raise FileExistsError('Native evaluation already started; preserve the bound attempt')
    root, binding, inputs = bound(destination)
    policy_only = is_policy(inputs)
    # Exclusive marker: failed or interrupted work is retained for diagnosis.
    write(root/'started.json', dict(binding_sha256=binding['content_sha256']))
    outputs = {}
    execution_tax_files = {}
    baseline_audits = {}
    for job, record in zip(inputs['jobs'], binding['jobs'], strict=True):
        folder = root/record['folder']
        if record['life'] != job['life'] or native_audit.sha(folder/'validation.jsonl') != record['validation_sha256']:
            raise ValueError('Selected-life preflight changed')
        validation = rows(folder/'validation.jsonl')
        completed = []
        for index, worlds in enumerate(binding['batches']):
            if any(native_audit.sha(path) != value for path,value in binding['sources'].items()):
                raise ValueError('Native engine or settings changed after binding')
            batch = folder/f'batch-{index:04d}'
            stage(batch, job, inputs.get('request'), worlds, binding['settings']['tail_alpha'])
            args = command(binding['engine'], job, batch, binding['settings'], policy_only=policy_only)
            native_accounting.check_staged(batch, job)
            invoke([*args, '--validate_only'], batch/'validation.jsonl')
            actual = rows(batch/'validation.jsonl')
            validate_job(actual, inputs, worlds, job)
            for a, b in zip(actual, validation, strict=True):
                batches.compatible_receipt(a['provenance'], b['provenance'],
                                           single_opening=policy_only and job.get('opening') is not None)
            native_accounting.check_staged(batch, job)
            invoke(args, batch/'score.jsonl')
            native_accounting.check_staged(batch, job)
            # Completed provenance lives beside the native CSV, not in the
            # compact score rows. The shared audit below compares that entire
            # receipt (including accounting evidence) to this admission.
            if policy_only:
                write(batch/'audit.json', native_audit.audit_policy(batch, actual[0], worlds,
                    opening_trade=opening_receipt(actual[0], job)))
            elif not record['designs']:
                audit = baseline_audit(batch, actual, inputs, worlds)
                baseline_audits.setdefault(job['life'], []).append(audit)
            for design in record['designs'].values():
                native_audit.audit(batch, dict(design, world_ids=worlds), actual)
            completed.append((batch, worlds))
        if policy_only:
            records = []
            for batch, worlds in completed:
                files = ['validation.jsonl', 'score.jsonl', 'scores.csv', 'scores.csv.provenance.json',
                         'monthly.csv', 'audit.json']
                records.append(dict(directory=str(batch.relative_to(root)), world_ids=worlds,
                    files_sha256={name: native_audit.sha(batch/name) for name in files}))
            # Preserve path-level evidence. In particular, do not average
            # batch medians or turn survivor counts into household probabilities.
            outputs[job['life']] = records
            continue
        packets = {}
        # Bind actual tax queues when execution completes, not for the first
        # time at publication. Changing an audit after scoring invalidates it.
        execution_tax_files[job['life']] = retain_execution_tax_files(root, validation, completed)
        for label, design in record['designs'].items():
            packet = batches.assemble(design, validation, completed, joint=True)
            packet['sample_status'] = 'synthetic' if binding['phase']=='synthetic' else 'previously_examined' if binding['phase']=='exploration' else 'fresh_fixed_design'
            packet = seal(packet)
            # A manifest keeps many selected lives/candidates from retaining
            # all monthly outcome vectors in RAM at once.
            artifact = folder/f'packet-{len(packets):03d}.json'
            write(artifact, packet)
            packets[label] = dict(path=str(artifact.relative_to(root)),
                                  content_sha256=packet['content_sha256'])
        outputs[job['life']] = packets
    if any(native_audit.sha(path) != value for path,value in binding['sources'].items()):
        raise ValueError('Native engine or settings changed during execution')
    result = dict(schema_version=1, kind='selected_life_policy_outcomes' if policy_only else 'selected_life_joint_outcomes',
        binding_sha256=binding['content_sha256'], inputs_id=binding['inputs_id'], outcomes=outputs,
        personal_life_probabilities=None, recommendation_eligible=False, execution_authority=False)
    if not policy_only:
        result['execution_tax_files'] = execution_tax_files
    if baseline_audits:
        result['baseline_audits'] = baseline_audits
    result = seal(result)
    write(root/'outcomes.json', result)
    return result


def completed_policy(destination):
    """Verify cached Plan/Check results without generating additional futures."""
    root, binding, inputs = bound(destination)
    result = read_sealed(root/'outcomes.json')
    if (not is_policy(inputs) or result.get('kind') != 'selected_life_policy_outcomes'
            or result.get('binding_sha256') != binding['content_sha256']
            or result.get('inputs_id') != binding['inputs_id']
            or result.get('recommendation_eligible') is not False
            or result.get('execution_authority') is not False
            or set(result['outcomes']) != set(inputs['selected'])):
        raise ValueError('Incomplete or changed native policy result')
    for index, job in enumerate(inputs['jobs']):
        validation = rows(root/f'life-{index:03d}'/'validation.jsonl')
        for batch_index, (record, worlds) in enumerate(zip(result['outcomes'][job['life']], binding['batches'], strict=True)):
            expected = f'life-{index:03d}/batch-{batch_index:04d}'
            if record['directory'] != expected or record['world_ids'] != worlds:
                raise ValueError('Native policy batch differs from the complete bound roster')
            batch = root/expected
            names = {'validation.jsonl', 'score.jsonl', 'scores.csv', 'scores.csv.provenance.json',
                     'monthly.csv', 'audit.json'}
            if (set(record['files_sha256']) != names
                    or any(native_audit.sha(batch/name) != value for name,value in record['files_sha256'].items())):
                raise ValueError('Retained native policy artifact changed')
            actual = rows(batch/'validation.jsonl')
            validate_job(actual, inputs, worlds, job)
            batches.compatible_receipt(actual[0]['provenance'], validation[0]['provenance'],
                                       single_opening=job.get('opening') is not None)
            if native_audit.audit_policy(batch, actual[0], worlds,
                    opening_trade=opening_receipt(actual[0], job)) != json.loads((batch/'audit.json').read_text()):
                raise ValueError('Retained native policy audit changed')
    return root, binding, inputs, result


def check_executable(root, binding, inputs):
    record = binding.get('executable_validation')
    if inputs.get('broker_proposals') is not None:
        if (not record or record['path'] != 'executable.json'
                or native_audit.sha(Path(root)/record['path']) != record['sha256']):
            raise ValueError('Joint executable validation changed after preflight')
    elif record is not None:
        raise ValueError('Executable validation requires the broker proposal envelope')
