"""Schedule the native path comparator and independent confirmation.

No welfare formula and no pooling personal lives. This is provisional selection;
model eligibility and shared publication still require their own validated gates.
"""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from . import native_jobs, native_market
from .identity import digest
from tools.comparison import joint_native
from tools.comparison.contract import seal, validate
from tools.comparison.native_audit import sha
from tools.comparison.study import headers, read_sealed, write


def load_run(directory):
    root, binding, inputs = native_jobs.bound(directory)
    outcomes = read_sealed(root/'outcomes.json')
    if (outcomes.get('kind') != 'selected_life_joint_outcomes'
            or outcomes['binding_sha256'] != binding['content_sha256']
            or outcomes['inputs_id'] != binding['inputs_id']
            or set(outcomes['outcomes']) != set(inputs['selected'])):
        raise ValueError('Complete current selected-life outcomes are required')
    return root, binding, inputs, outcomes


def at_least_as_good(a, b):
    """Every path of a is at least as good as the same path of b, on every measure.

    Both are reported as differences from the same reference on the same paths.
    The tolerances are the comparator's: a cent, or a billionth of a budget.
    """
    for x, y in zip(a['comparison']['differences'], b['comparison']['differences'], strict=True):
        if (x['essential_shortfall_usd'] > y['essential_shortfall_usd'] + .01
                or x['flexible_paid_fraction'] < y['flexible_paid_fraction'] - 1e-9
                or x['terminal_wealth_usd'] < y['terminal_wealth_usd'] - .01):
            return False
    return True


def common_choice(comparisons, reference):
    """Choose only what needs no weighing: never a weighted or minimax life utility.

    A candidate is eligible when the native comparator calls it a supported
    improvement in every selected life. Among several, one is chosen only if it
    is at least as good as each of the others on every path of every life;
    otherwise the choice is a person's.
    """
    if not comparisons:
        raise ValueError('Each selected life must be evaluated')
    sets = [{label for label, row in values.items()
             if row['comparison']['supported_improvement']
             and row['claim_eligibility']['matched_exposure_claim']}
            for values in comparisons.values()]
    eligible = set.intersection(*sets)
    if not eligible:
        return reference, 'no_supported_challenger'
    best = {label for label in eligible
            if all(at_least_as_good(values[label], values[other])
                   for values in comparisons.values() for other in eligible)}
    if not best:
        return reference, 'supported_candidates_need_a_person_to_weigh'
    # Candidates equal on every path are a numerical tie, not a claim of
    # indifference. Determinism is not extra value.
    return min(best), 'supported_improvement_at_least_as_good_on_every_path'


def refinement_screen(directory):
    root, binding, inputs, outcomes, comparisons = compare_run(directory)
    if binding['phase'] != 'exploration':
        raise ValueError('Only exploratory worlds may choose a refinement center')
    center, reason = common_choice(comparisons, inputs['reference'])
    result = seal(dict(schema_version=1, kind='selected_life_native_refinement_screen',
        binding_sha256=binding['content_sha256'], outcomes_sha256=outcomes['content_sha256'],
        inputs_id=inputs['inputs_id'], comparisons=comparisons, center_id=center, reason=reason,
        recommendation_eligible=False, execution_authority=False))
    write(root/'refinement-screen.json', result)
    return result


def compare_run(directory):
    root, binding, inputs, outcomes = load_run(directory)
    expected = {c['id'] for c in inputs['request']['candidates']} - {inputs['reference']}
    comparisons = {}
    for job, bound in zip(inputs['jobs'], binding['jobs'], strict=True):
        life = job['life']
        if bound['life'] != life or set(outcomes['outcomes'][life]) != expected:
            raise ValueError('Incomplete selected-life candidate evidence')
        folder = root/bound['folder']
        if sha(folder/'validation.jsonl') != bound['validation_sha256']:
            raise ValueError('Native preflight changed after evaluation')
        validation = native_jobs.rows(folder/'validation.jsonl')
        values = {}
        for label, artifact in outcomes['outcomes'][life].items():
            path = (root/artifact['path']).resolve()
            if not path.is_relative_to(folder.resolve()):
                raise ValueError('Outcome artifact is outside its selected life')
            packet = read_sealed(path)
            validate(packet)
            status = {'synthetic': 'synthetic', 'exploration': 'previously_examined', 'confirmation': 'fresh_fixed_design'}[binding['phase']]
            if packet['sample_status'] != status:
                raise ValueError('Outcome sample status differs from the bound evaluation phase')
            if packet['content_sha256'] != artifact['content_sha256']:
                raise ValueError('Outcome artifact differs from its complete manifest')
            template = joint_native.template(validation, bound['designs'][label])
            if headers(packet) != headers(dict(template, sample_status=packet['sample_status'])):
                raise ValueError('Outcome semantics differ from native preflight')
            if any([o['world_id'] for o in arm['outcomes']] != binding['world_ids'] for arm in packet['arms']):
                raise ValueError('Outcome worlds differ from the complete evaluation')
            args = [binding['engine'], 'trade-compare', '--input', str(path),
                '--reference', inputs['reference'], '--candidate', label,
                '--opening-trades', str(folder/'trades.json'), '--conditional-policies', str(folder/'policies.json')]
            market = native_market.job(job)
            if market is not None:
                args.extend(['--market-inputs', market['manifest']['path']])
            process = subprocess.run(args, capture_output=True, text=True, timeout=120)
            if process.returncode:
                raise ValueError('Native path comparison failed: '+process.stderr[-1600:])
            result = json.loads(process.stdout)
            if result.get('market_inputs') != market:
                raise ValueError('Native comparator used different dated market inputs')
            files = dict(input_file_sha256=path, request_file_sha256=folder/'trades.json',
                         policies_file_sha256=folder/'policies.json')
            if (result.get('kind') != 'native_path_pair_comparison'
                    or result.get('execution_authority') is not False
                    or result['candidate'] != label or result['reference'] != inputs['reference']
                    or result['packet_content_sha256'] != packet['content_sha256']
                    or any(result[key] != sha(file) for key,file in files.items())):
                raise ValueError('Native comparison differs from its bound inputs')
            values[label] = result
        comparisons[life] = values
    # Detect a changed executable/source after the last comparator invocation.
    load_run(root)
    return root, binding, inputs, outcomes, comparisons


def screen(directory):
    if (Path(directory)/'screen.json').exists():
        raise FileExistsError('The exploratory decision is already frozen')
    root, binding, inputs, outcomes, comparisons = compare_run(directory)
    if binding['phase'] not in ('exploration', 'synthetic'):
        raise ValueError('Confirmation worlds cannot choose or refine a candidate')
    selected, reason = common_choice(comparisons, inputs['reference'])
    result = seal(dict(schema_version=1, kind='selected_life_native_screen',
        binding_sha256=binding['content_sha256'], outcomes_sha256=outcomes['content_sha256'],
        inputs_id=inputs['inputs_id'], comparisons=comparisons, provisional_id=selected,
        reason=reason, phase=binding['phase'], confirmation_required=selected != inputs['reference'],
        personal_life_probabilities=None, recommendation_eligible=False, execution_authority=False))
    write(root/'screen.json', result)
    return result


def subset(inputs, winner):
    reference = inputs['reference']
    labels = {reference, winner}
    if winner == reference or winner not in {c['id'] for c in inputs['request']['candidates']}:
        raise ValueError('Confirmation requires one declared challenger')
    result = deepcopy(inputs)
    result['request']['candidates'] = [c for c in result['request']['candidates'] if c['id'] in labels]
    result['arm_roots'] = {k:v for k,v in result['arm_roots'].items() if k in labels | {'hold'}}
    for job in result['jobs']:
        job['conditional_policies']['policies'] = [p for p in job['conditional_policies']['policies'] if p['id'] in labels | {'hold'}]
    result['confirmation'] = dict(parent_inputs_id=inputs['inputs_id'], winner=winner)
    result.pop('inputs_id')
    result['inputs_id'] = digest(result)
    return result


def selection_parent(selection, *, directory=None, settings=None):
    """Resolve one case of the frozen choice, without making another choice."""
    selection = Path(selection).resolve()
    decision = read_sealed(selection)
    if decision.get('kind') == 'selected_life_native_screen':
        parent = load_run(selection.parent)
        root, binding, inputs, outcomes = parent
        if (decision['binding_sha256'] != binding['content_sha256']
                or decision['outcomes_sha256'] != outcomes['content_sha256']
                or decision['inputs_id'] != inputs['inputs_id']):
            raise ValueError('Frozen choice differs from its exploratory evidence')
    elif decision.get('kind') == 'selected_life_native_risk_screen':
        from . import native_risk
        decision, parents, _ = native_risk.load_screen(selection)
        matches = [parent for parent in parents.values()
                   if (directory is not None and parent[0] == Path(directory).resolve())
                   or (settings is not None and parent[1]['settings'] == settings)]
        if len(matches) != 1:
            raise ValueError('Confirmation must identify exactly one declared risk case')
        parent = matches[0]
        root, binding, inputs, outcomes = parent
    else:
        raise ValueError('A supported frozen exploratory choice is required')
    if (binding['phase'] != 'exploration' or not decision['confirmation_required']
            or (directory is not None and root != Path(directory).resolve())
            or (settings is not None and binding['settings'] != settings)):
        raise ValueError('Freeze a supported exploratory choice before confirmation')
    return selection, decision, parent


def confirmation_inputs(inputs, decision, selection):
    result = subset(inputs, decision['provisional_id'])
    result['confirmation'].update(screen_sha256=decision['content_sha256'], screen_path=str(selection))
    result.pop('inputs_id'); result['inputs_id'] = digest(result)
    return result


def prepare_confirmation(directory, worlds, destination, *, selection=None):
    selection, decision, parent = selection_parent(selection or Path(directory)/'screen.json', directory=directory)
    _, binding, inputs, _ = parent
    confirmed = confirmation_inputs(inputs, decision, selection)
    return native_jobs.preflight(confirmed, binding['engine'], binding['settings'], worlds, destination,
        phase='confirmation', excluded_worlds=sorted(set(binding['excluded_worlds']) | set(binding['world_ids'])))


def confirmation_contract(binding, inputs):
    """Check the frozen pair/model/world boundary before MC or comparison."""
    if binding['phase'] != 'confirmation' or not inputs.get('confirmation'):
        raise ValueError('Only a prebound confirmation can validate the frozen choice')
    selection, decision, parent = selection_parent(inputs['confirmation']['screen_path'], settings=binding['settings'])
    _, parent_binding, parent_inputs, _ = parent
    if (binding['engine'] != parent_binding['engine']
            or binding['settings'] != parent_binding['settings']
            or binding['sources'] != parent_binding['sources']
            or decision['content_sha256'] != inputs['confirmation']['screen_sha256']
            or decision['provisional_id'] != inputs['confirmation']['winner']
            or set(binding['world_ids']).intersection(parent_binding['world_ids'])
            or set(binding['world_ids']).intersection(parent_binding['excluded_worlds'])):
        raise ValueError('Confirmation does not follow the frozen exploratory choice')
    if confirmation_inputs(parent_inputs, decision, selection) != inputs:
        raise ValueError('Confirmation changed the frozen basket or policy')
    return decision


def confirm(directory):
    # Verify the frozen choice before examining confirmation outcomes.
    _, initial_binding, initial_inputs, _ = load_run(directory)
    confirmation_contract(initial_binding, initial_inputs)
    root, binding, inputs, outcomes, comparisons = compare_run(directory)
    confirmation_contract(binding, inputs)
    winner = inputs['confirmation']['winner']
    if any(set(values) != {winner} for values in comparisons.values()):
        raise ValueError('Confirmation changed the frozen pair')
    passed = all(values[winner]['comparison']['supported_improvement']
                 and values[winner]['claim_eligibility']['matched_exposure_claim']
                 for values in comparisons.values())
    result = seal(dict(schema_version=1, kind='selected_life_native_confirmation',
        screen_sha256=inputs['confirmation']['screen_sha256'], inputs_id=inputs['inputs_id'],
        binding_sha256=binding['content_sha256'], outcomes_sha256=outcomes['content_sha256'],
        winner=winner, passed=passed, comparisons=comparisons,
        recommendation_eligible=False, execution_authority=False))
    write(root/'confirmation.json', result)
    return result
