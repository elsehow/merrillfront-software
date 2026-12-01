"""Robust screening over the declared residual-risk sensitivities.

Every case must support improvement. Native CE at scale 1 ranks those robust
candidates separately for each selected life. No averaging of lives or cases.
"""
import json
from pathlib import Path

from . import native_choice, native_jobs
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed, write

SCALES = (.5, 1., 2.)


def model_frame(binding, scale):
    path = binding['settings']['security_risk']
    if path is None or binding['sources'].get(path) != sha(path):
        raise ValueError('Every risk case requires its bound residual model')
    model = json.loads(Path(path).read_text())
    if (model.get('method') != 'empirical-relative-gross-core-bootstrap-v2'
            or model['provenance'].pop('residual_scale') != scale):
        raise ValueError('The risk model differs from its declared sensitivity')
    # Hold the history, fund inputs, universe, calendar and calibration metadata
    # fixed. Only calibrated gross-residual values vary across this family.
    model['securities'] = {symbol: len(values) for symbol, values in model['securities'].items()}
    return model


def case_frame(binding, inputs, scale):
    risk_path = binding['settings']['security_risk']
    return dict(engine=binding['engine'], inputs_id=inputs['inputs_id'],
        worlds=binding['world_ids'], excluded_worlds=binding['excluded_worlds'], phase=binding['phase'],
        settings={k:v for k,v in binding['settings'].items() if k != 'security_risk'},
        sources={k:v for k,v in binding['sources'].items() if k != risk_path},
        risk=model_frame(binding, scale))


def cases(directories, *, confirmation=False):
    if set(directories) != set(SCALES):
        raise ValueError('The complete 0.5 / 1 / 2 residual-risk family is required')
    loaded = {scale: native_choice.load_run(directories[scale]) for scale in SCALES}
    _, anchor, inputs, _ = loaded[1.]
    phases = ('confirmation',) if confirmation else ('exploration', 'synthetic')
    if anchor['phase'] not in phases:
        raise ValueError('Confirmation cases cannot guide a new selection')
    frame = None
    for scale, (_, binding, case_inputs, _) in loaded.items():
        current = case_frame(binding, case_inputs, scale)
        if frame is None:
            frame = current
        elif current != frame:
            raise ValueError('Risk cases changed the household, policy, worlds or calibration inputs')
    return loaded, inputs, frame


def reduce(comparisons, reference):
    if set(comparisons) != set(SCALES):
        raise ValueError('All declared risk cases are required')
    lives = set(comparisons[1.])
    if not lives or any(set(values) != lives for values in comparisons.values()):
        raise ValueError('Every risk case must cover every selected life')
    labels = None
    eligible = None
    for values in comparisons.values():
        for rows in values.values():
            if labels is None:
                labels = set(rows)
            if set(rows) != labels:
                raise ValueError('Risk cases cannot omit an executable challenger')
            supported = {label for label, row in rows.items()
                if row['comparison']['supported_improvement']
                and row['claim_eligibility']['matched_exposure_claim']}
            eligible = supported if eligible is None else eligible & supported
    nominal = {life: {label: row for label,row in rows.items() if label in eligible}
               for life,rows in comparisons[1.].items()}
    selected, reason = native_choice.common_choice(nominal, reference)
    return selected, reason, sorted(eligible)


def screen(directories, destination):
    loaded, inputs, frame = cases(directories)
    root = Path(destination).resolve()
    root.mkdir(parents=True, exist_ok=False)
    comparisons = {}
    records = {}
    for scale in SCALES:
        folder, binding, _, outcomes, values = native_choice.compare_run(directories[scale])
        # These must be the exact complete runs validated together above.
        if (binding != loaded[scale][1] or outcomes != loaded[scale][3]):
            raise ValueError('Risk evidence changed while screening')
        comparisons[scale] = values
        records[str(scale)] = dict(directory=str(folder), binding_sha256=binding['content_sha256'],
                                   outcomes_sha256=outcomes['content_sha256'])
    selected, reason, eligible = reduce(comparisons, inputs['reference'])
    cases(directories)
    result = seal(dict(schema_version=1, kind='selected_life_native_risk_screen',
        inputs_id=inputs['inputs_id'], risk_frame=frame, cases=records,
        comparisons={str(scale):values for scale,values in comparisons.items()},
        provisional_id=selected, reason=reason, robust_candidates=eligible,
        confirmation_required=selected != inputs['reference'],
        nominal_scale=1., personal_life_probabilities=None,
        selection_source_sha256=sha(__file__), recommendation_eligible=False, execution_authority=False))
    write(root/'screen.json', result)
    return result


def load_screen(path):
    decision = read_sealed(path)
    keys = {str(scale) for scale in SCALES}
    if (decision.get('kind') != 'selected_life_native_risk_screen'
            or decision['selection_source_sha256'] != sha(__file__)
            or decision['nominal_scale'] != 1.
            or set(decision['cases']) != keys or set(decision['comparisons']) != keys):
        raise ValueError('A complete current frozen risk screen is required')
    loaded, inputs, frame = cases({scale: decision['cases'][str(scale)]['directory'] for scale in SCALES})
    labels = {c['id'] for c in inputs['request']['candidates']} - {inputs['reference']}
    for scale, (folder, binding, _, outcomes) in loaded.items():
        record = decision['cases'][str(scale)]
        values = decision['comparisons'][str(scale)]
        if (record != dict(directory=str(folder), binding_sha256=binding['content_sha256'],
                           outcomes_sha256=outcomes['content_sha256'])
                or set(values) != set(inputs['selected'])
                or any(set(rows) != labels for rows in values.values())):
            raise ValueError('Frozen risk choice differs from its complete exploratory evidence')
    selected, reason, eligible = reduce({scale: decision['comparisons'][str(scale)] for scale in SCALES}, inputs['reference'])
    if (decision['inputs_id'] != inputs['inputs_id'] or decision['risk_frame'] != frame
            or decision['provisional_id'] != selected or decision['reason'] != reason
            or decision['robust_candidates'] != eligible
            or decision['confirmation_required'] != (selected != inputs['reference'])):
        raise ValueError('Frozen risk choice differs from the shared selection rule')
    return decision, loaded, inputs


def prepare_confirmation(directory, worlds, destination):
    selection = Path(directory).resolve()/'screen.json'
    decision, parents, _ = load_screen(selection)
    if (not decision['confirmation_required']
            or any(parent[1]['phase'] != 'exploration' for parent in parents.values())):
        raise ValueError('Freeze a supported exploratory choice before confirmation')
    native_jobs.partition(worlds)
    excluded = set().union(*(set(p[1]['world_ids']) | set(p[1]['excluded_worlds']) for p in parents.values()))
    if excluded.intersection(worlds):
        raise ValueError('Confirmation worlds overlap exploratory or reserved worlds')
    root = Path(destination).resolve()
    root.mkdir(parents=True, exist_ok=False)
    records = {}
    for scale, parent in parents.items():
        folder = root/f'risk-{scale}'
        binding = native_choice.prepare_confirmation(parent[0], worlds, folder, selection=selection)
        records[str(scale)] = dict(directory=str(folder), binding_sha256=binding['content_sha256'],
                                   inputs_id=binding['inputs_id'])
    if len({record['inputs_id'] for record in records.values()}) != 1:
        raise ValueError('Risk confirmations must test the same frozen pair')
    # No simulations start until every case has completed native preflight.
    design = seal(dict(schema_version=1, kind='selected_life_native_risk_confirmation_design',
        screen_path=str(selection), screen_sha256=decision['content_sha256'],
        winner=decision['provisional_id'], world_ids=worlds, cases=records,
        recommendation_eligible=False, execution_authority=False))
    write(root/'design.json', design)
    return design


def confirmation_design(directory):
    root = Path(directory).resolve()
    design = read_sealed(root/'design.json')
    if (design.get('kind') != 'selected_life_native_risk_confirmation_design'
            or set(design['cases']) != {str(scale) for scale in SCALES}):
        raise ValueError('A complete frozen risk confirmation design is required')
    decision, parents, _ = load_screen(design['screen_path'])
    if (decision['content_sha256'] != design['screen_sha256']
            or decision['provisional_id'] != design['winner']):
        raise ValueError('Risk confirmation changed the frozen choice')
    native_jobs.partition(design['world_ids'])
    for scale in SCALES:
        record = design['cases'][str(scale)]
        folder = Path(record['directory']).resolve()
        if folder != root/f'risk-{scale}':
            raise ValueError('Risk confirmation case is outside its bound directory')
        _, binding, inputs = native_jobs.bound(folder)
        native_choice.confirmation_contract(binding, inputs)
        if (binding['content_sha256'] != record['binding_sha256']
                or binding['inputs_id'] != record['inputs_id']
                or binding['inputs_id'] != inputs['inputs_id']
                or binding['world_ids'] != design['world_ids']
                or binding['settings'] != parents[scale][1]['settings']
                or inputs['confirmation']['screen_sha256'] != design['screen_sha256']):
            raise ValueError('Risk confirmation differs from its complete bound design')
    return root, design


def confirm(directory):
    root, design = confirmation_design(directory)
    directories = {scale: design['cases'][str(scale)]['directory'] for scale in SCALES}
    # Complete evidence from every case is required before any comparison.
    loaded, _, _ = cases(directories, confirmation=True)
    reports = {}
    for scale in SCALES:
        report = native_choice.confirm(directories[scale])
        if (report['winner'] != design['winner']
                or report['screen_sha256'] != design['screen_sha256']
                or report['binding_sha256'] != loaded[scale][1]['content_sha256']
                or report['outcomes_sha256'] != loaded[scale][3]['content_sha256']):
            raise ValueError('Risk confirmation changed while comparing outcomes')
        reports[str(scale)] = report
    confirmation_design(root)
    result = seal(dict(schema_version=1, kind='selected_life_native_risk_confirmation',
        design_sha256=design['content_sha256'], screen_sha256=design['screen_sha256'],
        winner=design['winner'], passed=all(r['passed'] for r in reports.values()),
        cases=reports, recommendation_eligible=False, execution_authority=False))
    write(root/'confirmation.json', result)
    return result


def run_confirmation(directory):
    root, design = confirmation_design(directory)
    # Refuse an incomplete previous attempt before starting any more worlds.
    if any((Path(r['directory'])/'started.json').exists() for r in design['cases'].values()):
        raise FileExistsError('Risk confirmation has already started; preserve the attempt')
    write(root/'started.json', dict(design_sha256=design['content_sha256']))
    for scale in SCALES:
        confirmation_design(root)
        native_jobs.run(design['cases'][str(scale)]['directory'])
    return confirm(root)


def completed_confirmation(directory):
    """Verify retained exact-pair confirmation, without rerunning or rewriting it."""
    root, design = confirmation_design(directory)
    loaded, _, _ = cases({s: design['cases'][str(s)]['directory'] for s in SCALES}, confirmation=True)
    result = read_sealed(root/'confirmation.json')
    reports = {}
    for scale, (folder, binding, inputs, outcomes) in loaded.items():
        report = read_sealed(folder/'confirmation.json')
        values = report['comparisons']
        winner = design['winner']
        if (report['kind'] != 'selected_life_native_confirmation'
                or report['screen_sha256'] != design['screen_sha256']
                or report['winner'] != winner or report['inputs_id'] != inputs['inputs_id']
                or report['binding_sha256'] != binding['content_sha256']
                or report['outcomes_sha256'] != outcomes['content_sha256']
                or set(values) != set(inputs['selected'])
                or any(set(v) != {winner} for v in values.values())):
            raise ValueError('Retained confirmation differs from its exact pair and complete evidence')
        passed = all(v[winner]['comparison']['supported_improvement']
                     and v[winner]['claim_eligibility']['matched_exposure_claim'] for v in values.values())
        if report['passed'] is not passed:
            raise ValueError('Retained confirmation changed the native acceptance rule')
        if native_choice.compare_run(folder)[4] != values:
            raise ValueError('Retained confirmation differs from native evidence')
        reports[str(scale)] = report
    expected = seal(dict(schema_version=1, kind='selected_life_native_risk_confirmation',
        design_sha256=design['content_sha256'], screen_sha256=design['screen_sha256'],
        winner=design['winner'], passed=all(r['passed'] for r in reports.values()),
        cases=reports, recommendation_eligible=False, execution_authority=False))
    if result != expected:
        raise ValueError('Retained risk confirmation is incomplete or changed')
    return result
