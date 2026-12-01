"""One bounded joint search, using the native comparator and confirmation rule.

Preparation copies the executable/model inputs and preflights every selected
life and allocation basket before any worlds run. Execution is explicit,
sequential and single-use. It never publishes or places an order.
"""
from copy import deepcopy
import json
from pathlib import Path
import shutil

from . import native_choice, native_jobs, native_refinement, native_risk, native_market
from .identity import digest
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed, write


def rosters(exploration, confirmation, excluded):
    native_jobs.partition(exploration)
    native_jobs.partition(confirmation)
    if (set(exploration) & set(confirmation)
            or (set(exploration) | set(confirmation)) & set(excluded)):
        raise ValueError('Search, confirmation and reserved world inventories must be disjoint')


def snapshot(source, target, *, executable=False):
    source = Path(source).resolve()
    expected = sha(source)
    with source.open('rb') as stream, target.open('xb') as out:
        shutil.copyfileobj(stream, out)
    if sha(target) != expected or sha(source) != expected:
        raise ValueError('An engine or model input changed while snapshotting')
    target.chmod(0o500 if executable else 0o400)
    return str(target)


def path_evaluations(inputs, exploration, confirmation):
    lives, candidates = len(inputs['selected']), len(inputs['request']['candidates'])
    return dict(scout=lives*(1+candidates)*min(16, len(exploration)),
        maximum_exploration=lives*3*(5+candidates)*len(exploration),
        maximum_confirmation=lives*3*3*len(confirmation))


def check_budget(inputs, budget, limit):
    # Policy expansion can multiply thousands of paths by every selected life.
    # Bind an explicit compute ceiling before snapshots/preflight, never prune
    # challengers silently to fit it or discover the expense after starting MC.
    if inputs.get('broker_proposals', {}).get('policy_search') is not None and limit is None:
        raise ValueError('Policy search requires an explicit path-evaluation budget')
    if limit is not None and (type(limit) is not int or limit <= 0 or sum(budget.values()) > limit):
        raise ValueError(f'Bound search needs at most {sum(budget.values())} path evaluations; declared budget is {limit}')


def prepare(inputs, binary, settings, risk_models, exploration, confirmation, excluded, destination, *, path_budget=None):
    """Bind the full finite search; this operation generates zero worlds."""
    rosters(exploration, confirmation, excluded)
    if set(risk_models) != set(native_risk.SCALES):
        raise ValueError('Search requires all three declared residual-risk models')
    if (inputs.get('broker_proposals') is None
            or inputs.get('inputs_id') != digest({k:v for k,v in inputs.items() if k != 'inputs_id'})):
        raise ValueError('Search requires current exact broker proposals and selected-life policies')
    broker = inputs['broker_proposals']
    if broker.get('proposal_id') != digest({k:v for k,v in broker.items() if k != 'proposal_id'}):
        raise ValueError('The broker proposal envelope changed before search preparation')
    if settings.get('security_risk') is not None:
        raise ValueError('Declare the complete risk family instead of one preferred case')
    budget = path_evaluations(inputs, exploration, confirmation)
    check_budget(inputs, budget, path_budget)
    native_jobs.command(binary, inputs['jobs'][0], Path('.'), settings)
    root = Path(destination).resolve()
    root.mkdir(parents=True, exist_ok=False, mode=0o700)
    frozen_engine = snapshot(binary, root/'finplan', executable=True)
    source_inputs = {str(Path(binary).resolve()): sha(frozen_engine)}
    source_inputs.update(native_market.files(inputs.get('market_inputs')))
    settings = deepcopy(settings)
    if settings['lifecycle_template'] is not None:
        source = str(Path(settings['lifecycle_template']).resolve())
        settings['lifecycle_template'] = snapshot(settings['lifecycle_template'], root/'lifecycle.json')
        source_inputs[source] = sha(settings['lifecycle_template'])
    records = {}
    frames = []
    for scale in native_risk.SCALES:
        risk = snapshot(risk_models[scale], root/f'risk-{scale}.json')
        source_inputs[str(Path(risk_models[scale]).resolve())] = sha(risk)
        folder = root/f'exploration-{scale}'
        binding = native_jobs.preflight(inputs, frozen_engine, dict(settings, security_risk=risk),
            exploration, folder, phase='exploration', excluded_worlds=excluded)
        frames.append(native_risk.case_frame(binding, inputs, scale))
        if frames[-1] != frames[0]:
            raise ValueError('Search risk cases changed household, worlds or calibration inputs')
        records[str(scale)] = dict(directory=str(folder), binding_sha256=binding['content_sha256'])
    scout_worlds = exploration[:16]
    _, nominal, _ = native_jobs.bound(root/'exploration-1.0')
    scout = native_jobs.preflight(inputs, frozen_engine, nominal['settings'], scout_worlds,
        root/'scout', phase='exploration', excluded_worlds=excluded)
    # One bounded refinement is declared before seeing exploratory results.
    # Holdout worlds cannot choose its center or enter any search round.
    result = seal(dict(schema_version=1, kind='selected_life_native_search_design',
        inputs_id=inputs['inputs_id'], context_id=inputs['context_id'],
        proposal_id=inputs['broker_proposals']['proposal_id'], selected=inputs['selected'],
        reference=inputs['reference'], world_ids=exploration, confirmation_world_ids=confirmation,
        excluded_worlds=sorted(set(excluded)), cases=records, maximum_path_evaluations=budget,
        path_budget=path_budget,
        source_inputs=source_inputs,
        refinement=dict(rounds=1, limit=4, world_ids=scout_worlds, binding_sha256=scout['content_sha256']),
        recommendation_eligible=False, execution_authority=False))
    write(root/'design.json', result)
    check(root)
    return result


def check(directory):
    root = Path(directory).resolve()
    design = read_sealed(root/'design.json')
    if (design.get('kind') != 'selected_life_native_search_design'
            or set(design['cases']) != {str(scale) for scale in native_risk.SCALES}):
        raise ValueError('A complete bound native search is required')
    rosters(design['world_ids'], design['confirmation_world_ids'], design['excluded_worlds'])
    inputs = None
    frame = None
    for scale in native_risk.SCALES:
        record = design['cases'][str(scale)]
        folder = root/f'exploration-{scale}'
        if record['directory'] != str(folder):
            raise ValueError('Search case moved outside the bound design')
        _, binding, current = native_jobs.bound(folder)
        if (binding['content_sha256'] != record['binding_sha256']
                or binding['phase'] != 'exploration'
                or binding['world_ids'] != design['world_ids']
                or binding['excluded_worlds'] != design['excluded_worlds']
                or binding['engine'] != str(root/'finplan')
                or not binding['executable_validation']
                or current['inputs_id'] != design['inputs_id']
                or current['context_id'] != design['context_id']
                or current['broker_proposals']['proposal_id'] != design['proposal_id']
                or current['selected'] != design['selected'] or current['reference'] != design['reference']):
            raise ValueError('Search case differs from its bound inputs or native validation')
        current_frame = native_risk.case_frame(binding, current, scale)
        if inputs is not None and (inputs != current or current_frame != frame):
            raise ValueError('Search cases must test the same complete input set')
        inputs, frame = current, current_frame
    _, scout, scout_inputs = native_jobs.bound(root/'scout')
    refinement = design['refinement']
    _, nominal, _ = native_jobs.bound(root/'exploration-1.0')
    if (refinement != dict(rounds=1, limit=4, world_ids=design['world_ids'][:16], binding_sha256=scout['content_sha256'])
            or scout_inputs != inputs or scout['settings'] != nominal['settings']
            or scout['sources'] != nominal['sources'] or scout['engine'] != nominal['engine']
            or scout['phase'] != 'exploration' or scout['world_ids'] != refinement['world_ids']
            or scout['excluded_worlds'] != design['excluded_worlds']):
        raise ValueError('Exploratory refinement differs from its bound design')
    if design['maximum_path_evaluations'] != path_evaluations(inputs, design['world_ids'], design['confirmation_world_ids']):
        raise ValueError('Search budget differs from its bound candidate/world limits')
    check_budget(inputs, design['maximum_path_evaluations'], design.get('path_budget'))
    return root, design, inputs


def refinement_round(root, design, inputs, refine):
    native_jobs.run(root/'scout')
    scout = native_choice.refinement_screen(root/'scout')
    # The broker must materialize against this exact bound proposal set, not
    # reload a newer basket after the scout has already selected its center.
    broker = refine(deepcopy(inputs), scout['center_id'])
    expanded = inputs if broker is None else native_refinement.extend(inputs, broker, scout['center_id'])
    records = design['cases']
    if broker is not None:
        records = {}
        for scale in native_risk.SCALES:
            _, prior, _ = native_jobs.bound(root/f'exploration-{scale}')
            folder = root/f'refined-{scale}'
            binding = native_jobs.preflight(expanded, prior['engine'], prior['settings'], design['world_ids'],
                folder, phase='exploration', excluded_worlds=design['excluded_worlds'])
            records[str(scale)] = dict(directory=str(folder), binding_sha256=binding['content_sha256'])
    receipt = seal(dict(kind='selected_life_native_refinement', design_sha256=design['content_sha256'],
        screen_sha256=scout['content_sha256'], center_id=scout['center_id'], broker_proposals=broker,
        inputs_id=expanded['inputs_id'], cases=records, recommendation_eligible=False, execution_authority=False))
    write(root/'refinement.json', receipt)
    return check_refinement(root, design, inputs)


def check_refinement(root, design, inputs):
    receipt = read_sealed(root/'refinement.json')
    scout = read_sealed(root/'scout/refinement-screen.json')
    _, scout_binding, _, scout_outcomes = native_choice.load_run(root/'scout')
    if (receipt.get('kind') != 'selected_life_native_refinement'
            or scout.get('kind') != 'selected_life_native_refinement_screen'
            or receipt['design_sha256'] != design['content_sha256']
            or receipt['screen_sha256'] != scout['content_sha256'] or receipt['center_id'] != scout['center_id']
            or scout['binding_sha256'] != scout_binding['content_sha256']
            or scout['outcomes_sha256'] != scout_outcomes['content_sha256']):
        raise ValueError('Refinement differs from its complete exploratory screen')
    broker = receipt['broker_proposals']
    expanded = inputs if broker is None else native_refinement.extend(inputs, broker, scout['center_id'])
    if receipt['inputs_id'] != expanded['inputs_id'] or set(receipt['cases']) != set(design['cases']):
        raise ValueError('Refinement changed the input or sensitivity set')
    for scale in native_risk.SCALES:
        record = receipt['cases'][str(scale)]
        folder = root/(f'refined-{scale}' if broker is not None else f'exploration-{scale}')
        _, binding, actual = native_jobs.bound(folder)
        _, prior, _ = native_jobs.bound(root/f'exploration-{scale}')
        if (record != dict(directory=str(folder), binding_sha256=binding['content_sha256'])
                or actual != expanded
                or any(binding[k] != prior[k] for k in ('sources','settings','engine','phase','world_ids','excluded_worlds'))):
            raise ValueError('Refinement changed bound models, worlds, policies or baskets')
    return receipt, expanded


def run(directory, *, refine):
    root, design, inputs = check(directory)
    if any((Path(r['directory'])/'started.json').exists() for r in design['cases'].values()):
        raise FileExistsError('Search already started; preserve the bound attempt')
    write(root/'started.json', dict(design_sha256=design['content_sha256']))
    refinement, active_inputs = refinement_round(root, design, inputs, refine)
    for scale in native_risk.SCALES:
        check(root)
        check_refinement(root, design, inputs)
        native_jobs.run(refinement['cases'][str(scale)]['directory'])
    screened = native_risk.screen({scale: refinement['cases'][str(scale)]['directory'] for scale in native_risk.SCALES}, root/'choice')
    confirmation = None
    if screened['confirmation_required']:
        native_risk.prepare_confirmation(root/'choice', design['confirmation_world_ids'], root/'confirmation')
        confirmation = native_risk.run_confirmation(root/'confirmation')
    check(root)
    check_refinement(root, design, inputs)
    result = result_receipt(design, active_inputs, refinement, screened, confirmation)
    write(root/'result.json', result)
    return result


def result_receipt(design, inputs, refinement, screened, confirmation):
    """One projection of the frozen choice; never select again on holdout data."""
    chosen = screened['provisional_id'] if confirmation and confirmation['passed'] else inputs['reference']
    reason = ('confirmed_native_resource_improvement' if chosen != inputs['reference']
              else 'confirmation_not_established' if confirmation else screened['reason'])
    return seal(dict(schema_version=1, kind='selected_life_native_search_result',
        design_sha256=design['content_sha256'], inputs_id=inputs['inputs_id'],
        context_id=inputs['context_id'], proposal_id=inputs['broker_proposals']['proposal_id'], selected=inputs['selected'],
        selection_id=inputs.get('selection_id'),
        refinement_sha256=refinement['content_sha256'],
        candidate=next(c for c in inputs['request']['candidates'] if c['id'] == chosen),
        root_label=inputs['arm_roots'][chosen], reason=reason,
        screen_sha256=screened['content_sha256'],
        confirmation_sha256=None if confirmation is None else confirmation['content_sha256'],
        recommendation_eligible=False, execution_authority=False))


def completed(directory):
    """Audit a complete search with the native comparator; generate no worlds."""
    root, design, initial = check(directory)
    refinement, inputs = check_refinement(root, design, initial)
    # A checksum authenticates bytes, not a claimed economic result. Recompute
    # from the complete retained packets in the same native implementation.
    scout = read_sealed(root/'scout/refinement-screen.json')
    if native_choice.compare_run(root/'scout')[4] != scout['comparisons']:
        raise ValueError('The retained refinement screen differs from native evidence')
    screened, cases, compared = native_risk.load_screen(root/'choice/screen.json')
    if (compared != inputs or screened['inputs_id'] != inputs['inputs_id']
            or any(screened['cases'][str(scale)]['directory'] != refinement['cases'][str(scale)]['directory']
                   for scale in native_risk.SCALES)):
        raise ValueError('The completed choice differs from the bound refined search')
    for scale, (folder, _, _, _) in cases.items():
        if native_choice.compare_run(folder)[4] != screened['comparisons'][str(scale)]:
            raise ValueError('The retained choice differs from native evidence')
    confirmation = None
    if screened['confirmation_required']:
        confirmation = native_risk.completed_confirmation(root/'confirmation')
        _, confirm_design = native_risk.confirmation_design(root/'confirmation')
        if (confirm_design['world_ids'] != design['confirmation_world_ids']
                or confirmation['screen_sha256'] != screened['content_sha256']):
            raise ValueError('The result lacks its declared independent confirmation')
    elif (root/'confirmation').exists():
        raise ValueError('An unselected challenger cannot acquire confirmation authority')
    result = read_sealed(root/'result.json')
    if result != result_receipt(design, inputs, refinement, screened, confirmation):
        raise ValueError('The completed result changed its frozen basket or allocation')
    return root, design, inputs, result, cases
