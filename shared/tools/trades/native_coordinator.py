"""Explicit local joint-search lifecycle; economics stay in the native engine.

Preparation generates no study worlds. Running requires a prepared identity,
current inputs/selection, a declared compute budget and unused world rosters.
The same native publisher owns the final atomic policy/basket switch.
"""
from contextlib import contextmanager
from copy import deepcopy
import fcntl
import json
import os
from pathlib import Path

from . import allocation, joint, native_accounting, native_accounting_prepare, native_jobs, native_risk, native_search, recommendation
from .identity import digest
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed, write
from tools.runs import native_check


def configuration():
    """One Check model, plus explicitly declared search and protected rosters."""
    search_path = os.environ.get('MERRILLFRONT_NATIVE_SEARCH')
    evaluation_path = os.environ.get('MERRILLFRONT_NATIVE_EVALUATION')
    if not search_path or not evaluation_path:
        raise ValueError('Configure the shared native evaluation and search before preparing a recommendation')
    sources = {}
    def read(path, *, sealed=False):
        path = Path(path).resolve()
        before = sha(path)
        value = read_sealed(path) if sealed else json.loads(path.read_text())
        if sha(path) != before:
            raise ValueError('Native search configuration changed while reading')
        sources[str(path)] = before
        return value
    spec = read(search_path)
    evaluation = read(evaluation_path)
    lot_selection = native_check.configured_lot_selection(evaluation)
    accounting = native_accounting.sources(evaluation.get('opening_accounting'))
    accounting_source = native_accounting_prepare.configuration(evaluation.get('opening_accounting_source'))
    if accounting is not None and accounting_source is not None:
        raise ValueError('Declare original accounting or prepared life files, not both')
    if accounting_source is not None:
        sources.update({accounting_source[k]['path']: accounting_source[k]['sha256'] for k in ('plan', 'evidence')})
    if accounting is not None:
        sources.update(native_accounting.files([dict(opening_accounting=item) for item in accounting.values()]))
    if (set(spec) != {'schema_version','risk_models','exploration','confirmation','reserved_rosters','path_budget'}
            or spec['schema_version'] != 1 or not spec['reserved_rosters']
            or type(spec['path_budget']) is not int or spec['path_budget'] <= 0):
        raise ValueError('Declare the native search budget, risk family and protected study rosters')
    models = {str(float(k)):str(Path(v).resolve()) for k,v in spec['risk_models'].items()}
    if len(models) != len(spec['risk_models']) or set(models) != {str(s) for s in native_risk.SCALES}:
        raise ValueError('Declare exactly the native residual-risk sensitivity family')
    for path in models.values():
        read(path)
    settings = deepcopy(evaluation['settings'])
    nominal = settings.get('security_risk')
    if nominal is None or sha(nominal) != sources[models['1.0']]:
        raise ValueError('Search and Check must use the same nominal security-risk model')
    sources[str(Path(nominal).resolve())] = sha(nominal)
    settings['security_risk'] = None  # Native search supplies each declared case.
    excluded = set(evaluation['excluded_worlds']) | set(evaluation['worlds'])
    for path in spec['reserved_rosters']:
        reserved = read(path, sealed=True)['world_ids']
        native_jobs.partition(reserved, maximum=max(256,len(reserved)))
        excluded.update(reserved)
    native_search.rosters(spec['exploration'], spec['confirmation'], excluded)
    return dict(settings=settings, lot_selection=lot_selection, risk_models=models, exploration=spec['exploration'],
        confirmation=spec['confirmation'], excluded_worlds=sorted(excluded),
        path_budget=spec['path_budget'], source_files=sources, opening_accounting=accounting,
        opening_accounting_source=accounting_source)


@contextmanager
def lock(plan):
    directory = allocation.root(plan)/'native-searches'
    directory.mkdir(parents=True, exist_ok=True)
    with (directory/'coordinator.lock').open('a') as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        yield directory


def require_current(plan, context_id, selection_id):
    context = allocation.context(plan)
    saved = recommendation.selection(plan, context)
    if context['id'] != context_id or allocation.selection_id(saved) != selection_id:
        raise ValueError('Household inputs or selected lives changed during native search')
    return context


def blockers(design):
    return model_review(design)['blockers']


def model_review(design):
    cases = {}
    for scale, case in design['cases'].items():
        folder, binding, inputs = native_jobs.bound(case['directory'])
        cases[float(scale)] = (folder, binding, inputs, None)
    return recommendation.accounting_review(cases)


def prepare(plan, context_id, selection_id):
    """Bind and preflight the joint search, but do not run or publish it."""
    context = require_current(plan, context_id, selection_id)
    config = configuration()
    identity = digest(dict(context_id=context_id, selection_id=selection_id, configuration=config))
    with lock(plan) as base:
        directory = base/identity
        if directory.exists():
            if not (directory/'prepared.json').exists():
                raise ValueError('An incomplete preparation is retained for these inputs; inspect it before preparing again')
            return admitted(plan, identity)[1]
        directory.mkdir(mode=0o700)
        inputs = joint.prepare_current(plan, context)
        if config['lot_selection'] is not None:
            for job in inputs['jobs']:
                policies = [job['trial']['params']] + [p['params'] for p in job.get('conditional_policies', {}).get('policies', [])]
                for params in policies:
                    native_check.require_lot_selection(params, config)
        if inputs.get('selection_id') != selection_id:
            raise ValueError('Prepared broker proposals changed the selected lives')
        if config['opening_accounting'] is not None:
            inputs = native_accounting.bind(inputs,
                native_accounting.sources(config['opening_accounting'], inputs['selected']))
        elif config['opening_accounting_source'] is not None:
            inputs, _ = native_accounting_prepare.cached(inputs, context['binary'],
                config['opening_accounting_source'], directory/'accounting-preparations',
                lifecycle_template=config['settings'].get('lifecycle_template'))
        design = native_search.prepare(inputs, context['binary'], config['settings'],
            {float(k):v for k,v in config['risk_models'].items()}, config['exploration'], config['confirmation'],
            config['excluded_worlds'], directory/'search', path_budget=config['path_budget'])
        reviewed_model = model_review(design)
        reasons = reviewed_model['blockers']
        require_current(plan, context_id, selection_id)
        if any(sha(path) != expected for path,expected in config['source_files'].items()):
            raise ValueError('Native search configuration changed during preparation')
        record = seal(dict(schema_version=1,kind='prepared_native_recommendation',
            attempt_id=identity,context_id=context_id,selection_id=selection_id,
            configuration=config,design_sha256=design['content_sha256'],
            maximum_path_evaluations=design['maximum_path_evaluations'],
            blockers=reasons,model_review=reviewed_model,ready=not reasons,worlds_generated=0,
            recommendation_eligible=False,execution_authority=False))
        write(directory/'prepared.json',record)
        return record


def admitted(plan, identity):
    if (not isinstance(identity,str) or len(identity)!=64
            or any(c not in '0123456789abcdef' for c in identity)):
        raise ValueError('A prepared native search identity is required')
    directory = allocation.root(plan)/'native-searches'/identity
    record = read_sealed(directory/'prepared.json')
    if (record['schema_version'] != 1 or record['kind'] != 'prepared_native_recommendation'
            or record['attempt_id'] != identity or record['worlds_generated'] != 0
            or record['recommendation_eligible'] is not False or record['execution_authority'] is not False
            or digest(dict(context_id=record['context_id'],selection_id=record['selection_id'],
                           configuration=record['configuration'])) != identity):
        raise ValueError('Changed prepared native search')
    require_current(plan,record['context_id'],record['selection_id'])
    if configuration() != record['configuration']:
        raise ValueError('The prepared native search configuration changed')
    _, design, _ = native_search.check(directory/'search')
    reviewed_model = model_review(design)
    reasons = reviewed_model['blockers']
    if (design['content_sha256'] != record['design_sha256']
            or design['maximum_path_evaluations'] != record['maximum_path_evaluations']
            or reasons != record['blockers']
            or reviewed_model != record.get('model_review')
            or record['ready'] != (not reasons)):
        raise ValueError('The prepared native search differs from its admission evidence')
    return directory,record


def claim_worlds(base, record):
    """Conservatively consume both rosters before starting any native worlds.

    Failed or interrupted attempts retain their claim; automatic retries cannot
    reuse a holdout, even under a changed config/selection. Protected external
    study rosters remain excluded by configuration and are never mutated here.
    """
    path = base/'world-claims.json'
    claims = read_sealed(path) if path.exists() else seal(dict(schema_version=1,attempts={}))
    proposed = record['configuration']['exploration'] + record['configuration']['confirmation']
    used = {world for worlds in claims['attempts'].values() for world in worlds}
    if set(proposed) & used:
        raise ValueError('These search worlds were already claimed; preserve the attempt and declare fresh rosters')
    claims['attempts'][record['attempt_id']] = proposed
    allocation.atomic(path,seal(claims))


def run(plan, identity):
    """Explicit calculation followed by native validation and atomic publication."""
    with lock(plan) as base:
        directory, record = admitted(plan, identity)
        if not record['ready']:
            raise ValueError('Cannot run this recommendation model: '+'; '.join(record['blockers']))
        search = directory/'search'
        if not (search/'result.json').exists():
            claim_worlds(base,record)
            def refine(inputs, center):
                require_current(plan,record['context_id'],record['selection_id'])
                return joint.refine_current(inputs,center)
            native_search.run(search,refine=refine)
        # A completed attempt can be revalidated/published without generating
        # more worlds. The publisher re-audits native comparison and confirmation.
        admitted(plan,identity)
        _,_,_,result,_ = native_search.completed(search)
        review = joint.review_current(record['context_id'],record['selection_id'],
                                      result['proposal_id'],result['candidate']['id'])
        publication = recommendation.prepare(plan,search,review,expected_selection_id=record['selection_id'])
        return recommendation.publish(plan,publication)
