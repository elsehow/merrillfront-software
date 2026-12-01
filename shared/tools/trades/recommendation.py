"""One atomic, current-input recommendation for Plan, Check and broker review.

The native search owns economics. This module checks retained evidence and
publishes its exact basket/policy together. It never computes utility or grants
permission to place orders. Unsupported accounting cannot acquire authority by
changing an offline result's status field.
"""
from contextlib import contextmanager
from copy import deepcopy
import fcntl
import json
from pathlib import Path

from . import allocation, joint, native_accounting, native_jobs, native_search, native_choice, native_market, native_tax_evidence, native_model_scope
from .identity import digest
from tools.comparison.contract import seal
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed
from tools.runs import native_plan, native_reference


@contextmanager
def selection_lock(plan):
    directory = allocation.root(plan)
    directory.mkdir(parents=True, exist_ok=True)
    with (directory/'selection.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield directory


def selection(plan, context):
    saved = json.loads((allocation.root(plan)/'selection.json').read_text())
    if saved['context_id'] != context['id'] or not saved['selected']:
        raise ValueError('The current selected lives are required for publication')
    return saved


def accounting_blockers(cases):
    return accounting_review(cases)['blockers']


def accounting_review(cases):
    """Consume native capabilities for every life, arm and sensitivity."""
    blockers, all_rows = set(), []
    if not cases:
        blockers.add('Native accounting evidence is missing.')
    for folder, binding, _, _ in cases.values():
        if not binding['jobs']:
            blockers.add('Native accounting evidence is missing.')
        for job in binding['jobs']:
            rows = native_jobs.rows(folder/job['folder']/'validation.jsonl')
            if not rows:
                blockers.add('Native accounting evidence is missing.')
            all_rows.extend(rows)
    review = native_model_scope.review(all_rows)
    review['blockers'] = sorted(blockers | set(review['blockers']))
    return review


def broker_files(plan, review):
    """Bind the typed broker artifact and source set; arithmetic stays there."""
    artifact=review['artifact'];path=Path(artifact['path']).resolve()
    parent=(allocation.root(plan)/'broker-proposals').resolve()
    if (path.parent!=parent or path.name!=artifact['identity']+'.json'
            or sha(path)!=artifact['sha256']):
        raise ValueError('Retained broker artifact changed or is outside its private cache')
    record=json.loads(path.read_text())
    envelope=record['envelope']
    if (digest(record)!=artifact['identity'] or record['kind']!='retained_joint_broker_proposals'
            or record['schema_version']!=1 or record['source_files']!=review['source_files']
            or any(envelope[k]!=review[k] for k in ('proposal_id','context_id','selection_id','broker_book_sha256'))
            or review['candidate'] not in envelope['opening_request']['candidates']
            or any(sha(p)!=expected for p,expected in record['source_files'].items())):
        raise ValueError('The broker artifact differs from its current review')
    return {**record['source_files'],str(path):artifact['sha256']}


def prepare(plan, directory, broker_review, *, expected_selection_id):
    """Reviewable complete record; no mutation of the active recommendation."""
    root, design, inputs, result, cases = native_search.completed(directory)
    context = allocation.context(plan)
    saved = selection(plan, context)
    if (allocation.selection_id(saved) != expected_selection_id or context['id'] != result['context_id']
            or result.get('selection_id') != expected_selection_id
            or sorted(saved['selected']) != result['selected']
            or inputs['broker_proposals']['broker_book_sha256'] != context['snapshot']['book_sha256']):
        raise ValueError('Household, broker or selected lives changed during search')
    blockers = accounting_blockers(cases)
    if blockers:
        raise ValueError('Cannot publish this model: '+'; '.join(blockers))
    # Scouting influences the refinement center; fresh confirmation can encounter
    # unsupported tax cases absent in exploration. Inspect all evaluated arms,
    # not only the eventual winner or the zero-world capability declaration.
    execution_cases = {'scout': native_choice.load_run(root/'scout'),
                       **{f'exploration-{scale}': case for scale, case in cases.items()}}
    confirmation_cases = {}
    if result.get('confirmation_sha256'):
        confirmation_cases = {scale: native_choice.load_run(root/'confirmation'/f'risk-{scale}')
                              for scale in cases}
        execution_cases.update({f'confirmation-{scale}': case for scale, case in confirmation_cases.items()})
    model_review = accounting_review(execution_cases)
    blockers = list(model_review['blockers'])
    execution_tax = native_tax_evidence.inspect(execution_cases)
    blockers.extend(execution_tax['blockers'])
    if blockers:
        raise ValueError('Cannot publish this model: '+'; '.join(sorted(set(blockers))))
    for path, expected in design['source_inputs'].items():
        if sha(path) != expected:
            raise ValueError('The current engine or model inputs changed during search')
    study = allocation.load_policy_inputs(context)
    policies = inputs.get('policy_roots')
    if not policies or result['root_label'] not in policies:
        raise ValueError('The native search must retain its evaluated policy schedules')
    target = allocation.native_receipt(study, result['selected'], context['snapshot'], policies,
        result['root_label'], dict(inputs_id=inputs['inputs_id'], search_result_sha256=result['content_sha256']))
    candidate = result['candidate']
    # Export is deterministic and generates no futures. Check the actual native
    # policy for each life before exposing its Plan/Check chain in the receipt.
    chosen = {job['life']: next(p for p in job['conditional_policies']['policies']
                               if p['id'] == candidate['id']) for job in inputs['jobs']}
    accounting = native_accounting.from_jobs(inputs['jobs'])
    market = native_market.validate(inputs.get('market_inputs'), (row['params'] for row in chosen.values()))
    handoff = allocation.declared_native_policy(plan, context, policies[result['root_label']],
        evaluated={life:row['params'] for life,row in chosen.items()},
        **(dict(market_inputs=market) if market is not None else {}))
    if any(native_market.exported(item) != market for item in handoff['exports']):
        raise ValueError('Current Plan market inputs differ from native evaluation')
    exported = {row['life']: row['params'] for item in handoff['exports'] for row in item['policies']}
    if (handoff['policy']['status'] != 'complete'
            or {life: row['params'] for life,row in chosen.items()} != exported
            or set(exported) != set(result['selected'])):
        raise ValueError('The current Plan continuation differs from the evaluated native policies')
    if (broker_review.get('kind') != 'joint_broker_review'
            or broker_review.get('context_id') != context['id']
            or broker_review.get('proposal_id') != result['proposal_id']
            or broker_review.get('candidate') != candidate
            or broker_review.get('broker_book_sha256') != context['snapshot']['book_sha256']
            or broker_review.get('target_weights') != target['weights']
            or broker_review.get('selection_id') != expected_selection_id
            or broker_review.get('execution_authority') is not False):
        raise ValueError('Broker review differs from the exact native basket and target')
    retained=broker_files(plan,broker_review)
    if joint.review_current(context['id'],expected_selection_id,result['proposal_id'],candidate['id'])!=broker_review:
        raise ValueError('The broker review changed before publication')
    # Bind the actual native policies, not only the initial percentage.
    policy_ids = {life: digest(row) for life,row in chosen.items()}
    projection_case = confirmation_cases.get(1., cases[1.])
    outcomes = native_plan.from_case(projection_case, candidate['id'], require_reference=True)
    references = {life: native_reference.embedded(outcome['evidence']['accounted_reference'])
                  for life, outcome in outcomes.items()}
    if (set(references) != set(chosen)
            or any(reference['receipt']['inputs']['policy'] != chosen[life]['params']
                   for life, reference in references.items())):
        raise ValueError('Captured references differ from the evaluated native policies')
    opening_request = deepcopy(inputs['request'])
    opening_request['candidates'] = [deepcopy(candidate)]
    files = {str(p): sha(p) for p in root.rglob('*') if p.is_file()}
    files.update(design['source_inputs'])
    files.update(retained)
    files[str(Path(__file__).resolve())] = sha(__file__)
    files[str(Path(native_plan.__file__).resolve())] = sha(native_plan.__file__)
    files[str(Path(native_reference.__file__).resolve())] = sha(native_reference.__file__)
    for _, binding, _, _ in cases.values():
        files.update(binding['sources'])
    files.update(native_market.files(market))
    files.update(native_accounting.files(inputs['jobs']))
    if any(files.get(path) != expected for path, expected in execution_tax['files_sha256'].items()):
        raise ValueError('Native execution tax evidence changed after review')
    files[str(Path(native_tax_evidence.__file__).resolve())] = sha(native_tax_evidence.__file__)
    files[str(Path(native_model_scope.__file__).resolve())] = sha(native_model_scope.__file__)
    record = dict(schema_version=1, kind='household_joint_recommendation',
        context_id=context['id'], selection_id=expected_selection_id, selected=result['selected'],
        search_directory=str(root), search_result_sha256=result['content_sha256'],
        inputs_id=inputs['inputs_id'], proposal_id=result['proposal_id'],
        root_label=result['root_label'], candidate=candidate, reason=result['reason'],
        target=target, policy=handoff['policy'], policy_projection=allocation.policy_projection(study,handoff['policy'],native_outcomes=outcomes),
        policy_ids=policy_ids, broker_review=broker_review,
        native_policies={life: row['params'] for life,row in chosen.items()},
        accounted_references=references,
        opening_accounting=accounting,
        execution_tax_evidence=execution_tax,
        model_review=model_review,
        opening_request=opening_request, evaluation_settings=cases[1.][1]['settings'],
        source_files=files, recommendation_eligible=True, execution_authority=False)
    if market is not None:
        record['market_inputs'] = deepcopy(market)
    return seal(record)


def publish(plan, record):
    """One compare-and-swap pointer after complete native/broker review."""
    if record != seal({k:v for k,v in record.items() if k != 'content_sha256'}):
        raise ValueError('Changed recommendation record')
    # Recompute from evidence; a caller cannot manufacture an eligible receipt.
    expected = prepare(plan, record['search_directory'], record['broker_review'],
                       expected_selection_id=record['selection_id'])
    if expected != record:
        raise ValueError('Recommendation no longer matches its validated evidence')
    with selection_lock(plan) as directory:
        context = allocation.context(plan)
        if (context['id'] != record['context_id']
                or allocation.selection_id(selection(plan, context)) != record['selection_id']):
            raise ValueError('The selection changed before recommendation publication')
        path = directory/'recommendations'/f"{record['content_sha256']}.json"
        if path.exists() and read_sealed(path) != record:
            raise ValueError('Immutable recommendation receipt changed')
        if not path.exists():
            allocation.atomic(path, record)
        # Preparation may finish before another writer releases this lock.
        # Recheck the same dependencies consumers check at the actual pointer
        # switch, including newly appearing formerly absent source files.
        require_current_sources(record)
        allocation.atomic(directory/'recommendation.json', dict(receipt=path.name))
    return record


def _published(plan):
    """Read one sealed publication; this alone confers no current authority."""
    directory = allocation.root(plan)
    pointer = directory/'recommendation.json'
    if not pointer.exists():
        return None
    try:
        name = json.loads(pointer.read_text())['receipt']
        if len(name) != 69 or not name.endswith('.json') or any(c not in '0123456789abcdef' for c in name[:-5]):
            return None
        record = read_sealed(directory/'recommendations'/name)
        if (record['kind'] != 'household_joint_recommendation'
                or record['content_sha256']+'.json' != name
                or record['recommendation_eligible'] is not True or record['execution_authority'] is not False):
            return None
        references = record['accounted_references']
        if set(references) != set(record['selected']) or set(references) != set(record['native_policies']):
            return None
        for life, artifact in references.items():
            receipt = artifact['receipt']
            native_reference.validate(artifact, receipt)
            descriptor = record['policy_projection']['out'][life]['evidence']['accounted_reference']
            if (receipt['inputs']['policy'] != record['native_policies'][life]
                    or any(receipt[k] != descriptor[k]
                           for k in ('input_sha256', 'observation_sha256', 'months'))):
                return None
        return record
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return None


def reference_lineage(plan):
    """Historical evaluated baseline, independent of current trade eligibility.

    Publication is not evidence of executed trades or adoption at a later date.
    Consumers must explicitly admit chronology, numeraire and policy changes
    in the native engine before using these observations for a refreshed plan.
    No source paths are read here: the sealed publication owns its observations.
    """
    record = _published(plan)
    if record is None:
        return None
    return dict(schema_version=1, kind='published_reference_lineage',
        publication_id=record['content_sha256'], context_id=record['context_id'],
        selection_id=record['selection_id'], selected=record['selected'],
        native_policies=record['native_policies'], references=record['accounted_references'],
        recommendation_eligible=False, execution_authority=False,
        refresh_admitted=False)


def require_current_sources(record):
    """One dependency check for publication and all three live consumers."""
    if any(sha(path) != expected for path,expected in record['source_files'].items()):
        raise ValueError('Recommendation sources changed before publication or use')
    market = native_market.validate(record.get('market_inputs'), record.get('native_policies', {}).values())
    if any(record['source_files'].get(path) != value for path, value in native_market.files(market).items()):
        raise ValueError('Recommendation market dependencies differ')
    accounting = native_accounting.sources(record.get('opening_accounting'), record['selected'])
    if accounting is not None and (set(accounting) != set(record['opening_accounting'])
            or any(record['source_files'].get(path) != expected for path, expected in
                   native_accounting.files([dict(opening_accounting=item) for item in accounting.values()]).items())):
        raise ValueError('Recommendation accounting dependencies differ')


def current(plan, context, saved):
    """All consumers revoke together on any changed input; no MC on reads."""
    record = _published(plan)
    if record is None:
        return None
    try:
        if record['context_id'] != context['id'] or record['selection_id'] != allocation.selection_id(saved):
            return None
        require_current_sources(record)
        return record
    except (OSError, ValueError, KeyError, TypeError):
        return None
