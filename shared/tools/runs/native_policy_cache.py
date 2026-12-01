"""Per-life cache for the shared native household evaluator.

Every lookup performs zero-world native admission, so a changed plan or policy
cannot reuse a stale result. Monte Carlo execution is an explicit operation;
reading, deselecting a life or selecting an already-computed life does not run it.
This cache supplies observations, not recommendation publication authority.
"""
from contextlib import contextmanager
from copy import deepcopy
import fcntl
from pathlib import Path
import tempfile

from tools.comparison.contract import seal
from tools.trades import native_accounting, native_accounting_prepare, native_jobs, native_results


class CalculationRequired(ValueError):
    pass


@contextmanager
def locked(path):
    with path.open('a') as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        yield


def evaluate(exported, binary, settings, worlds, directory, *, phase,
             excluded_worlds, allow_compute=False, batch_size=8, opening=None, reference_refreshes=None,
             opening_accounting=None, opening_accounting_source=None):
    """Return locations of complete per-life results under one declared policy.

    Native preflight owns model/input identity. Its full binding is the cache
    key, rather than a second list of economically relevant settings here.
    Failed attempts remain inspectable and are never implicitly retried.
    """
    inputs = native_jobs.policy_inputs(exported, opening=opening, reference_refreshes=reference_refreshes)
    if opening_accounting is not None and opening_accounting_source is not None:
        raise ValueError('Declare original accounting or prepared life files, not both')
    directory = Path(directory).resolve()
    if opening_accounting_source is not None:
        prepared, _ = native_accounting_prepare.cached(inputs, binary, opening_accounting_source,
            directory/'accounting-preparations', lifecycle_template=settings.get('lifecycle_template'))
        opening_accounting = native_accounting.from_jobs(prepared['jobs'])
    accounting = native_accounting.sources(opening_accounting, inputs['selected'])
    if (opening or {}).get('kind') == 'current_holdings' and accounting is None:
        raise ValueError('Current holdings require explicit native accounting evidence')
    if accounting is not None:
        native_accounting.bind(inputs, accounting)
    directory.mkdir(parents=True, exist_ok=True)
    computed = []
    records = []
    with tempfile.TemporaryDirectory(prefix='preflight-', dir=directory) as scratch:
        prepared = []
        for index, policy in enumerate(sorted(exported['policies'], key=lambda p: p['life'])):
            single = deepcopy(exported)
            single['policies'] = [policy]
            inputs = native_jobs.policy_inputs(single, opening=opening,
                reference_refreshes=None if reference_refreshes is None else {policy['life']:reference_refreshes[policy['life']]})
            if accounting is not None:
                inputs = native_accounting.bind(inputs, {policy['life']: accounting[policy['life']]})
            staged = Path(scratch)/f'life-{index:03d}'
            binding = native_jobs.preflight(inputs, binary, settings, worlds, staged,
                phase=phase, excluded_worlds=excluded_worlds, batch_size=batch_size)
            target = directory/binding['content_sha256']
            prepared.append((policy['life'], staged, target, binding))
        # Admission for all requested lives precedes any expensive evaluation.
        if not allow_compute and any(not (target/'outcomes.json').exists() for _,_,target,_ in prepared):
            raise CalculationRequired('The requested native policies require an explicit calculation')
        for life, staged, target, binding in prepared:
            with locked(directory/f"{binding['content_sha256']}.lock"):
                if not target.exists():
                    staged.rename(target)
                if not (target/'outcomes.json').exists():
                    if not allow_compute:
                        raise CalculationRequired('Native policy evaluation is incomplete')
                    # run() refuses an existing started marker. Preserve failed
                    # evidence instead of repeating worlds under the same key.
                    native_jobs.run(target)
                    computed.append(life)
                _, actual, inputs, completion = native_jobs.completed_policy(target)
                if actual != binding or inputs['selected'] != [life]:
                    raise ValueError('Cached policy differs from current native admission')
                records.append(dict(life=life, directory=str(target),
                    binding_sha256=binding['content_sha256'], completion_sha256=completion['content_sha256']))
    return seal(dict(schema_version=1, kind='conditional_policy_cache',
        selected=[r['life'] for r in records], lives=records, computed_lives=computed,
        cache_hit=not computed, worlds=worlds, opening=deepcopy(opening), opening_accounting=accounting,
        personal_life_probabilities=None,
        recommendation_eligible=False, execution_authority=False))


def observations(receipt):
    """Read one selected life at a time without re-running its Monte Carlo."""
    if receipt != seal(receipt) or receipt.get('kind') != 'conditional_policy_cache':
        raise ValueError('Changed or unsupported native cache receipt')
    if receipt['selected'] != [r['life'] for r in receipt['lives']]:
        raise ValueError('Native cache selection changed')
    for record in receipt['lives']:
        lives = native_results.policy_lives(record['directory'])
        life = next(lives)
        if (next(lives, None) is not None or life['life'] != record['life']
                or life['binding_sha256'] != record['binding_sha256']
                or life['completion_sha256'] != record['completion_sha256']
                or life.get('opening') != receipt.get('opening')
                or life.get('opening_accounting') != (receipt.get('opening_accounting') or {}).get(record['life'])
                or [p['world_id'] for p in life['paths']] != receipt['worlds']):
            raise ValueError('Native cache points to different policy observations')
        yield life
