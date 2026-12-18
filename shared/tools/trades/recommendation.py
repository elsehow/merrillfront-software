"""Read the last published recommendation for Plan, Check and broker review.

Nothing here publishes: the native search that produced publications is gone.
This module only re-reads a sealed publication and revokes it when the
selection, household inputs or any source file it names has changed. It never
computes utility or grants permission to place orders.
"""
import json

from . import allocation, native_accounting, native_market
from tools.comparison.native_audit import sha
from tools.comparison.study import read_sealed
from tools.runs import native_reference


def selection(plan, context):
    saved = json.loads((allocation.root(plan)/'selection.json').read_text())
    if saved['context_id'] != context['id'] or not saved['selected']:
        raise ValueError('The current selected lives are required for publication')
    return saved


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
