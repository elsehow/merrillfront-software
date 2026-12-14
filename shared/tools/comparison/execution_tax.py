"""Validate native tax-evidence transport; no tax assessment or inference."""
import math
from datetime import date
from decimal import Decimal, InvalidOperation
from uuid import UUID



def canadian_history_gaps(diagnostic):
    """Validate source-coverage diagnostics without deciding loss treatment."""
    if 'missing_history' not in diagnostic:
        return
    try:
        history = diagnostic['missing_history']
        if (diagnostic.get('reason') != 'incomplete_replacement_evidence'
                or not isinstance(diagnostic.get('source'), dict)
                or not isinstance(history, dict)
                or set(history) != {'requested_from', 'through', 'checkpoint', 'accounts'}):
            raise ValueError('invalid coverage context')
        def day(raw):
            value = date.fromisoformat(raw)
            if value.isoformat() != raw:
                raise ValueError('noncanonical date')
            return value
        start, end, checkpoint = (day(history[k]) for k in ('requested_from', 'through', 'checkpoint'))
        if not start <= checkpoint <= end or not start <= day(diagnostic['at']) <= end:
            raise ValueError('invalid coverage interval')
        accounts = history['accounts']
        if not isinstance(accounts, dict) or not accounts:
            raise ValueError('missing account coverage')
        fields = {
            'missing_report': set(), 'starts_after_requested': set(), 'ends_before_checkpoint': set(),
            'unmapped_instrument': {'trade_id'}, 'conflicting_instrument': {'trade_id'},
            'unclassified_acquisition': {'trade_id'}, 'unresolved_position': {'position_row'},
            'unbound_opening_lot': {'lot'}, 'unreconciled_adjustments': {'count'},
            'unreconciled_corporate_actions': {'count'}, 'unreconciled_transfers': {'count'},
        }
        for account, prefix in accounts.items():
            if (str(UUID(account)) != account or not isinstance(prefix, dict)
                    or set(prefix) not in ({'report', 'gaps'}, {'report', 'gaps', 'declarations'})
                    or not isinstance(prefix['gaps'], list)
                    or not prefix['gaps']):
                raise ValueError('invalid account coverage')
            declarations = prefix.get('declarations', [])
            if not isinstance(declarations, list) or ('declarations' in prefix and not declarations):
                raise ValueError('invalid declaration references')
            for declared in declarations:
                if (not isinstance(declared, dict)
                        or set(declared) != {'from', 'through', 'source_sha256'}
                        or not day(declared['from']) <= day(declared['through']) <= checkpoint
                        or day(declared['through']) < start):
                    raise ValueError('invalid declaration coverage')
                value = declared['source_sha256']
                if not isinstance(value, str) or len(value) != 64 or any(c not in '0123456789abcdef' for c in value):
                    raise ValueError('invalid declaration source')
            report = prefix['report']
            if report is not None:
                if not isinstance(report, dict) or set(report) != {'from','through','statement_sha256','positions_sha256'}:
                    raise ValueError('invalid report coverage')
                if day(report['from']) > day(report['through']):
                    raise ValueError('reversed report dates')
                for key in ('statement_sha256','positions_sha256'):
                    value = report[key]
                    if not isinstance(value, str) or len(value) != 64 or any(c not in '0123456789abcdef' for c in value):
                        raise ValueError('invalid report identity')
            for gap in prefix['gaps']:
                if (not isinstance(gap, dict) or gap.get('reason') not in fields
                        or set(gap) != fields[gap['reason']] | {'reason'}):
                    raise ValueError('invalid gap fields')
                reason = gap['reason']
                if reason == 'missing_report' and report is not None:
                    raise ValueError('reported account labeled missing')
                if reason == 'starts_after_requested' and (report is None or day(report['from']) <= start):
                    raise ValueError('incorrect prefix gap')
                if reason == 'ends_before_checkpoint' and (report is None or day(report['through']) >= checkpoint):
                    raise ValueError('incorrect suffix gap')
                for key in fields[reason]:
                    value = gap[key]
                    if key in ('count', 'position_row'):
                        if type(value) is not int or value < (1 if key == 'count' else 0):
                            raise ValueError('invalid record index/count')
                    elif not isinstance(value, str) or not value or (key == 'lot' and str(UUID(value)) != value):
                        raise ValueError('invalid gap identity')
            if report is None and prefix['gaps'] != [{'reason':'missing_report'}]:
                raise ValueError('unreported account has reported-record gaps')
    except (KeyError, TypeError, ValueError, AttributeError) as error:
        raise ValueError('Native execution tax evidence has invalid blocker history coverage') from error


def canadian_blocker_source(diagnostic):
    """Validate optional native disposition detail; never assess its tax cost.

    Older retained diagnostics have no source detail. New details must preserve
    the first unresolved transaction and its nominal CAD amounts, including a
    signed raw gain. That gain is neither a denied loss nor a materiality bound.
    """
    from .basis_window import validate as validate_basis_window
    from .purchase_bounds import validate as validate_purchase_bounds
    validate_basis_window(diagnostic)
    canadian_history_gaps(diagnostic)
    validate_purchase_bounds(diagnostic)
    if 'source' not in diagnostic and 'property' not in diagnostic:
        return
    try:
        source, prop = diagnostic['source'], diagnostic['property']
        if source is None:
            if diagnostic['transaction'] is not None or prop is not None:
                raise ValueError('missing bound disposition')
            return
        if (not isinstance(source, dict) or set(source) != {
                'transaction', 'at', 'member', 'account', 'lot', 'native_units', 'proceeds', 'gain'}
                or type(source['transaction']) is not int or source['transaction'] != diagnostic['transaction']
                or source['at'] != diagnostic['at']
                or not isinstance(prop, str) or not prop.strip()):
            raise ValueError('different disposition')
        for key in ('member', 'account', 'lot'):
            if not isinstance(source[key], str) or str(UUID(source[key])) != source[key]:
                raise ValueError('invalid disposition identity')
        for key in ('native_units', 'proceeds', 'gain'):
            raw = source[key]
            value = Decimal(raw) if isinstance(raw, str) else None
            if (value is None or not value.is_finite()
                    or (key == 'native_units' and value <= 0)
                    or (key == 'proceeds' and value < 0)):
                raise ValueError('invalid disposition quantity')
    except (KeyError, TypeError, ValueError, InvalidOperation, AttributeError) as error:
        raise ValueError('Native execution tax evidence has an invalid blocker source') from error


def inherited_loss_windows(row, field='unresolved_inherited_losses'):
    """Check exported source receipts, without deciding their tax treatment."""
    if field not in {'unresolved_inherited_losses', 'closed_inherited_losses'}:
        raise ValueError('Unknown inherited-loss receipt collection')
    records = row.get(field)
    if not isinstance(records, list):
        raise ValueError('Native execution tax evidence lacks inherited-loss status')
    keys = {'account', 'seller', 'heir', 'sold_at', 'inherited_at', 'source',
            'source_valuation', 'unmatched_us_shares', 'unmatched_loss_nominal_usd'}
    seen = set()
    try:
        for record in records:
            if not isinstance(record, dict) or set(record) != keys:
                raise ValueError('invalid fields')
            for name in ('account', 'seller', 'heir'):
                if str(UUID(record[name])) != record[name]:
                    raise ValueError('invalid identity')
            sold, inherited = (date.fromisoformat(record[k]) for k in ('sold_at', 'inherited_at'))
            source = record['source']
            shares, quantity = record['unmatched_us_shares'], source['quantity']
            amount = Decimal(record['unmatched_loss_nominal_usd'])
            transaction = source['acb_transaction']
            if (record['seller'] == record['heir'] or inherited < sold
                    or sold.isoformat() != record['sold_at']
                    or inherited.isoformat() != record['inherited_at']
                    or type(transaction) is not int or not 0 <= transaction < 2**64
                    or any(type(x) not in (int, float) or not math.isfinite(x) or x <= 0 for x in (shares, quantity))
                    or shares > quantity or not isinstance(record['unmatched_loss_nominal_usd'], str)
                    or not amount.is_finite() or amount <= 0
                    or not isinstance(record['source_valuation'], dict)
                    or (record['account'], transaction) in seen):
                raise ValueError('invalid inherited-loss receipt')
            seen.add((record['account'], transaction))
    except (ValueError, TypeError, KeyError, AttributeError, InvalidOperation) as error:
        raise ValueError('Native execution tax evidence has invalid inherited-loss receipts') from error
    return records


def status_roster(rows, worlds):
    """Require a complete world-indexed evidence roster, including empty queues."""
    if (not isinstance(rows, list) or any(not isinstance(r, dict) or type(r.get('seed')) is not int for r in rows)
            or sorted(r['seed'] for r in rows) != sorted(worlds)):
        raise ValueError('Native execution tax status has missing or duplicated worlds')
    for row in rows:
        inherited_loss_windows(row)
        status = row.get('canadian_finalization')
        if (not isinstance(status, dict)
                or status.get('mode') not in ('legacy_matcher', 'window_evidence_only', 'bound_window_policy', 'proved_books')
                or any(type(status.get(k)) is not int or status[k] < 0
                       for k in ('open_sale_windows', 'closed_unresolved_sales', 'unbound_opening_sales'))):
            raise ValueError('Native execution tax status lacks valid Canadian closing counts')
    return {row['seed']: row for row in rows}

