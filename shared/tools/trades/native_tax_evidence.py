"""Read actual native closing queues before publishing a household decision.

No tax calculation or scope certification. An admitted policy can still meet an
unsupported case on a sampled path. General model validation cannot erase it.
"""
import hashlib
import json
from datetime import date
from decimal import Decimal, InvalidOperation
from pathlib import Path

from tools.comparison.native_audit import sha
from tools.comparison.execution_tax import inherited_loss_windows, canadian_blocker_source
from .property_evidence import groups as property_groups

US_DEATH_CONVENTION = 'us_unmatched_loss_window_ends_at_spousal_death_assumed'


def uncertainty_class(reason):
    """Separate model-rule uncertainty from absent household observations."""
    if reason in {'intervening_pool_reduction_basis_timing', 'unsupported_basis_recipient_or_ownership_change',
                  'non_taxable_replacement_treatment_unresolved'}:
        return 'tax_rule'
    if reason in {'missing_declared_property_scope', 'incomplete_replacement_evidence', 'missing_basis_destination'}:
        return 'household_facts'
    if reason == 'window_not_complete':
        return 'observation_boundary'
    return 'accounting_evidence'


def inspect(cases):
    """Inspect every arm/world of already completed search and confirmation.

    Return exact reviewed file hashes for the publisher's final source recheck.
    Missing/malformed evidence is an error; known unresolved states are blockers.
    Zero queues do not themselves certify legal scope, basis or tax validation.
    """
    files, blockers, checked, reasons, assumptions = {}, set(), 0, {}, {}
    property_reasons, us_assumptions = {}, {}
    closed_us_windows = 0
    coverage = dict(paths_reviewed=0, paths_without_export=0, paths_with_unbound_opening_sales=0,
                    closed_sales_reviewed=0)

    def read(path, expected):
        path = Path(path).resolve()
        try:
            data = path.read_bytes()
            value = json.loads(data)
        except (OSError, ValueError) as error:
            raise ValueError('Native execution tax evidence is missing or unreadable') from error
        identity = hashlib.sha256(data).hexdigest()
        if identity != expected or sha(path) != identity or (str(path) in files and files[str(path)] != identity):
            raise ValueError('Native execution tax evidence changed during review')
        files[str(path)] = identity
        return value

    if not cases:
        raise ValueError('Native execution tax evidence has no completed cases')
    for root, binding, inputs, completion in cases.values():
        root = Path(root)
        arms = ['hold', *[c['id'] for c in inputs['request']['candidates']]]
        if (not binding['jobs'] or not binding['batches'] or any(not b for b in binding['batches'])
                or len(set(arms)) != len(arms)
                or any(not isinstance(a, str) or Path(a).name != a or a in ('.', '..') for a in arms)
                or [w for batch in binding['batches'] for w in batch] != binding['world_ids']
                or binding['world_ids'] != sorted(set(binding['world_ids']))
                or any(type(w) is not int or not 0 <= w < 2**64 for w in binding['world_ids'])):
            raise ValueError('Native execution tax evidence has an invalid arm/world roster')
        for job in binding['jobs']:
            folder = (root/job['folder']).resolve()
            if not folder.is_relative_to(root.resolve()):
                raise ValueError('Native execution tax evidence escaped its bound case')
            # Preflight is JSONL; source identity and semantics were already
            # checked by native_search.completed, not independently inferred here.
            from .native_jobs import rows as validation_rows
            validation = validation_rows(folder/'validation.jsonl')
            if [r['opening_trade']['id'] for r in validation] != arms:
                raise ValueError('Native execution tax evidence differs from preflight arms')
            policies = {
                r['opening_trade']['id']: ((r['provenance'].get('household', {})
                    .get('opening_accounting') or {}).get('canadian_finalization') or {}).get('sha256')
                for r in validation
            }
            retained = completion.get('execution_tax_files', {}).get(job['life'])
            if not isinstance(retained, list) or len(retained) != len(binding['batches']):
                raise ValueError('Native execution tax evidence was not bound at completion')
            for index, worlds in enumerate(binding['batches']):
                record = retained[index]
                batch = folder/f'batch-{index:04d}'
                names = {f'audit/tax.{arm}.json' for arm in arms}
                if (not isinstance(record, dict)
                        or record.get('directory') != str(batch.relative_to(root.resolve()))
                        or record.get('world_ids') != worlds or set(record.get('files_sha256', {})) != names):
                    raise ValueError('Native execution tax evidence differs from its completed batch')
                for arm in arms:
                    name = f'audit/tax.{arm}.json'
                    rows = read(batch/name, record['files_sha256'][name])
                    if (not isinstance(rows, list)
                            or any(not isinstance(r, dict) or type(r.get('seed')) is not int for r in rows)
                            or sorted(r['seed'] for r in rows) != worlds):
                        raise ValueError('Native execution tax evidence has missing or duplicate worlds')
                    for row in rows:
                        us = row.get('us_replacement')
                        if us is None:
                            blockers.add('Native US replacement accounting lacks bound spouse scope evidence.')
                        else:
                            if (not isinstance(us, dict) or set(us) not in (
                                    {'mode', 'spousal_relationships', 'assumptions_used'},
                                    {'mode', 'spousal_relationships', 'assumptions_used', 'inheritance_policy'})
                                    or not isinstance(us['mode'], str)
                                    or us['mode'] not in {'same_owner_and_plan_spouses_v1', 'unbound_spousal_scope'}
                                    or type(us['spousal_relationships']) is not int or us['spousal_relationships'] < 0
                                    or not isinstance(us['assumptions_used'], list)
                                    or any(code not in {'us_spouse_ira_permanent_denial_assumed', US_DEATH_CONVENTION} for code in us['assumptions_used'])
                                    or us['assumptions_used'] != sorted(set(us['assumptions_used']))
                                    or (us['assumptions_used'] and not us['spousal_relationships'])):
                                raise ValueError('Native US replacement accounting has invalid spouse scope evidence')
                            if us['mode'] != 'same_owner_and_plan_spouses_v1':
                                blockers.add('Native US replacement accounting did not bind the plan marriage scope.')
                            if 'inheritance_policy' in us and (not isinstance(us['inheritance_policy'], str)
                                    or us['inheritance_policy'] not in {'unresolved', US_DEATH_CONVENTION}):
                                raise ValueError('Native US replacement accounting has invalid inheritance policy evidence')
                            if us.get('inheritance_policy') != US_DEATH_CONVENTION:
                                blockers.add('Native US replacement accounting lacks its declared inheritance convention.')
                            for code in us['assumptions_used']:
                                group = us_assumptions.setdefault(code, dict(paths=0, uncertainty_class='tax_rule',
                                    first=dict(file=str((batch/name).resolve()), seed=row['seed'], code=code)))
                                group['paths'] += 1
                        interrupted = inherited_loss_windows(row)
                        if 'closed_inherited_losses' not in row:
                            blockers.add('Native US replacement accounting lacks closed inheritance receipts.')
                            closed = []
                        else:
                            closed = inherited_loss_windows(row, 'closed_inherited_losses')
                        used_death_convention = isinstance(us, dict) and US_DEATH_CONVENTION in us['assumptions_used']
                        if (bool(closed) != used_death_convention
                                or (closed and (us.get('inheritance_policy') != US_DEATH_CONVENTION
                                    or us['mode'] != 'same_owner_and_plan_spouses_v1'))
                                or {(r['account'], r['source']['acb_transaction']) for r in closed}.intersection(
                                    (r['account'], r['source']['acb_transaction']) for r in interrupted)):
                            raise ValueError('Native execution tax evidence has inconsistent closed inheritance receipts')
                        closed_us_windows += len(closed)
                        if interrupted:
                            blockers.add('Native US replacement losses remain unresolved after inheritance.')
                            group = reasons.setdefault('inheritance_replacement_scope_unresolved', dict(
                                paths=0, occurrences=0, uncertainty_class='tax_rule',
                                first=dict(file=str((batch/name).resolve()), seed=row['seed'],
                                           **interrupted[0])))
                            group['paths'] += 1
                            group['occurrences'] += len(interrupted)
                        status = row.get('canadian_finalization')
                        if not isinstance(status, dict):
                            raise ValueError('Native execution tax evidence lacks closing status')
                        counts = ('open_sale_windows', 'closed_unresolved_sales', 'unbound_opening_sales')
                        if any(type(status.get(k)) is not int or status[k] < 0 for k in counts):
                            raise ValueError('Native execution tax evidence has invalid closing counts')
                        groups = property_groups(row)
                        if groups is None:
                            coverage['paths_without_export'] += 1
                        elif status['unbound_opening_sales']:
                            coverage['paths_with_unbound_opening_sales'] += 1
                        else:
                            coverage['paths_reviewed'] += 1
                            coverage['closed_sales_reviewed'] += status['closed_unresolved_sales']
                            path_reasons = set()
                            for item in groups:
                                first = item['first']
                                reason = first['reason']
                                group = property_reasons.setdefault(reason, dict(paths=0, property_groups=0,
                                    pending_sales=0, uncertainty_class=uncertainty_class(reason),
                                    first=dict(file=str((batch/name).resolve()), seed=row['seed'], **first)))
                                group['property_groups'] += 1
                                group['pending_sales'] += item['pending_sales']
                                path_reasons.add(reason)
                            for reason in path_reasons:
                                property_reasons[reason]['paths'] += 1
                        diagnostic = row.get('canadian_finalization_blocker')
                        if diagnostic is not None:
                            if (not isinstance(diagnostic, dict)
                                    or set(diagnostic) not in ({'transaction', 'at', 'reason'},
                                        {'transaction', 'at', 'reason', 'source', 'property'},
                                        {'transaction', 'at', 'reason', 'source', 'property', 'missing_history'},
                                        {'transaction', 'at', 'reason', 'source', 'property', 'missing_history', 'missing_purchase_bounds'},
                                        {'transaction', 'at', 'reason', 'source', 'property', 'basis_window'})
                                    or not isinstance(diagnostic['reason'], str) or not diagnostic['reason']
                                    or not isinstance(diagnostic['at'], str)
                                    or (diagnostic['transaction'] is not None and
                                        (type(diagnostic['transaction']) is not int or not 0 <= diagnostic['transaction'] < 2**64))
                                    or not (status['closed_unresolved_sales'] or status['unbound_opening_sales'])):
                                raise ValueError('Native execution tax evidence has an invalid blocker diagnostic')
                            try:
                                if date.fromisoformat(diagnostic['at']).isoformat() != diagnostic['at']:
                                    raise ValueError('noncanonical date')
                            except ValueError as error:
                                raise ValueError('Native execution tax evidence has an invalid blocker date') from error
                            canadian_blocker_source(diagnostic)
                            reason = diagnostic['reason']
                            group = reasons.setdefault(reason, dict(paths=0, uncertainty_class=uncertainty_class(reason), first=dict(
                                file=str((batch/name).resolve()), seed=row['seed'], **diagnostic)))
                            group['paths'] += 1
                        warnings = row.get('canadian_tax_assumptions', [])
                        if not isinstance(warnings, list):
                            raise ValueError('Native execution tax assumptions must be a list')
                        seen_assumptions, transaction_facts, path_codes = set(), {}, set()
                        for warning in warnings:
                            if (not isinstance(warning, dict)
                                    or set(warning) != {'transaction','source_at','applied_at','code','denied_nominal_cad'}
                                    or type(warning['transaction']) is not int
                                    or not 0 <= warning['transaction'] < 2**64
                                    or not isinstance(warning['code'], str) or not warning['code'].strip()
                                    or not isinstance(warning['denied_nominal_cad'], str)):
                                raise ValueError('Native execution tax assumption is malformed or duplicated')
                            try:
                                source_at, applied_at = (date.fromisoformat(warning[k]) for k in ('source_at','applied_at'))
                                amount = Decimal(warning['denied_nominal_cad'])
                                if (source_at.isoformat() != warning['source_at'] or applied_at.isoformat() != warning['applied_at']
                                        or applied_at <= source_at or not amount.is_finite() or amount <= 0):
                                    raise ValueError('invalid assumption date or amount')
                            except (TypeError, ValueError, InvalidOperation) as error:
                                raise ValueError('Native execution tax assumption has invalid dates or loss amount') from error
                            key = warning['transaction'], warning['code']
                            facts = source_at, applied_at, amount
                            if (key in seen_assumptions or
                                    transaction_facts.setdefault(warning['transaction'], facts) != facts):
                                raise ValueError('Native execution tax assumption is duplicated or inconsistent')
                            seen_assumptions.add(key)
                            group = assumptions.setdefault(warning['code'], dict(paths=0, occurrences=0,
                                uncertainty_class='tax_rule', first=dict(file=str((batch/name).resolve()), seed=row['seed'], **warning)))
                            group['occurrences'] += 1
                            path_codes.add(warning['code'])
                        for code in path_codes:
                            assumptions[code]['paths'] += 1
                        # A custody opening's losses are matched on the proved
                        # books at the end of their period (ITA s. 54); no
                        # evidence policy is admitted or bound any more.
                        if (status.get('mode') != 'proved_books' or policies[arm] is not None
                                or status.get('policy_sha256') is not None):
                            blockers.add('Native Canadian loss accounting did not run on the proved books.')
                        if status['open_sale_windows']:
                            blockers.add('Native Canadian sale windows remain open at the end of a sampled path.')
                        if status['closed_unresolved_sales']:
                            blockers.add('Native Canadian loss accounting has unresolved closed sales.')
                        if status['unbound_opening_sales']:
                            blockers.add('Native Canadian opening sales lack bound accounting history.')
                        checked += 1
    return dict(schema_version=1, kind='native_execution_tax_evidence',
                paths_checked=checked, files_sha256=files, blockers=sorted(blockers),
                first_unresolved_sale_reasons=dict(sorted(reasons.items())),
                property_unresolved_sale_reasons=dict(sorted(property_reasons.items())),
                property_group_coverage=coverage,
                tax_rule_assumptions_used=dict(sorted(assumptions.items())),
                us_tax_rule_assumptions_used=dict(sorted(us_assumptions.items())),
                closed_us_inherited_loss_windows=closed_us_windows,
                certifies_tax_scope=False, execution_authority=False)
