"""Consume the engine's finite accounting contract, without tax/model logic.

This declaration permits evaluating the stated model. It never substitutes for
completed-path reconciliation, replacement-loss audits, or fresh confirmation.
The source market's broad calibration/certification flags remain unchanged.
"""
from .identity import digest


CONTRACT = 'conditional_nominal_fund_shareholder_v1'
EVIDENCE = ['source_bound_opening_accounting', 'completed_nominal_path_reconciliation',
            'all_evaluated_arms_replacement_loss_audit', 'independent_confirmation_of_selected_improvement']


def read(row):
    scope = row.get('provenance', {}).get('binding', {}).get('model_scope')
    if scope is None:
        return None  # Older exports have no scoped claim; legacy gate still applies.
    fields = {'schema_version', 'contract', 'supported', 'blockers', 'assumptions', 'required_evidence',
              'certifies_tax_law', 'certifies_market_prediction', 'recommendation_authority', 'execution_authority'}
    if (not isinstance(scope, dict) or set(scope) != fields
            or type(scope['schema_version']) is not int or scope['schema_version'] != 1
            or scope['contract'] != CONTRACT or type(scope['supported']) is not bool
            or scope['required_evidence'] != EVIDENCE
            or any(scope[key] is not False for key in ('certifies_tax_law', 'certifies_market_prediction',
                                                       'recommendation_authority', 'execution_authority'))):
        raise ValueError('Native model scope is missing or unsupported')
    for key in ('blockers', 'assumptions'):
        values = scope[key]
        if (not isinstance(values, list) or any(not isinstance(v, str) or not v.strip() for v in values)
                or values != sorted(set(values))):
            raise ValueError('Native model scope has invalid evidence categories')
    if scope['supported'] != (not scope['blockers']) or not scope['assumptions']:
        raise ValueError('Native model scope contradicts its declared support')
    return scope


def review(rows):
    blockers, assumptions, scopes = set(), set(), {}
    for row in rows:
        scope = read(row)
        if scope is None:
            binding = row['provenance'].get('binding', {})
            market = binding.get('market_inputs')
            if market is not None and market.get('calibration_validated') is not True:
                blockers.add('Dated fund calibration lacks a supported native model scope.')
            accounting = binding.get('investment_accounting', {})
            if accounting.get('tax_reference_validated') is not True:
                blockers.add('Native investment accounting lacks a supported native model scope.')
            blockers.update(accounting.get('limitations', []))
            continue
        scopes[digest(scope)] = scope
        blockers.update(scope['blockers'])
        assumptions.update(scope['assumptions'])
    return dict(blockers=sorted(blockers), assumptions=sorted(assumptions),
                native_scopes=dict(sorted(scopes.items())), certifies_tax_law=False,
                certifies_market_prediction=False, execution_authority=False)
