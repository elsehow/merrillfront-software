"""Explicit policy-and-basket adapter using the same native outcome intake.

Only held allocation shares vary inside the conditional policy. The native
producer validates this boundary before sampling. All other policy, accounting,
household, preference and world identities remain required for pairing. This
exports evidence; it does not choose a life or publish a recommendation.
"""
from copy import deepcopy
import math
import re

from . import native
from .contract import digest


def _joint(receipt):
    value = receipt['decision'].get('joint_intervention', {})
    if (value.get('schema_version') != 1
            or value.get('kind') != 'conditional_allocation_and_opening_trade'
            or value.get('execution_authority') is not False):
        raise ValueError('native joint intervention receipt required')
    for key in ('set_sha256', 'policy_frame_sha256', 'policy_sha256', 'intervention_sha256'):
        if not re.fullmatch('[0-9a-f]{64}', str(value.get(key, ''))):
            raise ValueError('missing joint policy identity: ' + key)
    return value


def _frame(params):
    frame = deepcopy(params)
    schema = frame.get('schema_version')
    accounting = frame.get('accounting')
    if (type(schema) is not int or schema not in (1, 2)
            or not isinstance(frame.get('shared'), list)
            or (schema == 1 and accounting is not None)
            or (schema == 2 and not isinstance(accounting, dict))):
        raise ValueError('typed conditional policy required')
    for stretch in frame['shared']:
        held = stretch.get('held_stock')
        if type(held) not in (float, int) or not math.isfinite(held) or not 0 <= held <= 1:
            raise ValueError('invalid declared allocation')
        stretch['held_stock'] = None
    return frame


def _check_receipt(receipt, design):
    native.check_receipt(receipt, design)
    joint = _joint(receipt)
    expected = design.get('scenario_inputs', {}).get('conditional_policy_set_sha256')
    if expected != joint['set_sha256']:
        raise ValueError('joint allocation set differs from the declared study')
    _frame(receipt['decision']['params'])


def _provenance(receipt, source):
    joint = _joint(receipt)
    decision = receipt['decision']
    result = native.provenance(receipt, source)
    result['accounting'] = digest(dict(
        binding=receipt['binding'], policy=decision['strategy'],
        params=_frame(decision['params']), retirement=decision.get('retirement_continuation'),
        scope=native.SCOPE, declared_set=joint['set_sha256'],
        native_policy_frame=joint['policy_frame_sha256']))
    intervention = dict(policy=decision['params'],
        opening_trade=decision['opening_trade']['intervention_sha256'], joint=joint)
    reference = native.reference_declaration(receipt)
    if reference is not None:
        intervention['accounted_reference'] = reference
    if decision.get('reference_refresh') is not None:
        intervention['reference_refresh'] = decision['reference_refresh']
    result['decision'] = digest(intervention)
    return result


def template(validation_rows, design):
    return native.template(validation_rows, design,
        _check_receipt=_check_receipt, _provenance=_provenance)


def export(directory, design, expected_template):
    return native.export(directory, design, expected_template,
        _check_receipt=_check_receipt, _provenance=_provenance)
