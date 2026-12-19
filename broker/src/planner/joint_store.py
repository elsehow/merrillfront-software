"""Strict JSON for retained broker objects.

Strict JSON preserves Decimal order limits and lot quantities across process
restarts.
"""
from decimal import Decimal


def decimal_json(value):
    if isinstance(value,Decimal) and value.is_finite():
        return {'$decimal':str(value)}
    raise TypeError('Unsupported or nonfinite broker artifact value')
