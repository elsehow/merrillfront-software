"""Strict JSON for retained broker objects, and the identity of the software that wrote them.

Strict JSON preserves Decimal order limits and lot quantities across process
restarts. Restoring never solves anything.
"""
from dataclasses import fields
from decimal import Decimal
import hashlib
from pathlib import Path

from .optimizer.trade_plan import TradePlan, SellAction, BuyAction


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _software_paths():
    # Both source checkouts and installed releases import this package.
    paths = list(Path(__file__).resolve().parent.rglob('*.py'))
    from .merrillfront_tax import binary_path
    tax_binary=binary_path()
    from .optimizer.native import binaries
    for binary in (tax_binary, *binaries()):
        if binary.is_file():
            paths.append(binary)
    return paths


def sources(extra_files=()):
    return {str(Path(p).resolve()): sha(p) for p in (*_software_paths(), *extra_files)}


def decimal_json(value):
    if isinstance(value,Decimal) and value.is_finite():
        return {'$decimal':str(value)}
    raise TypeError('Unsupported or nonfinite broker artifact value')


def restore_decimal(value):
    if '$decimal' not in value: return value
    if set(value)!={'$decimal'} or not isinstance(value['$decimal'],str):
        raise ValueError('Invalid decimal in broker artifact')
    result=Decimal(value['$decimal'])
    if not result.is_finite(): raise ValueError('Nonfinite decimal in broker artifact')
    return result


def construct(kind, value):
    if not isinstance(value,dict) or set(value)!={f.name for f in fields(kind)}:
        raise ValueError('Unsupported broker object schema')
    value=dict(value)
    if kind is TradePlan:
        value['deferred_for_lt']=tuple(tuple(v) for v in value.get('deferred_for_lt',()))
        value['sells']=tuple(construct(SellAction,v) for v in value['sells'])
        value['buys']=tuple(construct(BuyAction,v) for v in value['buys'])
        value['planning_warnings']=tuple(value['planning_warnings'])
    elif kind in (SellAction,BuyAction):
        value['exposure']=tuple(tuple(v) for v in value['exposure'])
    return kind(**value)
