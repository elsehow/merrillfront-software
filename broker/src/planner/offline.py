"""Declared invented observations for the isolated development adapter.

No network fallback or write-back: missing observations are a failed demo input.
This module supplies data, never proposals, scores or recommendation authority.
"""
import json
from datetime import date, datetime, timezone
from decimal import Decimal

from .runtime import location, mode


def enabled():
    return mode() == 'demo'


def observations():
    if not enabled():
        raise ValueError('Invented broker observations require demo mode')
    value = json.loads(location('IBKR_DEMO_OBSERVATIONS').read_text())
    if (set(value) != {'schema_version', 'invented', 'as_of', 'caches'}
            or value['schema_version'] != 1 or value['invented'] is not True
            or not isinstance(value['caches'], dict)):
        raise ValueError('Unsupported invented observation fixture')
    date.fromisoformat(value['as_of'])
    return value


def timestamp():
    return datetime.combine(date.fromisoformat(observations()['as_of']),
                            datetime.min.time(), tzinfo=timezone.utc).timestamp()


def cache(name):
    value = observations()
    result = value['caches'].get(name)
    if not isinstance(result, dict) or any(k.startswith('_') for k in result):
        raise ValueError(f'Missing or invalid invented observation cache: {name}')
    if name == '.price_cache.json':
        for row in result.values():
            if (not isinstance(row, list) or len(row) != 2
                    or not Decimal(str(row[0])).is_finite() or Decimal(str(row[0])) <= 0
                    or date.fromisoformat(row[1]) > date.fromisoformat(value['as_of'])):
                raise ValueError('Invalid invented quote')
    return result, timestamp()
