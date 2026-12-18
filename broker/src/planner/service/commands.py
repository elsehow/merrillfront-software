"""Direct planning operations; path identifiers preserve the offline JSON protocol.

No listener, credentials loader or background work is started by this module.
"""
from __future__ import annotations
from dataclasses import dataclass, field
import json
from . import state


@dataclass
class Result:
    body: dict
    status: int = 200
    headers: dict = field(default_factory=lambda: {'Content-Type': 'application/json'})


def _wire(*args, **kwargs):
    """Normalize the existing protocol's Decimal numbers at its JSON boundary."""
    return json.loads(json.dumps(args[0] if args else kwargs, default=float, allow_nan=False))


def api_allocation_snapshot():
    from src.planner.plan_allocation import snapshot
    return _wire(snapshot(state._get_state().portfolio,state.CONFIG,state.MAPPING))


_OPERATIONS = {
    '/api/optimizer/allocation-snapshot': lambda command, query: api_allocation_snapshot(),
}


def dispatch(path, command=None, query=None):
    """Run one operation, retaining the offline protocol's status/error receipts."""
    from src.planner.facts import FactsUnavailable
    from src.planner.loader import ParseError
    if path not in _OPERATIONS:
        raise ValueError('Offline broker operation is not allowed')
    try:
        value = _OPERATIONS[path](command, query or {})
    except (FactsUnavailable, ParseError, ValueError) as error:
        return Result(dict(error=str(error), planning_available=False), 422)
    return Result(value)
