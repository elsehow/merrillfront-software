"""Check the declaration of an original accounting source for native opening.

Rust checks opening custody and preserves supplied costs. This transport never
rewrites household identities or infers costs.
"""
from copy import deepcopy

from . import native_accounting


def configuration(value):
    """An explicitly supplied original plan and evidence, never guessed costs."""
    if value is None:
        return None
    if (not isinstance(value, dict) or set(value) != {'schema_version', 'plan', 'evidence'}
            or value['schema_version'] != 1):
        raise ValueError('Declare one native accounting source plan and evidence bundle')
    for key in ('plan', 'evidence'):
        if not isinstance(value[key], dict) or set(value[key]) != {'path', 'sha256'}:
            raise ValueError('Original accounting inputs require exact file identities')
        native_accounting.source(dict(opening_accounting=value[key]))
    return deepcopy(value)
