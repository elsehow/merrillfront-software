"""Transport explicit accounting evidence unchanged; Rust owns its admission.

Files are supplied per selected life. This module never derives historical tax
costs, rewrites household fingerprints, or attests to tax-record verification.
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path

from .native_market import digest as is_digest


def source(job):
    value = job.get('opening_accounting')
    if value is None:
        return None
    if (not isinstance(value, dict) or set(value) not in ({'path', 'sha256'}, {'path', 'sha256', 'preparation'})
            or not isinstance(value['path'], str) or not is_digest(value['sha256'])
            or str(Path(value['path']).resolve()) != value['path']):
        raise ValueError('Accounting evidence requires an exact file identity')
    if hashlib.sha256(Path(value['path']).read_bytes()).hexdigest() != value['sha256']:
        raise ValueError('Accounting evidence changed after binding')
    preparation_files(value)
    return value


def preparation_files(value):
    """Check the native dependency receipt, without parsing financial evidence.

    This follows the original report/plan inputs even when materialized evidence
    bytes did not change. Missing optional inputs are also dependencies: adding
    a descendant template must not silently preserve an old preparation.
    """
    if 'preparation' not in value:
        return {}
    descriptor = value['preparation']
    if not isinstance(descriptor, dict) or set(descriptor) != {'path', 'sha256'}:
        raise ValueError('Prepared accounting requires an exact native receipt identity')
    source(dict(opening_accounting=descriptor))
    raw = Path(descriptor['path']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != descriptor['sha256']:
        raise ValueError('Accounting preparation changed while reading')
    receipt = json.loads(raw)
    if (receipt.get('schema_version') != 1
            or receipt.get('kind') != 'selected_life_accounting_preparation'
            or receipt.get('scope') != 'opening_custody_and_account_contracts'
            or receipt.get('worlds_generated') != 0
            or receipt.get('independently_verified') is not False
            or receipt.get('recommendation_eligible') is not False
            or receipt.get('execution_authority') is not False
            or not isinstance(receipt.get('source_files'), dict) or not receipt['source_files']
            or not isinstance(receipt.get('missing_source_files'), list)
            or not isinstance(receipt.get('targets'), dict)
            or any(not isinstance(target, dict) for target in receipt['targets'].values())
            or not any(target.get('sha256') == value['sha256'] for target in receipt['targets'].values())):
        raise ValueError('Prepared accounting differs from its native dependency receipt')
    files = receipt['source_files']
    for path, expected in files.items():
        if (not isinstance(path, str) or not Path(path).is_absolute() or not is_digest(expected)
                or hashlib.sha256(Path(path).read_bytes()).hexdigest() != expected):
            raise ValueError('Accounting preparation source changed after binding')
    for path in receipt['missing_source_files']:
        if (not isinstance(path, str) or not Path(path).is_absolute()
                or path in files or Path(path).exists()):
            raise ValueError('An absent accounting preparation input changed after binding')
    return {**files, descriptor['path']: descriptor['sha256']}


def sources(value, selected=None):
    """Validate an optional household source map and select explicit life files.

    The configured map may cover more lives than the current selection. Every
    supplied file remains validated; missing selected lives never fall back.
    """
    if value is None:
        return None
    if (not isinstance(value, dict) or not value
            or any(not isinstance(life, str) or not life for life in value)):
        raise ValueError('Accounting evidence requires a nonempty selected-life source map')
    for item in value.values():
        if source(dict(opening_accounting=item)) is None:
            raise ValueError('Accounting evidence cannot be omitted for a selected life')
    names = sorted(value) if selected is None else list(selected)
    if len(names) != len(set(names)) or not set(names) <= set(value):
        raise ValueError('Accounting evidence is missing a selected life')
    return {life: deepcopy(value[life]) for life in names}
