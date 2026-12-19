"""Thin transport to the single native company projection. Never fetch quotes.

Marked holdings can include any number of accounts. They must already be in
the same USD valuation basis and reconciled by the existing holdings adapter.
This module owns no accounting, simulation, risk penalty or trade ranking.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from tools.comparison.contract import digest, seal
from tools.facts.compositions import composition_book, load_bundle


TARGET_BASES = ('published_stock_only_v1',)
IDENTITY_BASES = ('identifiers_only_v1',)


def stated(portfolio, field, allowed):
    value = portfolio.get(field)
    if value not in allowed:
        raise ValueError(f'Portfolio must state {field} as one of: ' + ', '.join(allowed))
    return value


def prepare(bundle, holdings, direct_rows, allocation, *, today, target_basis, identity_basis, target_fund='VT',
            max_ignored_fund_weight=None, unsourced_as_unidentified=()):
    if target_basis not in TARGET_BASES:
        raise ValueError('Unsupported target basis')
    funds, _ = load_bundle(bundle, today)
    if target_fund not in funds:
        raise ValueError('Target fund absent from pinned composition bundle')
    book = composition_book(bundle, direct_rows, identity_basis=identity_basis)
    request = dict(schema_version=2, composition_id=bundle['composition_id'], book=book,
                   target_fund=target_fund, target_basis=target_basis, allocation=allocation, holdings=holdings)
    if max_ignored_fund_weight is not None:
        # An explicit owner limit; absent, the native engine normalizes no held fund.
        request['max_ignored_fund_weight'] = str(max_ignored_fund_weight)
    if unsourced_as_unidentified:
        # Explicitly accepted holdings without a source; native code counts them as unknown stock.
        request['unsourced_as_unidentified'] = sorted(set(unsourced_as_unidentified))
    from tools.trades.rebalance_warnings import context
    warning_context = context(bundle, evaluated_on=today, identity_basis=identity_basis)
    # Bind the exact transport, including direct identities, separately from
    # the reusable fund data. Direct identity edits invalidate the calculation.
    return seal(dict(kind='composition_projection_inputs', schema_version=1,
        bundle_id=bundle['content_sha256'], evaluated_on=today.isoformat(), identity_basis=identity_basis,
        request=request, request_id=digest(request), estimated_identities=[], warning_context=warning_context))


def _invoke(request, binary, command):
    binary = Path(binary).resolve()
    engine_id = hashlib.sha256(binary.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory(prefix='composition-projection-') as temporary:
        path = Path(temporary) / 'request.json'
        path.write_text(json.dumps(request, allow_nan=False))
        result = subprocess.run([str(binary), command, '--request', str(path)],
                                capture_output=True, text=True, timeout=30)
    if result.returncode:
        raise ValueError('Native composition projection failed: ' + result.stderr.strip())
    if hashlib.sha256(binary.read_bytes()).hexdigest() != engine_id:
        raise ValueError('Native executable changed during projection')
    return json.loads(result.stdout), engine_id
