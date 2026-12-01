"""Thin transport to the single native company projection. Never fetch quotes.

Marked holdings can include any number of accounts. They must already be in
the same USD valuation basis and reconciled by the existing holdings adapter.
This module owns no accounting, simulation, risk penalty or trade ranking.
"""
from datetime import date
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from tools.comparison.contract import digest, seal
from tools.facts.compositions import composition_book, load_bundle


TARGET_BASES = ('published_fund', 'published_stock_only_v1', 'reported_stock_market_values_v1')
IDENTITY_BASES = ('provider_and_estimated_v1', 'identifiers_only_v1', 'security_master_v1')


def stated(portfolio, field, allowed):
    value = portfolio.get(field)
    if value not in allowed:
        raise ValueError(f'Portfolio must state {field} as one of: ' + ', '.join(allowed))
    return value


def prepare(bundle, holdings, direct_rows, allocation, *, today, target_basis, identity_basis, target_fund='VT',
            security_master=None,
            economic_reviews=None, economic_authorities=None, economic_evidence_root=None, economic_max_age_days=7,
            max_ignored_fund_weight=None, unsourced_as_unidentified=()):
    if target_basis not in TARGET_BASES:
        raise ValueError('Unsupported target basis')
    funds, _ = load_bundle(bundle, today)
    if target_fund not in funds:
        raise ValueError('Target fund absent from pinned composition bundle')
    identity_details = {}
    if identity_basis == 'security_master_v1':
        if security_master is None:
            raise ValueError('Explicit security master required')
        from tools.facts.security_master import composition_book as master_book
        book, resolution = master_book(security_master, bundle, direct_rows, evaluated_on=today.isoformat())
        estimates = []
        identity_details = dict(security_master=security_master, identity_resolution=resolution)
    else:
        if security_master is not None:
            raise ValueError('Select security_master_v1 explicitly to use a registry')
        book, estimates = composition_book(bundle, direct_rows, identity_basis=identity_basis)
    target_values = None
    if target_basis == 'reported_stock_market_values_v1':
        if identity_basis != 'security_master_v1':
            raise ValueError('Reported-stock-value target requires dated issuer resolution')
        from tools.facts.security_master import Resolver
        fund = funds[target_fund]
        facts = fund.get('reported_stock_values')
        if not facts or facts.get('basis') != 'provider_reported_common_market_value_units':
            raise ValueError('Complete provider stock market-value table required')
        resolver = Resolver(security_master, as_of=fund['as_of'], evaluated_on=today.isoformat())
        provider = bundle['snapshots'][target_fund]['source']['provider']
        target_rows, resolved = [], []
        for index, row in enumerate(facts['rows']):
            hit = resolver.resolve(provider, row)
            row_id = digest(dict(source_index=index, row=row))
            target_rows.append(dict(row_id=row_id, market_value=row['market_value_decimal'],
                company=hit['company_id'] if hit['status']=='resolved' else None))
            resolved_row = dict(hit, row_id=row_id, market_value_decimal=row['market_value_decimal'])
            if 'reported_value_display' in row:
                resolved_row['reported_value_display'] = row['reported_value_display']
            resolved.append(resolved_row)
        target_values = dict(source_rows=len(facts['rows']), rows=target_rows)
        identity_details['target_value_resolution'] = resolved
    request = dict(schema_version=2, composition_id=bundle['composition_id'], book=book,
                   target_fund=target_fund, target_basis=target_basis, allocation=allocation, holdings=holdings)
    if target_values is not None:
        request['target_stock_values'] = target_values
    if max_ignored_fund_weight is not None:
        # An explicit owner limit; absent, the native engine normalizes no held fund.
        request['max_ignored_fund_weight'] = str(max_ignored_fund_weight)
    if unsourced_as_unidentified:
        # Explicitly accepted holdings without a source; native code counts them as unknown stock.
        request['unsourced_as_unidentified'] = sorted(set(unsourced_as_unidentified))
    if economic_reviews is not None:
        if identity_basis != 'security_master_v1' or economic_evidence_root is None:
            raise ValueError('Economic ledgers require dated issuer registry and retained evidence')
        from tools.facts.economic_ledger import admit
        ledgers, admission = admit(economic_reviews, authorities=economic_authorities,
            evidence_root=economic_evidence_root, master=security_master, today=today,
            max_age_days=economic_max_age_days)
        if set(ledgers) & (set(book['funds']) | set(book['direct']) | {target_fund}):
            raise ValueError('Economic ledger overlaps existing source or target')
        request['economic_funds'] = ledgers
        identity_details['economic_admission'] = admission
    from tools.trades.rebalance_warnings import context
    identity_details['warning_context'] = context(bundle, evaluated_on=today, identity_basis=identity_basis)
    # Bind the exact transport, including direct identities, separately from
    # the reusable fund data. Direct identity edits invalidate the calculation.
    return seal(dict(kind='composition_projection_inputs', schema_version=1,
        bundle_id=bundle['content_sha256'], evaluated_on=today.isoformat(), identity_basis=identity_basis,
        request=request, request_id=digest(request), estimated_identities=estimates, **identity_details))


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


def project(bundle, holdings, direct_rows, allocation, *, binary, today, target_basis, identity_basis,
            target_fund='VT', security_master=None):
    inputs = prepare(bundle, holdings, direct_rows, allocation, today=today, target_fund=target_fund,
                     target_basis=target_basis, identity_basis=identity_basis, security_master=security_master)
    projection, engine_id = _invoke(inputs['request'], binary, 'composition-project')
    if (projection['composition_id'] != bundle['composition_id'] or projection['target_fund'] != target_fund
            or projection['schema_version'] != 2 or projection['target_basis'] != target_basis):
        raise ValueError('Native projection returned incompatible composition')
    from tools.trades.rebalance_warnings import assess
    diagnostics = assess(inputs['warning_context'], binary=binary, projection=projection, expected_engine=engine_id)
    return seal(dict(warnings=diagnostics['warnings'], warning_assessment=diagnostics, schema_version=1, kind='native_composition_projection', inputs=inputs,
                     engine_id=engine_id, projection=projection, recommendation_eligible=False))


def paper(bundle, holdings, direct_rows, allocation, policy, *, binary, today, identity_basis, target_fund='VT',
          security_master=None):
    """Toy invented zero-friction search only; no Python accounting or ranking."""
    base = prepare(bundle, holdings, direct_rows, allocation, today=today, target_fund=target_fund,
                   target_basis='published_stock_only_v1', identity_basis=identity_basis, security_master=security_master)
    request = dict(schema_version=1, projection=base['request'], policy=policy)
    inputs = seal(dict(base, kind='composition_paper_inputs', request=request, request_id=digest(request)))
    result, engine_id = _invoke(request, binary, 'composition-paper')
    views = [result['before']] + ([result['after']] if result['after'] is not None else [])
    if (result['schema_version'] != 1 or result['recommendation_eligible'] is not False
            or any(view['schema_version'] != 2 or view['composition_id'] != bundle['composition_id']
                   or view['target_fund'] != target_fund or view['target_basis'] != 'published_stock_only_v1'
                   for view in views)):
        raise ValueError('Native paper search returned incompatible inputs or eligibility')
    return seal(dict(schema_version=1, kind='native_composition_paper', inputs=inputs,
                     engine_id=engine_id, result=result, recommendation_eligible=False))


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle', type=Path, required=True)
    parser.add_argument('--portfolio', type=Path, required=True,
                        help='JSON containing holdings, direct_rows, allocation, target_fund, target_basis '
                             'and, without --security-master, identity_basis')
    parser.add_argument('--binary', type=Path, required=True)
    parser.add_argument('--today', type=date.fromisoformat, default=date.today())
    parser.add_argument('--paper', action='store_true', help='Invented-only zero-friction grid; requires portfolio paper_policy')
    parser.add_argument('--security-master', type=Path, help='Explicit immutable registry; selects security_master_v1')
    args = parser.parse_args()
    portfolio = json.loads(args.portfolio.read_text())
    bundle = json.loads(args.bundle.read_text())
    master = json.loads(args.security_master.read_text()) if args.security_master else None
    basis = 'security_master_v1' if master is not None else stated(portfolio, 'identity_basis', IDENTITY_BASES)
    if args.paper:
        result = paper(bundle, portfolio['holdings'], portfolio['direct_rows'], portfolio['allocation'],
            portfolio['paper_policy'], target_fund=portfolio['target_fund'], binary=args.binary, today=args.today,
            identity_basis=basis, security_master=master)
    else:
        result = project(bundle, portfolio['holdings'], portfolio['direct_rows'],
            portfolio['allocation'], target_fund=portfolio['target_fund'], binary=args.binary, today=args.today,
            target_basis=stated(portfolio, 'target_basis', TARGET_BASES),
            identity_basis=basis, security_master=master)
    print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))


if __name__ == '__main__':
    main()
