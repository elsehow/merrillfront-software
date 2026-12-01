"""Trace constituent identities and review candidates in a pinned fund bundle.

This is evidence retrieval, never a decision to copy an identifier to a holding.
Only positive published stock rows are enumerated; source coverage retains the
separate missing/zero-weight counts. No portfolio dollars or scoring live here.
"""
from collections import defaultdict
from copy import deepcopy
from decimal import Decimal
import hashlib
from pathlib import Path

from tools.comparison.contract import digest, seal
from tools.facts.compositions import load_bundle
from tools.facts.exposures import Identities, exact_weight_sum


def _metadata(row):
    return {key: row.get(key) or '' for key in ('ticker', 'name', 'cusip', 'sedol', 'country')}


def _name(value):
    # Case/whitespace equality only retrieves candidates; no fuzzy selection.
    return ' '.join(value.casefold().split())


def audit(bundle, symbols, *, today=None):
    """Return content-bound source rows and identifier-backed reference evidence.

    Ticker matches include other countries so collisions remain reviewable.
    Even a unique ticker/country or exact-name candidate remains unconfirmed.
    Identifier links retain the resolver's CUSIP-issuer/SEDOL limitations.
    """
    funds, _ = load_bundle(bundle, today)
    if not symbols or len(set(symbols)) != len(symbols) or set(symbols) - funds.keys():
        raise ValueError('Select distinct funds present in the pinned bundle')
    ids = Identities([r for fund in funds.values() for r in fund['rows']])
    references = {}
    for symbol, fund in sorted(funds.items()):
        for row in fund['rows']:
            company, inferred = ids.resolve(row)
            if company is None or inferred:
                continue
            metadata = _metadata(row)
            identity = digest(dict(company=company, metadata=metadata))
            ref = references.setdefault(identity, dict(company=company, metadata=metadata, evidence=[]))
            ref['evidence'].append(dict(fund=symbol, snapshot_id=bundle['snapshots'][symbol]['content_sha256'],
                                        row_id=digest(row)))
    by_ticker, by_name, by_company = defaultdict(set), defaultdict(set), defaultdict(set)
    references = {key: seal(value) for key, value in references.items()}
    for key, ref in references.items():
        row = ref['metadata']
        if row['ticker']:
            by_ticker[row['ticker']].add(key)
        if row['name']:
            by_name[_name(row['name'])].add(key)
        by_company[ref['company']].add(key)
    rows, summaries, used = [], {}, set()
    for symbol in sorted(symbols):
        grouped = defaultdict(list)
        for row in funds[symbol]['rows']:
            company, inferred = ids.resolve(row)
            status = ('estimated_ticker_country' if inferred else
                      'identifier_linked' if company is not None else 'unresolved')
            metadata = _metadata(row)
            matches = by_ticker[metadata['ticker']] | by_name[_name(metadata['name'])]
            if company is not None and not inferred:
                matches |= by_company[company]
            candidates = []
            for key in sorted(matches):
                ref = references[key]
                other = ref['metadata']
                basis = []
                if metadata['ticker'] and metadata['ticker'] == other['ticker']:
                    basis.append('ticker_country' if metadata['country'] and metadata['country'] == other['country']
                                 else 'ticker_other_or_missing_country')
                if metadata['name'] and _name(metadata['name']) == _name(other['name']):
                    basis.append('name_case_whitespace_equal')
                if company is not None and not inferred and company == ref['company']:
                    basis.append('source_identifier_link')
                candidates.append(dict(reference_id=key, retrieved_by=basis))
                used.add(key)
            entry = dict(fund=symbol, snapshot_id=bundle['snapshots'][symbol]['content_sha256'],
                row_id=digest(row), metadata=metadata, weight_decimal=row['weight_decimal'],
                resolver_status=status, resolver_company=company, candidates=candidates,
                identifier_supported=company is not None and not inferred)
            rows.append(seal(entry))
            grouped[status].append(Decimal(row['weight_decimal']))
        summaries[symbol] = dict(coverage=deepcopy(funds[symbol]['coverage']),
            statuses={status: dict(rows=len(weights), published_weight=str(exact_weight_sum(weights)))
                      for status, weights in sorted(grouped.items())})
    return seal(dict(schema_version=1, kind='fund_identity_evidence',
        implementation_id=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        bundle_id=bundle['content_sha256'], composition_id=bundle['composition_id'],
        evaluated_on=today.isoformat() if today else None, summaries=summaries, rows=rows,
        references={key: references[key] for key in sorted(used)},
        limitations=['Candidates do not authorize assigning identifiers or merging companies',
                    'CUSIP issuer and SEDOL links are not universal ultimate-parent or ADR validation']))
