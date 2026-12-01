"""Dated provider-row evidence, without portfolio arithmetic or issuer inference.

An enriched official export may supply identifiers only for a unique, identical
observation on the same date. A ticker, name or newer snapshot alone never does.
Original exports are immutable; this produces a separate content-bound report.
"""
from collections import Counter, defaultdict
from datetime import date
from decimal import Decimal, InvalidOperation
import hashlib
from pathlib import Path

from tools.comparison.contract import seal
from tools.facts import provider_tables


TEXT = ('Ticker', 'Name', 'Asset Class', 'Location', 'Exchange', 'Currency')
NUMERIC = ('Market Value', 'Notional Value', 'Quantity', 'Price', 'FX Rate')
IDENTIFIERS = ('CUSIP', 'ISIN', 'SEDOL')


def _number(value):
    try:
        result = Decimal(str(value).replace(',', ''))
    except InvalidOperation as error:
        raise ValueError('Missing or invalid provider number') from error
    if not result.is_finite() or abs(result) > Decimal('1e16'):
        raise ValueError('Nonfinite or oversized provider number')
    text = format(result, 'f')
    return text.rstrip('0').rstrip('.') if '.' in text else text


def read(raw):
    if not isinstance(raw, bytes) or len(raw) > 32 * 1024 * 1024:
        raise ValueError('Bounded original provider bytes required')
    table = provider_tables.ishares_table(raw)
    names = [row[0] for row in table[:8] if len(row) == 1 and
             isinstance(row[0], str) and row[0].startswith('iShares ')]
    if len(names) != 1:
        raise ValueError('Explicit unique provider fund name required')
    stamp, records = provider_tables.ishares_records(table)
    if not 0 < len(records) <= 50_000:
        raise ValueError('Invalid provider row count')
    normalized = []
    for index, record in enumerate(records):
        if not set((*TEXT, *NUMERIC)).issubset(record):
            raise ValueError('Complete observation columns required')
        text = {key: str(record[key]).strip() for key in TEXT}
        if any(not value for value in text.values()):
            raise ValueError('Empty provider observation field')
        numbers = {key: _number(record[key]) for key in NUMERIC}
        ids = {key: str(record[key]).strip() for key in IDENTIFIERS
               if key in record and str(record[key]).strip() not in ('', '-', '--')}
        normalized.append(dict(index=index, fields={**text, **numbers}, identifiers=ids))
    return seal(dict(kind='ishares_source_observations', as_of=stamp, fund_name=names[0],
        source_sha256=hashlib.sha256(raw).hexdigest(), rows=normalized))


def _signature(row):
    return tuple(row['fields'][key] for key in (*TEXT, *NUMERIC))


def bridge(original_raw, enriched_raw):
    """Corroborate raw identifier observations, never create issuer assertions.

    Identifier syntax/authority admission belongs to the security master. Even
    matching identifiers here are provider claims rather than verified issuers.
    """
    original, enriched = read(original_raw), read(enriched_raw)
    if original['as_of'] != enriched['as_of']:
        raise ValueError('Same-date evidence required; never backdate a newer export')
    if original['fund_name'] != enriched['fund_name']:
        raise ValueError('Same fund required')
    sources = Counter(_signature(row) for row in original['rows'])
    candidates = defaultdict(list)
    for row in enriched['rows']:
        candidates[_signature(row)].append(row)
    results = []
    for row in original['rows']:
        signature = _signature(row)
        matches = candidates[signature]
        status, identifiers = 'no_exact_observation', {}
        if sources[signature] > 1 or len(matches) > 1:
            status = 'ambiguous_observation'
        elif len(matches) == 1:
            identifiers = matches[0]['identifiers']
            conflict = any(key in identifiers and value != identifiers[key]
                           for key, value in row['identifiers'].items())
            status = ('identifier_conflict' if conflict else
                      'corroborated_provider_identifiers' if identifiers else 'identifiers_absent')
            if conflict:
                identifiers = {}
        results.append(dict(source_row=row['index'], status=status, identifiers=identifiers,
            evidence_rows=[match['index'] for match in matches]))
    return seal(dict(kind='ishares_same_date_bridge', as_of=original['as_of'],
        original_sha256=original['source_sha256'], enriched_sha256=enriched['source_sha256'],
        implementation_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        rows=results, statuses=dict(Counter(row['status'] for row in results)),
        verified_issuer_relationships=False, recommendation_eligible=False))


def inventory(raw, *, evaluated_on):
    source = read(raw)
    age = (date.fromisoformat(evaluated_on) - date.fromisoformat(source['as_of'])).days
    if age < 0:
        raise ValueError('Future source date')
    if any(r['fields']['Currency'] != 'USD' for r in source['rows']):
        raise ValueError('USD reporting currency required for dollar inventory')
    return seal(dict(kind='ishares_evidence_inventory', source_id=source['content_sha256'],
        source_sha256=source['source_sha256'], as_of=source['as_of'], age_days=age,
        rows=[dict(source_row=r['index'], metadata={k:r['fields'][k] for k in TEXT},
                   identifiers=r['identifiers'], market_value_usd=r['fields']['Market Value'],
                   notional_value_usd=r['fields']['Notional Value']) for r in source['rows']],
        categories=dict(Counter(r['fields']['Asset Class'] for r in source['rows'])),
        limitations=['Values use provider pricing, not necessarily accounting NAV.',
                     'Zero market value does not imply zero derivative exposure.',
                     'Provider identifiers do not establish issuer relationships.']))


def main():
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    inv = commands.add_parser('inventory')
    inv.add_argument('--source', type=Path, required=True)
    inv.add_argument('--evaluated-on', required=True)
    match = commands.add_parser('bridge')
    match.add_argument('--original', type=Path, required=True)
    match.add_argument('--enriched', type=Path, required=True)
    for command in (inv, match):
        command.add_argument('--destination', type=Path, required=True)
    args = parser.parse_args()
    result = (inventory(args.source.read_bytes(), evaluated_on=args.evaluated_on)
              if args.command == 'inventory' else
              bridge(args.original.read_bytes(), args.enriched.read_bytes()))
    with args.destination.open('x') as output:
        output.write(json.dumps(result, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
