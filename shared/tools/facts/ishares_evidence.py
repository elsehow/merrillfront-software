"""Dated provider-row evidence, without portfolio arithmetic or issuer inference.

An enriched official export may supply identifiers only for a unique, identical
observation on the same date. A ticker, name or newer snapshot alone never does.
Original exports are immutable; this produces a separate content-bound report.
"""
from collections import Counter
from datetime import date
from pathlib import Path

from tools.comparison.contract import seal
from tools.facts import native_readers


TEXT = ('Ticker', 'Name', 'Asset Class', 'Location', 'Exchange', 'Currency')


def _original_bytes(raw):
    if not isinstance(raw, bytes) or len(raw) > 32 * 1024 * 1024:
        raise ValueError('Bounded original provider bytes required')
    return raw


def read(raw):
    return seal(native_readers.read('reference', 'ishares-observations', '-',
        input_bytes=_original_bytes(raw), required=True))


def bridge(original_raw, enriched_raw):
    """Corroborate exact same-date provider observations and seal the audit."""
    original = _original_bytes(original_raw)
    enriched = _original_bytes(enriched_raw)
    packet = len(original).to_bytes(4, 'big') + original + enriched
    return seal(native_readers.read('reference', 'ishares-bridge', '-',
        input_bytes=packet, required=True))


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
