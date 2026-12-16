"""Dated provider-row evidence, without portfolio arithmetic or issuer inference.

An enriched official export may supply identifiers only for a unique, identical
observation on the same date. A ticker, name or newer snapshot alone never does.
Original exports are immutable; this produces a separate content-bound report.
"""
from pathlib import Path

from tools.comparison.contract import seal
from tools.facts import native_readers


def read(raw):
    return seal(native_readers.read_reference('ishares-observations', raw))


def bridge(original_raw, enriched_raw):
    """Corroborate exact same-date provider observations and seal the audit."""
    return seal(native_readers.read_reference_pair('ishares-bridge', original_raw, enriched_raw))


def inventory(raw, *, evaluated_on):
    return native_readers.read_reference('ishares-inventory', raw, evaluated_on)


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
