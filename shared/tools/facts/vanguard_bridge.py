"""Offline exact-identifier audit of two dated Vanguard holdings exports.

Produces evidence, not a modified provider download or issuer assertions.
Reported display values retain their precision; blanks never imply zero.
"""
import argparse
import json
from pathlib import Path

from tools.facts import native_readers


def compare(primary_raw, supplement_raw, *, primary_sha256, supplement_sha256):
    """Use pinned bytes, agreeing strong identifiers and displayed precision."""
    if not all(isinstance(value, str) for value in (primary_sha256, supplement_sha256)):
        raise ValueError('Retained source hash mismatch')
    return native_readers.read_reference_pair('vanguard-bridge', primary_raw, supplement_raw,
                                              primary_sha256, supplement_sha256)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('primary', 'supplement', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('primary-sha256', 'supplement-sha256'):
        parser.add_argument('--' + name, required=True)
    args = parser.parse_args()
    result = compare(args.primary.read_bytes(), args.supplement.read_bytes(),
                     primary_sha256=args.primary_sha256, supplement_sha256=args.supplement_sha256)
    with args.output.open('x') as stream:
        stream.write(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps(result['counts'], sort_keys=True))


if __name__ == '__main__':
    main()
