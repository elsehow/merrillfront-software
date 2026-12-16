#!/usr/bin/env python3
"""Validate and replay IBKR Activity Flex reports with the offline importer."""

import argparse
import json
from pathlib import Path
import sys

if __package__:
    from .native_readers import read
else:
    from native_readers import read


def _read(command, *paths, directory=None):
    return read('flex', command, *paths, directory=directory)


def normalize(source: Path):
    report = _read('derive', source)
    return report['positions'].encode(), report['realized'].encode(), report['audit']


def write_bundle(source: Path, output: Path, *, directory=None):
    if not output.parent.is_dir():
        _read('check', source, directory=directory)
        output.parent.mkdir(parents=True, exist_ok=True)
    return Path(_read('write', source, output, directory=directory)['manifest'])


def verify_bundle(manifest: Path, *, directory=None):
    return _read('verify', manifest, directory=directory)


def security_positions(manifest: Path):
    """Return security metadata from the verified report."""
    report = _read('security', manifest)
    for row in report['positions']:
        row['value_usd'] = float(row['value_usd'])
    return report['audit'], report['positions']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['check', 'verify'])
    parser.add_argument('path', type=Path)
    args = parser.parse_args()
    print(json.dumps(_read(args.command, args.path)))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        sys.exit(f'Flex validation failed: {error}')
