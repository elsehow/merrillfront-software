#!/usr/bin/env python3
"""Normalize and verify a detailed IBKR activity CSV with the offline importer."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

from native_readers import read


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def previous_lots(path: Path) -> list[dict]:
    return read('activity-statement', 'prior-lots', path)


def verify_bundle(path: Path) -> dict:
    return read('activity-statement', 'verify', path)


def write_bundle(source: Path, previous: Path, output: Path) -> Path:
    return Path(read('activity-statement', 'write', source, previous, output)['manifest'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('statement', type=Path)
    parser.add_argument('--previous-positions', required=True, type=Path)
    parser.add_argument('--output-dir', required=True, type=Path)
    args = parser.parse_args()
    print(write_bundle(args.statement, args.previous_positions, args.output_dir))
