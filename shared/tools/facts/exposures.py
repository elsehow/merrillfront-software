#!/usr/bin/env python3
"""Canonical, offline household equity look-through. No tax or return model.

Raw provider files live in an ignored, content-addressed cache. `refresh` checks
all configured public funds; `import` supports a provider's browser download.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import date
from decimal import Decimal, localcontext
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
import urllib.request
import urllib.parse

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools import runtime
from tools.facts import native_readers
DEFAULT_CACHE = None


def cache_path():
    return runtime.state_dir()/'exposures'

def exact_weight_sum(values):
    # Native weights have at most 29 significant digits. Avoid the Python
    # default 28-digit context hiding a tiny overfull source before validation.
    with localcontext() as context:
        context.prec = 60
        return sum(values, Decimal(0))


def parse(provider, raw):
    """Read physical equity weights and the provider's excluded-source facts."""
    return native_readers.read_reference('composition', raw, provider)


def atomic_write(path, raw):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(raw)
            stream.close()
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def save_snapshot(cache, ticker, source, raw, url, checked_on):
    fund = parse(source['provider'], raw)
    if date.fromisoformat(fund['as_of']) > checked_on:
        raise ValueError('Fund holdings are dated in the future')
    cache.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(raw).hexdigest()
    path = cache / (digest + '.raw')
    atomic_write(path, raw)
    receipt = dict(schema_version=1, symbol=ticker, provider=source['provider'],
                   url=url, page=source['page'], as_of=fund['as_of'], sha256=digest,
                   checked_on=checked_on.isoformat(), file=path.name)
    atomic_write(cache / (ticker + '.json'), (json.dumps(receipt, indent=2) + '\n').encode())
    (cache / (ticker + '.error.json')).unlink(missing_ok=True)
    return receipt


def freshness(receipt, policy, today):
    warnings = []
    age = (today - date.fromisoformat(receipt['as_of'])).days
    checked_age = (today - date.fromisoformat(receipt['checked_on'])).days
    if age < 0 or checked_age < 0:
        raise ValueError('Future-dated fund snapshot or refresh receipt')
    limit = policy['max_holdings_age_days'][receipt['provider']]
    if age > limit:
        warnings.append(f'Holdings are {age} days old (limit {limit})')
    if checked_age > policy['max_checked_age_days']:
        warnings.append(f'Last successful refresh check was {checked_age} days ago')
    return warnings


def load_funds(cache, sources, policy, today):
    funds, receipts = {}, []
    for ticker, source in sorted(sources.items()):
        entry = dict(symbol=ticker, page=source['page'], warnings=[])
        try:
            receipt = json.loads((cache / (ticker + '.json')).read_text())
            if (receipt['schema_version'] != 1 or receipt['symbol'] != ticker
                    or receipt['provider'] != source['provider']
                    or receipt['file'] != receipt['sha256'] + '.raw'):
                raise ValueError('Invalid source receipt')
            raw = (cache / receipt['file']).read_bytes()
            if hashlib.sha256(raw).hexdigest() != receipt['sha256']:
                raise ValueError('Constituent file hash mismatch')
            fund = parse(source['provider'], raw)
            if fund['as_of'] != receipt['as_of']:
                raise ValueError('Constituent date differs from receipt')
            entry.update(receipt)
            entry['warnings'] = freshness(receipt, policy, today)
            entry['published_weight'] = fund['published_weight']
            funds[ticker] = fund
        except (OSError, ValueError, KeyError, StopIteration) as error:
            entry['warnings'] = [f'Unavailable: {error}']
        failure = cache / (ticker + '.error.json')
        entry['refresh_due'] = ticker not in funds or not entry.get('checked_on') or (today - date.fromisoformat(entry['checked_on'])).days > policy['max_checked_age_days']
        if failure.exists():
            last = json.loads(failure.read_text())
            if last['attempted_on'] == today.isoformat():
                entry['refresh_due'] = False
            entry['warnings'].append(f"Refresh failed {last['attempted_on']}: {last['error']}")
        receipts.append(entry)
    return funds, receipts


class Identities:
    """Exact CUSIP/SEDOL links, then explicitly estimated ticker+country links.

    CUSIP issuer prefixes combine share classes. They do NOT establish all
    ultimate-parent/ADR relationships. Ambiguous ticker matches stay unresolved.
    """
    def __init__(self, rows):
        self.parent = {}
        for r in rows:
            ids = self.ids(r)
            for ident in ids:
                self.parent.setdefault(ident, ident)
            for ident in ids[1:]:
                a, b = self.find(ids[0]), self.find(ident)
                self.parent[max(a, b)] = min(a, b)
        # A SEDOL observed under different CUSIP issuers is conflicting source
        # evidence, not permission to infer an ultimate-parent relationship.
        issuers = defaultdict(set)
        for ident in self.parent:
            if ident.startswith('cusip-issuer:'):
                issuers[self.find(ident)].add(ident)
        self.conflicted = {root for root, values in issuers.items() if len(values) > 1}
        self.tickers = defaultdict(set)
        self.names = {}
        for r in rows:
            ids = self.ids(r)
            if ids:
                ident = self.find(ids[0])
                self.names.setdefault(ident, r['name'])
                if r.get('ticker') and r.get('country'):
                    self.tickers[r['ticker'], r['country']].add(ident)

    @staticmethod
    def ids(r):
        ids = []
        c, s = r.get('cusip') or '', r.get('sedol') or ''
        if re.fullmatch(r'[A-Z0-9]{9}', c):
            ids.append('cusip-issuer:' + c[:6])
        if re.fullmatch(r'[A-Z0-9]{7}', s):
            ids.append('sedol:' + s)
        return ids

    def find(self, ident):
        root = ident
        while self.parent[root] != root:
            root = self.parent[root]
        while ident != root:
            parent = self.parent[ident]
            self.parent[ident] = root
            ident = parent
        return root

    def resolve(self, row):
        ids = self.ids(row)
        if ids:
            if any(ident not in self.parent for ident in ids):
                return None, False
            root = self.find(ids[0])
            return (None if root in self.conflicted else root), False
        matches = self.tickers[row.get('ticker'), row.get('country')]
        if len(matches) == 1 and not (matches & self.conflicted):
            return next(iter(matches)), True
        return None, False


def download(url):
    request = urllib.request.Request(url, headers={'User-Agent': 'Mozilla/5.0'})
    with urllib.request.urlopen(request, timeout=45) as response:
        return response.read()


def refresh(cache, sources, checked_on, fetch):
    """One attempt per fund. A failure keeps the previous snapshot and leaves a receipt."""
    def one(item):
        ticker, source = item
        try:
            url = source.get('url')
            if source['provider'] == 'schwab':
                page = fetch(source['page']).decode()
                href = re.search(r'href="([^"]*/SCHF_FundHoldings_[^"]+\.CSV)"', page)
                if not href:
                    raise ValueError('Official holdings download link missing')
                url = urllib.parse.urljoin(source['page'], href[1])
            receipt = save_snapshot(cache, ticker, source, fetch(url), url, checked_on)
            print(f"{ticker}: holdings {receipt['as_of']}; checked {receipt['checked_on']}")
        except (OSError, ValueError, KeyError, StopIteration) as error:
            cache.mkdir(parents=True, exist_ok=True)
            atomic_write(cache / (ticker + '.error.json'),
                         json.dumps(dict(attempted_on=checked_on.isoformat(), error=str(error))).encode())
            print(f'{ticker}: refresh failed; previous snapshot retained: {error}', file=sys.stderr)
            return False
        return True
    with ThreadPoolExecutor(max_workers=4) as pool:
        return dict(zip(sorted(sources), pool.map(one, sorted(sources.items()))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['refresh', 'import'])
    parser.add_argument('--cache', type=Path, default=DEFAULT_CACHE)
    parser.add_argument('--as-of', type=date.fromisoformat, default=date.today())
    parser.add_argument('--symbol')
    parser.add_argument('--file', type=Path)
    parser.add_argument('--url')
    args = parser.parse_args()
    args.cache = args.cache or cache_path()
    sources = json.loads(runtime.private_file('MERRILLFRONT_FUND_SOURCES').read_text())
    if args.command == 'import':
        source = sources[args.symbol]
        if not args.file or not args.url or not args.url.startswith(source['page'].split('/products/')[0] + '/'):
            parser.error('import requires --symbol, --file, and the official --url')
        print(json.dumps(save_snapshot(args.cache, args.symbol, source, args.file.read_bytes(), args.url, args.as_of)))
    elif not all(refresh(args.cache, sources, args.as_of, download).values()):
        sys.exit(1)


if __name__ == '__main__':
    main()
