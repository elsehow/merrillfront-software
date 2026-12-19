"""Canonical, offline household equity look-through. No tax or return model.

Provider file parsing, the identity resolver and the provider download used by
the composition store.
"""
from __future__ import annotations

from collections import defaultdict
from datetime import date
from decimal import Decimal, localcontext
from pathlib import Path
import re
import sys
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.facts import native_readers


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
