"""Versioned fund composition maintenance; no portfolio access or scoring.

Reuse the provider parsers and identity resolver in exposures. The catalog uses
the existing source/policy shapes. New receipts live in a separate store; legacy
imports are never rewritten. A bundle is self-contained and safe to pin offline.
"""
from contextlib import contextmanager
from copy import deepcopy
from datetime import date
from decimal import Decimal
import fcntl
import hashlib
import json
from pathlib import Path
import re

from tools.comparison.contract import digest, seal
from tools.facts import exposures


SCHEMA = 1


def validate_catalog(catalog):
    if set(catalog) != {'schema_version', 'sources', 'policy'} or catalog['schema_version'] != SCHEMA:
        raise ValueError('Unsupported composition catalog')
    policy = catalog['policy']
    for field in ('max_checked_age_days', 'retry_after_days'):
        if type(policy.get(field)) is not int or policy[field] < 1:
            raise ValueError('Positive maintenance interval required: ' + field)
    if not catalog['sources']:
        raise ValueError('Empty composition catalog')
    for symbol, source in catalog['sources'].items():
        if not re.fullmatch(r'[A-Za-z0-9_.-]+', symbol):
            raise ValueError('Invalid fund symbol')
        if source['provider'] not in ('vanguard', 'ishares', 'schwab'):
            raise ValueError('Unsupported provider')
        acquisition = source.get('acquisition', 'download')
        if acquisition not in ('download', 'manual_file'):
            raise ValueError('Unsupported composition acquisition method')
        if acquisition == 'manual_file' and 'url' in source:
            raise ValueError('Manual files must not claim a verified download URL')
        for field in (('page', 'url') if acquisition == 'download' else ('page',)):
            if not isinstance(source.get(field), str) or not source[field].startswith('https://'):
                raise ValueError('Explicit HTTPS provider page and download URL required')
        age = policy['max_holdings_age_days'][source['provider']]
        if type(age) is not int or age < 1:
            raise ValueError('Positive holdings age required')
        for field in ('min_published_weight', 'max_turnover'):
            value = source.get(field)
            if type(value) not in (int, float) or not 0 <= value <= 1:
                raise ValueError('Explicit [0,1] source threshold required: ' + field)
    return deepcopy(catalog)


def read_sealed(path):
    value = json.loads(Path(path).read_text())
    if seal(value) != value:
        raise ValueError('Composition artifact hash mismatch')
    return value


def turnover(before, after):
    """Change diagnostic, not investment risk. Unmapped weight stays explicit."""
    ids = exposures.Identities(before['rows'] + after['rows'])

    def weights(fund):
        result = {'unpublished': 1 - fund['published_weight']}
        for row in fund['rows']:
            ident, _ = ids.resolve(row)
            key = ident or 'unresolved:' + digest({k: row.get(k) for k in ('ticker', 'name', 'country')})
            result[key] = result.get(key, 0) + row['weight']
        return result

    a, b = weights(before), weights(after)
    return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in a.keys() | b.keys()) / 2


class Store:
    def __init__(self, root, catalog):
        self.root = Path(root)
        self.catalog = validate_catalog(catalog)
        self._reads = {}

    @contextmanager
    def lock(self):
        self.root.mkdir(parents=True, exist_ok=True)
        with (self.root / 'maintenance.lock').open('a') as stream:
            fcntl.flock(stream, fcntl.LOCK_EX)
            yield

    def _save(self, kind, value):
        value = seal(value)
        folder = self.root / kind
        folder.mkdir(parents=True, exist_ok=True)
        path = folder / (value['content_sha256'] + '.json')
        if path.exists():
            if read_sealed(path) != value:
                raise ValueError('Existing immutable artifact differs')
        else:
            exposures.atomic_write(path, json.dumps(value, sort_keys=True, allow_nan=False).encode())
        return value

    def _state(self, symbol):
        if symbol not in self.catalog['sources']:
            raise ValueError('Fund is not registered')
        path = self.root / 'funds' / (symbol + '.json')
        if not path.exists():
            return {'accepted': None, 'pending': None, 'attempt': None}
        return read_sealed(path)

    def _write_state(self, symbol, state):
        folder = self.root / 'funds'
        folder.mkdir(parents=True, exist_ok=True)
        exposures.atomic_write(folder / (symbol + '.json'),
                               json.dumps(seal(state), sort_keys=True).encode())

    def snapshot(self, identity):
        if not re.fullmatch('[0-9a-f]{64}', str(identity)):
            raise ValueError('Invalid snapshot identity')
        value = read_sealed(self.root / 'snapshots' / (identity + '.json'))
        if value['content_sha256'] != identity:
            raise ValueError('Snapshot identity mismatch')
        raw = (self.root / 'raw' / (value['raw_sha256'] + '.raw')).read_bytes()
        if hashlib.sha256(raw).hexdigest() != value['raw_sha256']:
            raise ValueError('Raw composition hash mismatch')
        return value

    def reads_the_same(self, snapshot):
        """Whether the reader in use reads the retained download into exactly these holdings.

        A stored fund file stays usable across changes to the reader for as long as this
        holds; when the reader reads the download differently, the file is imported again.
        """
        identity = snapshot['content_sha256']
        if identity not in self._reads:
            raw = (self.root / 'raw' / (snapshot['raw_sha256'] + '.raw')).read_bytes()
            try:
                fund = exposures.parse(snapshot['source']['provider'], raw)
                self._reads[identity] = json.loads(json.dumps(fund, allow_nan=False)) == snapshot['fund']
            except (ValueError, KeyError, StopIteration, OSError):
                self._reads[identity] = False
        return self._reads[identity]

    def ingest(self, symbol, raw, checked_on, *, url=None):
        """Accept valid updates; quarantine large changes. Never mutates old receipts."""
        source = self.catalog['sources'][symbol]
        if url is not None and url != source.get('url'):
            raise ValueError('Download differs from registered source')
        with self.lock():
            return self._ingest(symbol, raw, checked_on)

    def _ingest(self, symbol, raw, checked_on):
        source = self.catalog['sources'][symbol]
        state = self._state(symbol)
        if state['attempt']:
            previous_check = read_sealed(self.root / 'checks' / (state['attempt'] + '.json'))
            if checked_on < date.fromisoformat(previous_check['checked_on']):
                raise ValueError('Refresh check date cannot move backwards')
        raw_hash = hashlib.sha256(raw).hexdigest()
        try:
            # Retain failed provider payloads too, so a parser failure can be
            # investigated without refetching a source that has since changed.
            folder = self.root / 'raw'
            folder.mkdir(parents=True, exist_ok=True)
            path = folder / (raw_hash + '.raw')
            if path.exists() and path.read_bytes() != raw:
                raise ValueError('Raw content address collision')
            if not path.exists():
                exposures.atomic_write(path, raw)
            fund = exposures.parse(source['provider'], raw)
            # Native AllocationWeight projection uses exact decimal arithmetic.
            # Do not admit a snapshot it would reject, even when the legacy
            # floating parser's small rounding tolerance would accept it.
            if sum((Decimal(r['weight_decimal']) for r in fund['rows']), Decimal(0)) > 1:
                raise ValueError('Published decimal weights exceed one; source rounding needs review')
            stamp = date.fromisoformat(fund['as_of'])
            if stamp > checked_on:
                raise ValueError('Future-dated composition')
            if fund['published_weight'] < source['min_published_weight']:
                raise ValueError('Published coverage below source threshold')
            # Multiple rows may legitimately be share classes, but an identical
            # security row twice is a corrupt feed, not additional exposure.
            keys = []
            for row in fund['rows']:
                key = tuple(row.get(k) or '' for k in ('cusip', 'sedol', 'ticker', 'country'))
                # Separate unidentified securities may share only a country.
                # A description distinguishes source rows, never company IDs.
                if not any(key[:3]):
                    key += (row.get('name') or '',)
                keys.append(key)
            if len(set(keys)) != len(keys):
                raise ValueError('Duplicate constituent security')
            snapshot = self._save('snapshots', dict(schema_version=SCHEMA, symbol=symbol,
                source=source, raw_sha256=raw_hash, fund=fund))
            previous = self.snapshot(state['accepted']) if state['accepted'] else None
            changed = None if previous is None else turnover(previous['fund'], fund)
            reasons = []
            if previous and fund['as_of'] < previous['fund']['as_of']:
                reasons.append('Source date moved backwards')
            if changed is not None and changed > source['max_turnover']:
                reasons.append('Composition turnover exceeds source threshold')
            status = 'needs_review' if reasons else ('unchanged' if state['accepted'] == snapshot['content_sha256'] else 'updated')
            attempt = self._save('checks', dict(symbol=symbol, checked_on=checked_on.isoformat(),
                source_id=digest(source), status=status, snapshot=snapshot['content_sha256'],
                turnover=changed, reasons=reasons))
            state['pending'] = snapshot['content_sha256'] if reasons else None
            if not reasons:
                state['accepted'] = snapshot['content_sha256']
                state['last_success'] = attempt['content_sha256']
            state['attempt'] = attempt['content_sha256']
            self._write_state(symbol, state)
            return attempt
        except (ValueError, KeyError, StopIteration, OSError) as error:
            self._failure(symbol, state, checked_on, str(error), raw_hash)
            raise

    def _failure(self, symbol, state, today, error, raw_sha256=None):
        attempt = self._save('checks', dict(symbol=symbol, checked_on=today.isoformat(),
            source_id=digest(self.catalog['sources'][symbol]), status='failed', error=error,
            raw_sha256=raw_sha256))
        state['attempt'] = attempt['content_sha256']
        self._write_state(symbol, state)

    def accept(self, symbol, identity, today, reason):
        """Explicit disposition of a quarantined update; not a release selection."""
        if not reason.strip():
            raise ValueError('Record the reason for accepting this change')
        with self.lock():
            state = self._state(symbol)
            if state['pending'] != identity:
                raise ValueError('Snapshot is not the current pending update')
            snapshot = self.snapshot(identity)
            if snapshot['source'] != self.catalog['sources'][symbol] or not self.reads_the_same(snapshot):
                raise ValueError('Reimport with the current catalog and parser before accepting')
            if date.fromisoformat(snapshot['fund']['as_of']) > today:
                raise ValueError('Future-dated composition')
            # Approval cannot pretend to be a new provider check.
            attempt = read_sealed(self.root / 'checks' / (state['attempt'] + '.json'))
            if attempt.get('snapshot') != identity:
                raise ValueError('Recheck pending source before accepting')
            if today < date.fromisoformat(attempt['checked_on']):
                raise ValueError('Acceptance predates the provider check')
            receipt = self._save('checks', dict(attempt, status='accepted', reason=reason,
                                               accepted_on=today.isoformat()))
            state.update(accepted=identity, pending=None, last_success=receipt['content_sha256'],
                         attempt=receipt['content_sha256'])
            self._write_state(symbol, state)

    def status(self, today):
        result = {}
        for symbol, source in sorted(self.catalog['sources'].items()):
            state = self._state(symbol)
            warnings, snapshot, last = [], None, None
            try:
                if not state['accepted']:
                    raise ValueError('No accepted composition')
                snapshot = self.snapshot(state['accepted'])
                if snapshot['schema_version'] != SCHEMA or snapshot['symbol'] != symbol:
                    raise ValueError('Accepted snapshot belongs to another fund or schema')
                if snapshot['source'] != source:
                    warnings.append('Source registration changed; reimport required')
                if not self.reads_the_same(snapshot):
                    warnings.append('The reader now reads this download differently; reimport required')
                last = read_sealed(self.root / 'checks' / (state['last_success'] + '.json'))
                if last['symbol'] != symbol or last['snapshot'] != state['accepted']:
                    raise ValueError('Accepted snapshot differs from its successful check')
                warnings.extend(exposures.freshness(dict(provider=source['provider'],
                    as_of=snapshot['fund']['as_of'], checked_on=last['checked_on']), self.catalog['policy'], today))
            except (OSError, ValueError, KeyError) as error:
                warnings.append(str(error))
            attempt = read_sealed(self.root / 'checks' / (state['attempt'] + '.json')) if state['attempt'] else None
            if state['pending']:
                warnings.append('Composition change needs review')
            if attempt and attempt['status'] == 'failed':
                warnings.append('Last refresh failed: ' + attempt['error'])
            due = last is None or (today - date.fromisoformat(last['checked_on'])).days >= self.catalog['policy']['max_checked_age_days']
            due = due or snapshot is None or snapshot['source'] != source or not self.reads_the_same(snapshot)
            due = due or bool(attempt and attempt['status'] == 'failed')
            if attempt and attempt['source_id'] == digest(source):
                age = (today - date.fromisoformat(attempt['checked_on'])).days
                if age < 0:
                    warnings.append('Refresh check is dated in the future')
                if age < self.catalog['policy']['retry_after_days']:
                    due = False
            result[symbol] = dict(accepted=state['accepted'], pending=state['pending'],
                as_of=snapshot['fund']['as_of'] if snapshot else None,
                checked_on=last['checked_on'] if last else None,
                last_attempt=attempt, refresh_due=due, warnings=warnings,
                ready=not warnings)
        return result

    def refresh_due(self, today, fetch):
        """One bounded attempt per due source; caller owns network authorization."""
        results = {}
        for symbol, status in self.status(today).items():
            if self.catalog['sources'][symbol].get('acquisition') == 'manual_file':
                continue  # Only an explicit local import can update this source.
            if not status['refresh_due'] or status['pending']:
                continue
            # Hold the store lock across fetching to coalesce concurrent workers.
            with self.lock():
                if not self.status(today)[symbol]['refresh_due']:
                    continue
                try:
                    raw = fetch(self.catalog['sources'][symbol]['url'])
                except (OSError, ValueError) as error:
                    self._failure(symbol, self._state(symbol), today, str(error))
                    results[symbol] = 'failed'
                    continue
                try:
                    results[symbol] = self._ingest(symbol, raw, today)['status']
                except (OSError, ValueError, KeyError, StopIteration):
                    results[symbol] = 'failed'
        return results

    def freeze(self, symbols, today):
        """Freeze only the consumer's declared dependencies; no network reads."""
        if not symbols or len(set(symbols)) != len(symbols) or set(symbols) - self.catalog['sources'].keys():
            raise ValueError('Declare distinct registered fund dependencies')
        with self.lock():
            statuses = self.status(today)
            blocked = {s: statuses[s]['warnings'] for s in symbols if not statuses[s]['ready']}
            if blocked:
                raise ValueError('Composition bundle unavailable: ' + json.dumps(blocked, sort_keys=True))
            snapshots = {s: self.snapshot(statuses[s]['accepted']) for s in sorted(symbols)}
            # Check dates remain in receipts; a no-change refresh doesn't change
            # composition_id or force an unnecessary risk recalibration.
            composition_id = digest({s: v['content_sha256'] for s, v in snapshots.items()})
            return self._save('bundles', dict(schema_version=SCHEMA, kind='fund_composition_bundle',
                frozen_on=today.isoformat(), composition_id=composition_id, snapshots=snapshots,
                policy=self.catalog['policy'], checks={s: statuses[s]['checked_on'] for s in snapshots}))


def load_bundle(bundle, today=None):
    """Verify pinned facts without consulting mutable pointers or refreshing."""
    if (seal(bundle) != bundle or bundle.get('schema_version') != SCHEMA
            or bundle.get('kind') != 'fund_composition_bundle'):
        raise ValueError('Changed or unsupported composition bundle')
    if bundle['composition_id'] != digest({s: v['content_sha256'] for s, v in bundle['snapshots'].items()}):
        raise ValueError('Composition dependency identity mismatch')
    funds, receipts = {}, []
    for symbol, snapshot in bundle['snapshots'].items():
        if seal(snapshot) != snapshot or snapshot['symbol'] != symbol:
            raise ValueError('Changed composition snapshot')
        fund = snapshot['fund']
        receipt = dict(symbol=symbol, provider=snapshot['source']['provider'], page=snapshot['source']['page'],
            as_of=fund['as_of'], checked_on=bundle['checks'][symbol], sha256=snapshot['raw_sha256'],
            snapshot_id=snapshot['content_sha256'], published_weight=fund['published_weight'], warnings=[], refresh_due=False)
        warnings = exposures.freshness(receipt, bundle['policy'], today or date.fromisoformat(bundle['frozen_on']))
        if warnings:
            raise ValueError(symbol + ': ' + '; '.join(warnings))
        funds[symbol] = deepcopy(fund)
        receipts.append(receipt)
    return funds, receipts


IDENTITY_BASES = ('provider_and_estimated_v1', 'identifiers_only_v1')


def composition_book(bundle, direct_rows=(), *, identity_basis):
    """Map provider facts to the native composition input using existing IDs.

    No dollars, allocation or risk math here. Unmatched and unpublished weights
    are deliberately left out; native projection retains their remainder.
    """
    if identity_basis not in IDENTITY_BASES:
        raise ValueError('Unsupported composition identity basis')
    allow_estimates = identity_basis == 'provider_and_estimated_v1'
    funds, _ = load_bundle(bundle)
    direct_rows = list(direct_rows)
    ids = exposures.Identities([r for f in funds.values() for r in f['rows']] + direct_rows)
    compositions, direct, estimated = {}, {}, []
    for symbol, fund in funds.items():
        weights = {}
        for row in fund['rows']:
            ident, inferred = ids.resolve(row)
            if ident is not None and (allow_estimates or not inferred):
                weights[ident] = exposures.exact_weight_sum((weights.get(ident, Decimal(0)), Decimal(row['weight_decimal'])))
                if inferred:
                    estimated.append(dict(fund=symbol, company=ident, weight=row['weight']))
        compositions[symbol] = {k: str(v) for k, v in sorted(weights.items())}
    for row in direct_rows:
        ident, inferred = ids.resolve(row)
        if ident and (allow_estimates or not inferred):
            if row['ticker'] in direct and direct[row['ticker']] != ident:
                raise ValueError('Ambiguous direct symbol identity')
            direct[row['ticker']] = ident
            if inferred:
                estimated.append(dict(symbol=row['ticker'], company=ident))
    return dict(funds=compositions, direct=direct,
                fund_coverage={s: deepcopy(f['coverage']) for s, f in funds.items()},
                estimated_identity_symbols=sorted({r.get('fund', r.get('symbol')) for r in estimated})), estimated


def dependencies(bundle, holdings, policy, risk_model_id):
    """Deterministic invalidation keys; these do not assert model validation."""
    load_bundle(bundle)
    if not re.fullmatch('[0-9a-f]{64}', risk_model_id):
        raise ValueError('Explicit risk-model content identity required')
    return seal(dict(composition_id=bundle['composition_id'], holdings_id=digest(holdings),
                     policy_id=digest(policy), risk_model_id=risk_model_id))


def main():
    import argparse
    from tools.runtime import stated_mode
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['status', 'import', 'refresh', 'accept', 'freeze'])
    parser.add_argument('--catalog', type=Path, required=True)
    parser.add_argument('--store', type=Path, required=True)
    parser.add_argument('--today', type=date.fromisoformat, default=date.today())
    parser.add_argument('--symbols', nargs='+')
    parser.add_argument('--file', type=Path)
    parser.add_argument('--snapshot')
    parser.add_argument('--reason')
    args = parser.parse_args()
    store = Store(args.store, json.loads(args.catalog.read_text()))
    if args.command == 'status':
        result = store.status(args.today)
    elif args.command == 'freeze':
        result = store.freeze(args.symbols, args.today)
    elif args.command == 'refresh':
        if stated_mode() != 'private':
            parser.error('Network composition refresh requires explicit private mode; use invented imports in development')
        result = store.refresh_due(args.today, exposures.download)
    else:
        if not args.symbols or len(args.symbols) != 1:
            parser.error('Select exactly one fund')
        if args.command == 'import':
            if not args.file:
                parser.error('Import requires --file')
            result = store.ingest(args.symbols[0], args.file.read_bytes(), args.today)
        else:
            if not args.snapshot or not args.reason:
                parser.error('Accept requires --snapshot and --reason')
            store.accept(args.symbols[0], args.snapshot, args.today, args.reason)
            result = store.status(args.today)
    print(json.dumps(result, sort_keys=True, allow_nan=False, indent=2))
    if args.command == 'refresh' and any(status in ('failed', 'needs_review') for status in result.values()):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
