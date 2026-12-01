"""Versioned security identities and repeatable exception review, without dollars.

Trust is configured, not inferred from a checksum. Registries contain only
reviewed reference facts; this development environment uses invented examples.
All dates are UTC calendar dates, with exclusive interval ends. No network I/O.
"""
import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from datetime import date
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

from tools.comparison.contract import digest, seal

RULES = 'security_master_v1'
KINDS = {'identifier', 'listing_security', 'security_company', 'alias', 'retirement'}
IDENTIFIERS = {'figi': r'BBG[A-Z0-9]{9}', 'share_class_figi': r'BBG[A-Z0-9]{9}',
               'isin': r'[A-Z]{2}[A-Z0-9]{9}[0-9]', 'cusip': r'[A-Z0-9*@#]{9}',
               'sedol': r'[A-Z0-9]{7}'}
FIELDS = ('name', 'ticker', 'country', 'exchange', 'currency', *IDENTIFIERS)


def implementation_id():
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def _text(value):
    if not isinstance(value, str) or not value.strip() or len(value) > 2048:
        raise ValueError('Expected bounded nonempty text')
    return value


def _date(value):
    if not isinstance(value, str) or date.fromisoformat(value).isoformat() != value:
        raise ValueError('Expected ISO calendar date')
    return value


def _hash(value):
    if not isinstance(value, str) or not re.fullmatch('[a-f0-9]{64}', value):
        raise ValueError('Expected content SHA-256')
    return value


def observation(provider, row):
    """Exclude weights, snapshot dates and fund membership from a reusable alias."""
    _text(provider)
    metadata = {key: '' if row.get(key) is None else row[key] for key in FIELDS}
    if any(not isinstance(value, str) or len(value) > 2048 for value in metadata.values()):
        raise ValueError('Identity metadata must be textual')
    return dict(provider=provider, metadata=metadata)


def create(authorities):
    packet = seal(dict(schema_version=1, kind='security_master', rules=RULES,
        parent_id=None, authorities=deepcopy(authorities), entities={}, evidence={},
        assertions={}, retirements={}))
    validate(packet)
    return packet


def validate(master):
    try:
        if (master['schema_version'] != 1 or master['kind'] != 'security_master'
                or master['rules'] != RULES or seal(master) != master):
            raise ValueError('Changed or unsupported security master')
        if master['parent_id'] is not None:
            _hash(master['parent_id'])
        for name, authority in master['authorities'].items():
            _text(name)
            if (not isinstance(authority['claims'], list) or not authority['claims']
                    or set(authority['claims']) - KINDS):
                raise ValueError('Explicit authority capabilities required')
            _text(authority['usage_basis'])
        for key, entity in master['entities'].items():
            _text(key); _text(entity['name'])
            if entity['kind'] not in ('company', 'security', 'listing'):
                raise ValueError('Unknown entity kind')
            if entity['kind'] == 'security' and entity['instrument'] not in ('ordinary', 'preferred', 'reit', 'adr'):
                raise ValueError('Unsupported instrument; explicit equity relationship required')
        for key, evidence in master['evidence'].items():
            if digest(evidence) != key or evidence['authority'] not in master['authorities']:
                raise ValueError('Untrusted or changed evidence')
            _text(evidence['source_uri']); _hash(evidence['source_sha256'])
            _text(evidence['rationale'])
            if _date(evidence['observed_on']) >= _date(evidence['valid_until']):
                raise ValueError('Evidence freshness interval must be nonempty')
        for key, claim in master['assertions'].items():
            if key != digest(claim):
                raise ValueError('Changed assertion')
            kind = claim['kind']
            _authorized(master, claim, kind)
            if _date(claim['from']) >= _date(claim['to']):
                raise ValueError('Assertion interval must be nonempty')
            entity = master['entities'][claim['subject']]
            if kind == 'identifier':
                namespace = claim['namespace']
                if (entity['kind'] not in ('listing', 'security') or namespace not in IDENTIFIERS
                        or not isinstance(claim['value'], str)
                        or not re.fullmatch(IDENTIFIERS[namespace], claim['value'])):
                    raise ValueError('Invalid identifier assertion')
                if namespace == 'share_class_figi' and entity['kind'] != 'security':
                    raise ValueError('Share-class FIGI must identify a security')
            elif kind == 'listing_security':
                if entity['kind'] != 'listing' or master['entities'][claim['object']]['kind'] != 'security':
                    raise ValueError('Expected listing to security relationship')
            elif kind == 'security_company':
                if entity['kind'] != 'security' or master['entities'][claim['object']]['kind'] != 'company':
                    raise ValueError('Expected security to company relationship')
                expected = 'underlying_company' if entity['instrument'] == 'adr' else 'issuer'
                if claim['relationship'] != expected:
                    raise ValueError('Explicit issuer or ADR underlying-company relationship required')
            elif kind == 'alias':
                if (entity['kind'] != 'security'
                        or observation(claim['observation']['provider'], claim['observation']['metadata']) != claim['observation']):
                    raise ValueError('Invalid provider-specific alias')
                _text(claim['review_reason'])
            else:
                raise ValueError('Unsupported assertion kind')
        for key, retirement in master['retirements'].items():
            if key != digest(retirement) or retirement['assertion'] not in master['assertions']:
                raise ValueError('Invalid retirement')
            _authorized(master, retirement, 'retirement')
            _date(retirement['effective_on'])
        return master
    except (KeyError, TypeError, AttributeError) as error:
        raise ValueError('Malformed security master') from error


def _authorized(master, record, kind):
    evidence = master['evidence'][record['evidence']]
    if kind not in master['authorities'][evidence['authority']]['claims']:
        raise ValueError('Authority is not allowed to assert ' + kind)


def revise(master, *, entities=None, evidence=(), assertions=(), retirements=()):
    """Append facts; corrections retire old assertions, never rewrite history."""
    validate(master)
    result = deepcopy(master)
    for key, entity in (entities or {}).items():
        if key in result['entities'] and result['entities'][key] != entity:
            raise ValueError('Stable entities cannot be overwritten')
        result['entities'][key] = deepcopy(entity)
    for field, records in [('evidence', evidence), ('assertions', assertions), ('retirements', retirements)]:
        for record in records:
            result[field][digest(record)] = deepcopy(record)
    # An identical import is an idempotent operation, including its revision ID.
    if result == master:
        return result
    result['parent_id'] = master['content_sha256']
    result = seal(result)
    validate(result)
    return result


def write(master, directory):
    validate(master)
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / (master['content_sha256'] + '.json')
    raw = json.dumps(master, sort_keys=True, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', dir=directory, delete=False) as stream:
        temporary = Path(stream.name)
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    try:
        try:
            os.link(temporary, path)
        except FileExistsError:
            if path.read_text() != raw:
                raise ValueError('Immutable registry file differs')
    finally:
        temporary.unlink()
    return path


def import_reference(master, reference, evidence_root):
    """Import an already reviewed normalized export, verifying its retained bytes."""
    if set(reference) - {'entities', 'evidence', 'assertions', 'retirements'}:
        raise ValueError('Unsupported reference import fields')
    for evidence in reference.get('evidence', []):
        verify_evidence_bytes(evidence, evidence_root)
    return revise(master, **reference)


def verify_evidence_bytes(evidence, evidence_root):
    identity = _hash(evidence['source_sha256'])
    raw = (Path(evidence_root) / (identity + '.raw')).read_bytes()
    if hashlib.sha256(raw).hexdigest() != identity:
        raise ValueError('Reference evidence bytes changed')


class Resolver:
    def __init__(self, master, *, as_of, evaluated_on):
        self.master = validate(master)
        self.as_of, self.evaluated_on = _date(as_of), _date(evaluated_on)
        if as_of > evaluated_on:
            raise ValueError('Cannot resolve future holdings')
        self.by_identifier, self.by_alias, self.by_subject = defaultdict(list), defaultdict(list), defaultdict(list)
        self.inactive_identifiers, self.inactive_aliases = set(), set()
        self.retired = set()
        self.by_name = defaultdict(set)
        for key, entity in master['entities'].items():
            if entity['kind'] == 'security':
                self.by_name[' '.join(entity['name'].casefold().split())].add(key)
        for event in master['retirements'].values():
            evidence = master['evidence'][event['evidence']]
            # A known correction stays effective even when its evidence later ages.
            if event['effective_on'] <= as_of and evidence['observed_on'] <= evaluated_on:
                self.retired.add(event['assertion'])
        for key, claim in master['assertions'].items():
            active = self.active(key, claim)
            if claim['kind'] == 'identifier':
                identity = (claim['namespace'], claim['value'])
                if active:
                    self.by_identifier[identity].append((key, claim))
                else:
                    self.inactive_identifiers.add(identity)
            elif claim['kind'] == 'alias':
                identity = digest(claim['observation'])
                if active:
                    self.by_alias[identity].append((key, claim))
                else:
                    self.inactive_aliases.add(identity)
            if active:
                self.by_subject[(claim['kind'], claim['subject'])].append((key, claim))

    def active(self, key, claim):
        evidence = self.master['evidence'][claim['evidence']]
        return (key not in self.retired and claim['from'] <= self.as_of < claim['to']
                and evidence['observed_on'] <= self.evaluated_on < evidence['valid_until'])

    def security(self, entity):
        if self.master['entities'][entity]['kind'] == 'security':
            return {entity}, []
        links = self.by_subject['listing_security', entity]
        return {claim['object'] for _, claim in links}, [key for key, _ in links]

    def resolve(self, provider, row):
        observed = observation(provider, row)
        result = dict(observation=observed, observation_id=digest(observed), status='unresolved',
                      reasons=[], security_id=None, company_id=None, assertion_ids=[], candidates=[])
        supplied = [(namespace, observed['metadata'][namespace]) for namespace in IDENTIFIERS
                    if observed['metadata'][namespace]]
        groups, claims, missing = [], [], []
        for namespace, value in supplied:
            if not re.fullmatch(IDENTIFIERS[namespace], value):
                result['reasons'].append('malformed_identifier:' + namespace)
                continue
            records = self.by_identifier[namespace, value]
            if not records:
                missing.append('inactive_identifier' if (namespace, value) in self.inactive_identifiers else 'unknown_identifier')
                continue
            securities = set()
            for key, claim in records:
                found, links = self.security(claim['subject'])
                securities |= found
                claims += [key, *links]
                if len(found) != 1:
                    result['reasons'].append('missing_or_conflicting_listing_relationship')
            groups.append(securities)
        aliases = self.by_alias[result['observation_id']]
        if aliases:
            groups.append({claim['subject'] for _, claim in aliases})
            claims += [key for key, _ in aliases]
        all_securities = set().union(*groups) if groups else set()
        if len(all_securities) > 1 or any(len(group) != 1 for group in groups):
            result['reasons'].append('conflicting_security_evidence')
        # A review alias can address absent IDs, but cannot override a supplied
        # unknown, expired or conflicting strong identifier.
        result['reasons'] += sorted(set(missing))
        if not supplied and not aliases:
            result['reasons'].append('inactive_alias' if result['observation_id'] in self.inactive_aliases else 'needs_identifier_or_review')
        if len(all_securities) == 1 and not result['reasons']:
            security = next(iter(all_securities))
            links = self.by_subject['security_company', security]
            companies = {claim['object'] for _, claim in links}
            claims += [key for key, _ in links]
            result['security_id'] = security
            if len(companies) == 1:
                result.update(status='resolved', company_id=next(iter(companies)))
            else:
                result['reasons'].append('missing_or_conflicting_company_relationship')
        result['assertion_ids'] = sorted(set(claims))
        if result['status'] != 'resolved':
            name = ' '.join(observed['metadata']['name'].casefold().split())
            candidates = all_securities | self.by_name.get(name, set())
            result['candidates'] = sorted(candidates)
        return result


def resolve_bundle(master, bundle, direct_rows=(), *, evaluated_on):
    from tools.facts.compositions import load_bundle
    funds, _ = load_bundle(bundle, date.fromisoformat(evaluated_on))
    results = []
    resolvers = {}
    for symbol, fund in sorted(funds.items()):
        if fund['as_of'] not in resolvers:
            resolvers[fund['as_of']] = Resolver(master, as_of=fund['as_of'], evaluated_on=evaluated_on)
        resolver = resolvers[fund['as_of']]
        provider = bundle['snapshots'][symbol]['source']['provider']
        for row in fund['rows']:
            result = resolver.resolve(provider, row)
            results.append(dict(result, fund=symbol, row_id=digest(row), weight_decimal=row['weight_decimal']))
    resolver = Resolver(master, as_of=evaluated_on, evaluated_on=evaluated_on)
    seen = set()
    for row in direct_rows:
        symbol = _text(row['ticker'])
        if symbol in seen:
            raise ValueError('Duplicate direct security symbol')
        seen.add(symbol)
        results.append(dict(resolver.resolve('direct', row), fund=None, symbol=symbol, row_id=digest(row)))
    exceptions = {}
    for result in results:
        if result['status'] == 'resolved':
            continue
        # A review item is stable across weight updates; occurrence IDs retain
        # the exact rows and as-of resolution used for this particular run.
        key = result['observation_id']
        item = exceptions.setdefault(key, dict(observation=result['observation'],
            reasons=[], candidates=[], occurrences=[]))
        item['reasons'] = sorted(set(item['reasons']) | set(result['reasons']))
        item['candidates'] = sorted(set(item['candidates']) | set(result['candidates']))
        item['occurrences'].append({k: result[k] for k in ('fund', 'row_id', 'weight_decimal', 'symbol') if k in result})
    return seal(dict(schema_version=1, kind='security_identity_resolution', rules=RULES,
        implementation_id=implementation_id(), master_id=master['content_sha256'],
        bundle_id=bundle['content_sha256'], evaluated_on=evaluated_on, rows=results,
        exceptions=exceptions, counts=dict(Counter(row['status'] for row in results))))


def composition_book(master, bundle, direct_rows, *, evaluated_on):
    """Translate resolved identities to the existing native contract; no dollar math."""
    from decimal import Decimal
    from tools.facts.exposures import exact_weight_sum
    resolution = resolve_bundle(master, bundle, direct_rows, evaluated_on=evaluated_on)
    weights = {symbol: {} for symbol in bundle['snapshots']}
    direct = {}
    for row in resolution['rows']:
        if row['status'] != 'resolved':
            continue
        if row['fund'] is None:
            direct[row['symbol']] = row['company_id']
        else:
            company = row['company_id']
            fund = weights[row['fund']]
            fund[company] = exact_weight_sum((fund.get(company, Decimal(0)), Decimal(row['weight_decimal'])))
    book = dict(funds={s: {key: str(value) for key, value in sorted(fund.items())} for s, fund in weights.items()},
        direct=direct, estimated_identity_symbols=[],
        fund_coverage={s: deepcopy(snap['fund']['coverage']) for s, snap in bundle['snapshots'].items()})
    return book, resolution


def review_alias(master, resolution, exception_id, security_id, evidence, *, valid_from, valid_to, reason):
    validate(master)
    if (seal(resolution) != resolution or resolution['kind'] != 'security_identity_resolution'
            or resolution['master_id'] != master['content_sha256']
            or resolution['implementation_id'] != implementation_id()):
        raise ValueError('Review requires the unchanged current resolution')
    item = resolution['exceptions'][exception_id]
    if digest(item['observation']) != exception_id:
        raise ValueError('Changed exception identity')
    # Supplied strong IDs must be corrected or supported with reference facts,
    # not bypassed by clicking through an alias review.
    if any(item['observation']['metadata'][key] for key in IDENTIFIERS):
        raise ValueError('Resolve supplied identifiers with reference assertions, not an alias')
    claim = dict(kind='alias', subject=security_id, observation=item['observation'],
                 evidence=digest(evidence), review_reason=_text(reason),
                 review_resolution_id=resolution['content_sha256'], **{'from': valid_from, 'to': valid_to})
    return revise(master, evidence=[evidence], assertions=[claim])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    init = commands.add_parser('init')
    init.add_argument('--authorities', type=Path, required=True)
    init.add_argument('--store', type=Path, required=True)
    add = commands.add_parser('import')
    add.add_argument('--reference', type=Path, required=True)
    add.add_argument('--evidence-root', type=Path, required=True)
    review = commands.add_parser('review')
    review.add_argument('--resolution', type=Path, required=True)
    review.add_argument('--exception', required=True)
    review.add_argument('--security', required=True)
    review.add_argument('--evidence', type=Path, required=True)
    review.add_argument('--evidence-root', type=Path, required=True)
    review.add_argument('--valid-from', required=True)
    review.add_argument('--valid-to', required=True)
    review.add_argument('--reason', required=True)
    resolve = commands.add_parser('resolve')
    resolve.add_argument('--bundle', type=Path, required=True)
    resolve.add_argument('--direct-rows', type=Path)
    resolve.add_argument('--today', required=True)
    resolve.add_argument('--output', type=Path, required=True)
    for command in (add, review, resolve):
        command.add_argument('--master', type=Path, required=True)
    for command in (add, review):
        command.add_argument('--store', type=Path, required=True)
    args = parser.parse_args()
    read = lambda path: json.loads(path.read_text())
    if args.command == 'init':
        result = create(read(args.authorities))
    elif args.command == 'import':
        result = import_reference(read(args.master), read(args.reference), args.evidence_root)
    elif args.command == 'review':
        verify_evidence_bytes(read(args.evidence), args.evidence_root)
        result = review_alias(read(args.master), read(args.resolution), args.exception,
            args.security, read(args.evidence), valid_from=args.valid_from, valid_to=args.valid_to, reason=args.reason)
    else:
        result = resolve_bundle(read(args.master), read(args.bundle),
            read(args.direct_rows) if args.direct_rows else [], evaluated_on=args.today)
        with args.output.open('x') as stream:
            stream.write(json.dumps(result, indent=2, sort_keys=True) + '\n')
        print(args.output)
        return
    print(write(result, args.store))


if __name__ == '__main__':
    main()
