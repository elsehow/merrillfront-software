"""Exact-identifier OpenFIGI mapping, bounded public transport and response import.

Exact identifiers only. No ticker search, credentials or inferred issuer links.
The explicit transport can capture batches separately; only successful,
content-bound responses are imported. Development examples are invented.
"""
import argparse
from datetime import date, datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
import hashlib
import json
from pathlib import Path
import re
import urllib.error
import urllib.request

from tools.comparison.contract import digest, seal
from tools.facts.security_master import IDENTIFIERS, Resolver, revise, validate, write

ENDPOINT = 'https://api.openfigi.com/v3/mapping'
TYPES = {'isin': 'ID_ISIN', 'cusip': 'ID_CUSIP', 'sedol': 'ID_SEDOL'}
INSTRUMENTS = {'Common Stock': 'ordinary', 'Preferred Stock': 'preferred', 'Depositary Receipt': 'adr'}


def _cached(resolver, security):
    for _, claim in resolver.by_subject['identifier', security]:
        evidence = resolver.master['evidence'][claim['evidence']]
        if (claim['namespace'] == 'share_class_figi' and evidence.get('source_uri') == ENDPOINT
                and evidence.get('batch_id')):
            result = resolver.resolve('reference', {'share_class_figi': claim['value']})
            if result['status'] == 'resolved' and result['security_id'] == security:
                return True
    return False


def _check_jobs(master, batch, *, observed_on, batch_master=None):
    validate(master)
    original = validate(batch_master) if batch_master is not None else master
    if (original['authorities'] != master['authorities']
            or any(any(key not in master[field] or master[field][key] != value
                       for key, value in original[field].items())
                   for field in ('entities', 'evidence', 'assertions', 'retirements'))):
        raise ValueError('Batch master must be an unchanged subset of the current registry')
    if (seal(batch) != batch or batch['schema_version'] != 1 or batch['kind'] != 'openfigi_identifier_batch'
            or batch['endpoint'] != ENDPOINT or batch['master_id'] != original['content_sha256']
            or not 1 <= len(batch['jobs']) <= 10 or batch['evaluated_on'] > observed_on):
        raise ValueError('Changed or mismatched exact-identifier batch')
    resolver = Resolver(master, as_of=observed_on, evaluated_on=observed_on)
    reverse = {value: key for key, value in TYPES.items()}
    for job in batch['jobs']:
        request = job['request']
        if set(request) != {'idType', 'idValue'} or request['idType'] not in reverse:
            raise ValueError('Only exact security identifier requests are supported')
        linked = resolver.resolve('reference', {reverse[request['idType']]: request['idValue']})
        if linked['status'] != 'resolved' or linked['security_id'] != job['security_id']:
            raise ValueError('Request security evidence is conflicting or no longer active')


def _post(body):
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, *args, **kwargs):
            return None
    request = urllib.request.Request(ENDPOINT, data=body, method='POST',
        headers={'Content-Type': 'application/json', 'Accept': 'application/json'})
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=20)
    except urllib.error.HTTPError as error:
        response = error
    with response:
        raw = response.read(8 * 1024 * 1024 + 1)
        if len(raw) > 8 * 1024 * 1024:
            raise ValueError('Mapping response exceeds bounded size')
        return response.status, dict(response.headers), raw


def fetch(master, batch, *, now, transport=_post, prior_receipt=None):
    """One public request, at most 10 jobs. Persist cooldown, never sleep/retry here.

    A scheduler must honor not_before across all jobs sharing its public quota.
    No API keys, credential lookup, quotes, or broker endpoints are supported.
    """
    if now.tzinfo is None or now.utcoffset() != timedelta(0):
        raise ValueError('Explicit UTC time required')
    _check_jobs(master, batch, observed_on=now.date().isoformat())
    if prior_receipt is not None:
        if seal(prior_receipt) != prior_receipt or prior_receipt['kind'] != 'openfigi_capture':
            raise ValueError('Changed prior fetch receipt')
        if now < datetime.fromisoformat(prior_receipt['not_before']):
            raise ValueError('Public reference cooldown is still active')
    body = json.dumps([job['request'] for job in batch['jobs']], separators=(',', ':')).encode()
    status, headers, raw, failure = None, {}, b'', None
    try:
        status, headers, raw = transport(body)
        if type(status) is not int or not isinstance(raw, bytes) or len(raw) > 8 * 1024 * 1024:
            raise ValueError('Malformed or oversized transport response')
    except (OSError, ValueError, TimeoutError) as error:
        status, raw, failure = None, b'', type(error).__name__
    headers = {key.lower(): value for key, value in headers.items()}
    delay = 3 if status == 200 else 60
    for name in ('retry-after', 'ratelimit-reset'):
        if name == 'ratelimit-reset' and str(headers.get('ratelimit-remaining')) != '0' and status != 429:
            continue
        value = headers.get(name)
        if value is None:
            continue
        try:
            seconds = int(value) if str(value).isdigit() else int((parsedate_to_datetime(value) - now).total_seconds())
            # Malformed or unreasonable retry dates do not cause a tight loop.
            maximum = int((datetime.max.replace(tzinfo=timezone.utc) - now).total_seconds()) - 1
            delay = max(delay, min(max(seconds, 0), maximum))
        except (ValueError, TypeError, OverflowError):
            delay = max(delay, 60)
    receipt = seal(dict(schema_version=1, kind='openfigi_capture', batch_id=batch['content_sha256'],
        master_id=master['content_sha256'], endpoint=ENDPOINT, observed_at=now.isoformat(),
        status=status, failure=failure, request_sha256=hashlib.sha256(body).hexdigest(),
        response_sha256=hashlib.sha256(raw).hexdigest(),
        not_before=(now + timedelta(seconds=delay)).isoformat()))
    return raw, receipt


def plan(master, *, evaluated_on, batch_size=10, refresh=False):
    """Bridge known securities into FIGIs; never ask a name search to establish one."""
    if type(batch_size) is not int or not 1 <= batch_size <= 10:
        raise ValueError('Unauthenticated batches are bounded to 10 exact-identifier jobs')
    resolver = Resolver(master, as_of=evaluated_on, evaluated_on=evaluated_on)
    jobs = []
    for security, entity in sorted(master['entities'].items()):
        if entity['kind'] != 'security':
            continue
        if not refresh and _cached(resolver, security):
            continue
        for namespace in TYPES:
            options = sorted((claim['value'] for _, claim in resolver.by_subject['identifier', security]
                              if claim['namespace'] == namespace))
            if not options:
                continue
            value = options[0]
            # Conflicting claims are queued by the registry, never used as a
            # bridge that would propagate a mistaken association to more IDs.
            result = resolver.resolve('reference', {namespace: value})
            if result['security_id'] != security or result['status'] != 'resolved':
                continue
            jobs.append(dict(security_id=security, request=dict(idType=TYPES[namespace], idValue=value)))
            break
    return [seal(dict(schema_version=1, kind='openfigi_identifier_batch', endpoint=ENDPOINT,
            master_id=master['content_sha256'], evaluated_on=evaluated_on, jobs=jobs[i:i + batch_size]))
            for i in range(0, len(jobs), batch_size)]


def import_response(master, batch, raw, *, observed_on, valid_until, authority, batch_master=None, capture=None):
    """Resolve identifier evidence only; no current response is backdated."""
    _check_jobs(master, batch, observed_on=observed_on, batch_master=batch_master)
    if capture is not None:
        request_bytes = json.dumps([job['request'] for job in batch['jobs']], separators=(',', ':')).encode()
        if (seal(capture) != capture or capture['kind'] != 'openfigi_capture' or capture['status'] != 200
                or capture['failure'] is not None or capture['batch_id'] != batch['content_sha256']
                or capture['endpoint'] != ENDPOINT or capture['master_id'] != batch['master_id']
                or capture['request_sha256'] != hashlib.sha256(request_bytes).hexdigest()
                or capture['response_sha256'] != hashlib.sha256(raw).hexdigest()
                or datetime.fromisoformat(capture['observed_at']).date().isoformat() != observed_on):
            raise ValueError('Failed or mismatched reference capture')
    if not batch['evaluated_on'] <= observed_on < valid_until:
        raise ValueError('Invalid observation interval')
    date.fromisoformat(observed_on); date.fromisoformat(valid_until)
    if len(raw) > 8 * 1024 * 1024:
        raise ValueError('Mapping response exceeds bounded size')
    response = json.loads(raw)
    if not isinstance(response, list) or len(response) != len(batch['jobs']):
        raise ValueError('Response must correspond to every request job in order')
    evidence = dict(authority=authority, source_uri=ENDPOINT,
        source_sha256=hashlib.sha256(raw).hexdigest(), observed_on=observed_on, valid_until=valid_until,
        rationale='Exact-identifier mapping response; no issuer inference', batch_id=batch['content_sha256'],
        adapter_implementation_id=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    if capture is not None:
        evidence['capture_id'] = capture['content_sha256']
    evidence_id = digest(evidence)
    entities, assertions, exceptions, imported_jobs = {}, [], [], []
    for job, answer in zip(batch['jobs'], response):
        security = job['security_id']
        if not isinstance(answer, dict) or set(answer) != {'data'} or not isinstance(answer['data'], list) or not answer['data']:
            exceptions.append(dict(job=job, reason='provider_error_warning_or_no_results'))
            continue
        rows = answer['data']
        expected = master['entities'][security]['instrument']
        if len(rows) > 15000:
            raise ValueError('Too many mapping results')
        if any(not isinstance(row, dict)
               or row.get('marketSector') != 'Equity'
               or INSTRUMENTS.get(row.get('securityType2')) != expected
               or any(not isinstance(row.get(key), str) or not re.fullmatch(IDENTIFIERS['figi'], row[key])
                      for key in ('figi', 'shareClassFIGI')) for row in rows):
            exceptions.append(dict(job=job, reason='unsupported_or_malformed_security_result'))
            continue
        share_classes = {row['shareClassFIGI'] for row in rows}
        if len(share_classes) != 1:
            exceptions.append(dict(job=job, reason='multiple_share_classes'))
            continue
        base = dict(evidence=evidence_id, **{'from': observed_on, 'to': valid_until})
        pending = [dict(base, kind='identifier', subject=security, namespace='share_class_figi',
                        value=next(iter(share_classes)))]
        new_entities = {}
        for row in rows:
            listing = 'listing:figi:' + row['figi']
            # Names are descriptive, not an identity decision or mutable entity key.
            new_entities[listing] = master['entities'].get(listing, dict(kind='listing', name=row['figi']))
            pending += [dict(base, kind='identifier', subject=listing, namespace='figi', value=row['figi']),
                        dict(base, kind='listing_security', subject=listing, object=security)]
        keys = [('share_class_figi', next(iter(share_classes)))] + [('figi', row['figi']) for row in rows]
        entities.update(new_entities)
        assertions += pending
        imported_jobs.append((job, keys))
    result = revise(master, entities=entities, evidence=[evidence], assertions=assertions)
    # Evaluate all returned claims together. Contradictory evidence must block
    # both sides, independent of response order; never keep the first match.
    check = Resolver(result, as_of=observed_on, evaluated_on=observed_on)
    for job, keys in imported_jobs:
        if any(check.resolve('reference', {ns: value})['security_id'] != job['security_id']
               or check.resolve('reference', {ns: value})['status'] != 'resolved' for ns, value in keys):
            exceptions.append(dict(job=job, reason='conflicts_with_registered_security'))
    receipt = seal(dict(schema_version=1, kind='openfigi_identifier_import', batch_id=batch['content_sha256'],
        source_master_id=master['content_sha256'], result_master_id=result['content_sha256'],
        response_sha256=evidence['source_sha256'], observed_on=observed_on,
        imported_assertions=len({digest(claim) for claim in assertions}), exceptions=exceptions))
    return result, receipt


def update(master, *, now, authority, valid_days=30, transport=_post, prior_receipt=None):
    """One resumable maintenance step: reuse cache, respect quota, fetch and import.

    The caller persists returned artifacts and explicitly selects the next
    registry. Failure retains the input snapshot. No release pointer is changed.
    """
    if type(valid_days) is not int or not 1 <= valid_days <= 90:
        raise ValueError('Reference recheck interval must be 1–90 days')
    if now.tzinfo is None or now.utcoffset() != timedelta(0):
        raise ValueError('Explicit UTC time required')
    validate(master)
    if not {'identifier', 'listing_security'}.issubset(master['authorities'].get(authority, {}).get('claims', [])):
        raise ValueError('Reference authority requires identifier and listing capabilities')
    batches = plan(master, evaluated_on=now.date().isoformat())
    if not batches:
        resolver = Resolver(master, as_of=now.date().isoformat(), evaluated_on=now.date().isoformat())
        securities = [key for key, entity in master['entities'].items() if entity['kind'] == 'security']
        missing = [key for key in securities if not _cached(resolver, key)]
        return master, dict(status='needs_reference_review' if missing or not securities else 'cached',
                            pending_batches=0, securities_without_current_mapping=missing), b''
    if prior_receipt is not None:
        if seal(prior_receipt) != prior_receipt or prior_receipt['kind'] != 'openfigi_capture':
            raise ValueError('Changed prior fetch receipt')
        if now < datetime.fromisoformat(prior_receipt['not_before']):
            return master, dict(status='cooldown', pending_batches=len(batches), prior_capture=prior_receipt), b''
    batch = batches[0]
    raw, capture = fetch(master, batch, now=now, transport=transport, prior_receipt=prior_receipt)
    artifacts = dict(status='failed', batch=batch, capture=capture, pending_batches=len(batches))
    if capture['status'] != 200 or capture['failure'] is not None:
        return master, artifacts, raw
    try:
        result, receipt = import_response(master, batch, raw, observed_on=now.date().isoformat(),
            valid_until=(now.date() + timedelta(days=valid_days)).isoformat(), authority=authority, capture=capture)
    except (ValueError, KeyError, TypeError) as error:
        artifacts['import_failure'] = type(error).__name__
        return master, artifacts, raw
    artifacts.update(status='imported_with_exceptions' if receipt['exceptions'] else 'imported', import_receipt=receipt)
    return result, artifacts, raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    jobs = commands.add_parser('plan')
    jobs.add_argument('--today', required=True)
    jobs.add_argument('--refresh', action='store_true', help='Recheck still-current cached mappings')
    ingest = commands.add_parser('import')
    ingest.add_argument('--batch', type=Path, required=True)
    ingest.add_argument('--response', type=Path, required=True)
    ingest.add_argument('--observed-on', required=True)
    ingest.add_argument('--valid-until', required=True)
    ingest.add_argument('--authority', required=True)
    ingest.add_argument('--store', type=Path, required=True)
    ingest.add_argument('--batch-master', type=Path, help='Original plan snapshot when importing multiple batches')
    ingest.add_argument('--capture', type=Path, help='Required for a fetched response; omit only for reviewed offline fixtures')
    capture = commands.add_parser('fetch', help='Explicitly fetch one bounded public identifier batch; no quotes')
    capture.add_argument('--batch', type=Path, required=True)
    capture.add_argument('--prior-receipt', type=Path, help='Last capture across this quota, including failed requests')
    maintenance = commands.add_parser('update', help='One bounded automatic public-reference maintenance step')
    maintenance.add_argument('--authority', required=True)
    maintenance.add_argument('--valid-days', type=int, default=30)
    maintenance.add_argument('--prior-receipt', type=Path)
    maintenance.add_argument('--store', type=Path, required=True)
    for command in (jobs, ingest, capture, maintenance):
        command.add_argument('--master', type=Path, required=True)
        command.add_argument('--destination', type=Path, required=True)
    args = parser.parse_args()
    master = json.loads(args.master.read_text())
    if args.command == 'plan':
        batches = plan(master, evaluated_on=args.today, refresh=args.refresh)
        args.destination.mkdir(parents=True, exist_ok=False)
        for batch in batches:
            (args.destination / (batch['content_sha256'] + '.json')).write_text(json.dumps(batch, indent=2) + '\n')
        print(f'{len(batches)} bounded batches; no requests sent')
    elif args.command == 'update':
        if args.destination.exists():
            raise ValueError('Maintenance destination must be new')
        result, artifacts, raw = update(master, now=datetime.now(timezone.utc), authority=args.authority,
            valid_days=args.valid_days,
            prior_receipt=json.loads(args.prior_receipt.read_text()) if args.prior_receipt else None)
        args.destination.mkdir(parents=True, exist_ok=False)
        for key in ('batch', 'capture', 'import_receipt', 'prior_capture'):
            if key in artifacts:
                (args.destination / (key + '.json')).write_text(json.dumps(artifacts[key], indent=2) + '\n')
        if 'capture' in artifacts:
            (args.destination / 'response.json').write_bytes(raw)
        receipt = seal(dict(kind='security_master_update', source_master_id=master['content_sha256'],
            result_master_id=result['content_sha256'], **artifacts))
        (args.destination / 'update.json').write_text(json.dumps(receipt, indent=2) + '\n')
        print(write(result, args.store))
    elif args.command == 'fetch':
        if args.destination.exists():
            raise ValueError('Capture destination must be new')
        batch = json.loads(args.batch.read_text())
        raw, receipt = fetch(master, batch, now=datetime.now(timezone.utc),
            prior_receipt=json.loads(args.prior_receipt.read_text()) if args.prior_receipt else None)
        args.destination.mkdir(parents=True, exist_ok=False)
        (args.destination / 'batch.json').write_bytes(args.batch.read_bytes())
        (args.destination / 'response.json').write_bytes(raw)
        (args.destination / 'capture.json').write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps(receipt, indent=2))
    else:
        raw = args.response.read_bytes()
        result, receipt = import_response(master, json.loads(args.batch.read_text()), raw,
            observed_on=args.observed_on, valid_until=args.valid_until, authority=args.authority,
            batch_master=json.loads(args.batch_master.read_text()) if args.batch_master else None,
            capture=json.loads(args.capture.read_text()) if args.capture else None)
        args.destination.mkdir(parents=True, exist_ok=False)
        (args.destination / (receipt['response_sha256'] + '.raw')).write_bytes(raw)
        (args.destination / 'batch.json').write_bytes(args.batch.read_bytes())
        if args.capture:
            (args.destination / 'capture.json').write_bytes(args.capture.read_bytes())
        (args.destination / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
        print(write(result, args.store))


if __name__ == '__main__':
    main()
