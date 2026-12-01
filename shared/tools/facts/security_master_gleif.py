"""Dated GLEIF/ANNA issuer facts plus exact OpenFIGI security evidence.

No network, names-as-identity, backdated API claims, ADR issuer inference or
portfolio arithmetic. Public archives and captures remain outside software Git.
"""
import argparse
import csv
from datetime import date, timedelta
import hashlib
import io
import json
from pathlib import Path
import re
import zipfile

from tools.comparison.contract import digest, seal
from tools.facts.schf_identity_pilot import public_securities, read_captures
from tools.facts.security_master import create, revise, validate, write


def isin_candidate(base):
    """Construct a query candidate, never an accepted security relationship."""
    if not re.fullmatch('[A-Z]{2}[A-Z0-9]{9}', base):
        raise ValueError('Invalid ISIN candidate base')
    digits = ''.join(str(int(c, 36)) for c in base) + '0'
    total = sum(sum(divmod(int(c) * (2 if i % 2 else 1), 10)) for i, c in enumerate(digits[::-1]))
    return base + str(-total % 10)


def candidates(audit, references):
    """NSIN constructions retrieve candidates only; exact API FIGIs must agree."""
    output = {}
    for row in audit:
        if row['status'] not in ('exact_figi_link', 'share_class_link'):
            continue
        for match in row['matches']:
            metadata = references[match['reference_id']]['metadata']
            bases = []
            if re.fullmatch('[A-Z0-9]{9}', metadata.get('cusip', '')):
                bases += [prefix + metadata['cusip'] for prefix in ('US', 'CA')]
            if re.fullmatch('[A-Z0-9]{7}', metadata.get('sedol', '')):
                bases += [prefix + '00' + metadata['sedol'] for prefix in ('GB', 'IE', 'JE', 'GG', 'IM')]
            for base in bases:
                candidate = isin_candidate(base)
                item = dict(row_id=row['row_id'], source_figi=row['source_figi'])
                if item not in output.setdefault(candidate, []):
                    output[candidate].append(item)
    return output


def select_archive(path, wanted, *, source_uri, as_of):
    """Stream a bounded archive; retain only requested exact ISIN rows."""
    stamp = date.fromisoformat(as_of).strftime('%Y%m%d')
    if len(wanted) > 10_000 or Path(path).stat().st_size > 64 * 1024 * 1024:
        raise ValueError('Reference subset or archive exceeds bounds')
    if not source_uri.startswith('https://mapping.gleif.org/api/v2/isin-lei/'):
        raise ValueError('Explicit official GLEIF archive URI required')
    rows = {}
    with zipfile.ZipFile(path) as archive:
        entries = archive.infolist()
        if (len(entries) != 1 or not re.fullmatch(r'lei-isin-' + stamp + r'T\d{6}\.csv', entries[0].filename)
                or entries[0].file_size > 512 * 1024 * 1024):
            raise ValueError('Unexpected archive member, date or size')
        with archive.open(entries[0]) as stream:
            reader = csv.DictReader(io.TextIOWrapper(stream, encoding='utf-8-sig'))
            if reader.fieldnames != ['LEI', 'ISIN']:
                raise ValueError('Unexpected GLEIF mapping schema')
            for line, row in enumerate(reader, 2):
                if line > 15_000_000 or set(row) != {'LEI', 'ISIN'}:
                    raise ValueError('Malformed or oversized mapping')
                if row['ISIN'] not in wanted:
                    continue
                isin, lei = row['ISIN'], row['LEI']
                if (not re.fullmatch('[A-Z]{2}[A-Z0-9]{9}[0-9]', isin)
                        or isin_candidate(isin[:-1]) != isin
                        or not re.fullmatch('[A-Z0-9]{18}[0-9]{2}', lei)
                        or int(''.join(str(int(c, 36)) for c in lei)) % 97 != 1):
                    raise ValueError('Invalid selected ISIN or LEI checksum')
                rows.setdefault(isin, []).append(dict(lei=lei, line=line))
    return seal(dict(kind='gleif_isin_issuer_subset', schema_version=1, as_of=as_of,
        source_uri=source_uri, source_sha256=hashlib.sha256(Path(path).read_bytes()).hexdigest(),
        requested_isins=sorted(wanted), rows=rows))


def query_plan(subset):
    if seal(subset) != subset:
        raise ValueError('Changed issuer subset')
    return dict(kind='schf_public_identifier_followup_plan', queries=[
        dict(request=dict(idType='ID_ISIN', idValue=isin)) for isin in sorted(subset['rows'])])


def current_registry(subset, candidate_rows, captures, *, evaluated_on, master=None):
    """Populate current ordinary/preferred issuer links, retaining every exception.

    The mapping snapshot is dated evidence. API identity assertions start on
    their observation date, never on an older fund's holdings date. Each run's
    validity ends the next calendar day; daily refresh is explicit, not installed.
    """
    today = date.fromisoformat(evaluated_on)
    if seal(subset) != subset or subset['as_of'] != evaluated_on:
        raise ValueError('Unchanged same-day issuer snapshot required for current registry')
    until = (today + timedelta(days=1)).isoformat()
    cache, _, _ = read_captures(Path(captures))
    authorities = {
        'gleif_anna': dict(claims=['security_company'], usage_basis='Public dated GLEIF/ANNA ISIN-to-LEI mapping'),
        'openfigi': dict(claims=['identifier'], usage_basis='Public exact ISIN-to-FIGI responses; current identities only'),
    }
    if master is None:
        master = create(authorities)
    else:
        validate(master)
        if any(master['authorities'].get(key) != value for key, value in authorities.items()):
            raise ValueError('Prior registry needs the same explicit issuer/mapping authorities')
    issuer_evidence = dict(authority='gleif_anna', source_uri=subset['source_uri'], source_sha256=subset['source_sha256'],
        observed_on=evaluated_on, valid_until=until, rationale='Same-day exact ISIN-to-issuer LEI snapshot; no ultimate-parent or ADR underlying inference')
    entities, evidence, claims, audit = {}, {digest(issuer_evidence): issuer_evidence}, [], []
    for isin, references in sorted(subset['rows'].items()):
        leis = {r['lei'] for r in references}
        query = dict(idType='ID_ISIN', idValue=isin)
        record = cache.get(digest(query))
        securities, issue = public_securities(record)
        if record is not None and record['observed_at'][:10] != evaluated_on:
            issue = 'current_identifier_capture_required'
        if len(leis) != 1:
            issue = 'conflicting_issuer_mapping'
        for candidate in candidate_rows.get(isin, []):
            matching = [r for r in securities if r['figi'] == candidate['source_figi']]
            problem = issue or (None if matching else 'no_exact_source_figi')
            types = {(r.get('securityType'), r.get('securityType2')) for r in matching}
            if not problem and types not in ({('Common Stock', 'Common Stock')}, {('Preferred Stock', 'Preferred Stock')}):
                problem = 'unsupported_instrument_or_adr'
            audit.append(dict(candidate, isin=isin, status=problem or 'current_issuer_verified',
                              historical_applicability_verified=False, mapping_rows=references,
                              capture=record['capture'] if record else None))
            if problem:
                continue
            lei = next(iter(leis))
            security, company = 'security:isin:' + isin, 'company:lei:' + lei
            instrument = 'ordinary' if types == {('Common Stock', 'Common Stock')} else 'preferred'
            entities[company] = dict(kind='company', name='Issuer LEI ' + lei, lei=lei)
            entities[security] = dict(kind='security', name=isin, instrument=instrument)
            api_evidence = dict(authority='openfigi', source_uri='https://api.openfigi.com/v3/mapping',
                source_sha256=record['response_sha256'], observed_on=evaluated_on, valid_until=until,
                rationale='Exact ISIN query returned the source FIGI; observed today, not backdated')
            evidence[digest(api_evidence)] = api_evidence
            base = dict(subject=security, **{'from': evaluated_on, 'to': until})
            claims.extend([dict(base, kind='identifier', namespace=namespace, value=value, evidence=digest(api_evidence))
                           for namespace, value in [('isin', isin), ('figi', candidate['source_figi'])]])
            claims.append(dict(base, kind='security_company', object=company, relationship='issuer', evidence=digest(issuer_evidence)))
    master = revise(master, entities=entities, evidence=list(evidence.values()), assertions=claims)
    return master, seal(dict(kind='gleif_current_issuer_audit', evaluated_on=evaluated_on,
        subset_id=subset['content_sha256'], master_id=master['content_sha256'], rows=audit,
        recommendation_eligible=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--source-uri', required=True)
    parser.add_argument('--as-of', required=True)
    parser.add_argument('--audit', type=Path, required=True)
    parser.add_argument('--references', type=Path, required=True)
    parser.add_argument('--destination', type=Path, required=True)
    parser.add_argument('--captures', type=Path)
    parser.add_argument('--master', type=Path, help='Append to this prior immutable registry')
    args = parser.parse_args()
    rows = candidates(json.loads(args.audit.read_text()), json.loads(args.references.read_text()))
    subset = select_archive(args.archive, rows, source_uri=args.source_uri, as_of=args.as_of)
    args.destination.mkdir(parents=True, exist_ok=False)
    for name, value in [('candidates', rows), ('subset', subset), ('query-plan', query_plan(subset))]:
        (args.destination / (name + '.json')).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    if args.captures:
        master, audit = current_registry(subset, rows, args.captures, evaluated_on=args.as_of,
            master=json.loads(args.master.read_text()) if args.master else None)
        write(master, args.destination / 'registry')
        (args.destination / 'issuer-audit.json').write_text(json.dumps(audit, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
