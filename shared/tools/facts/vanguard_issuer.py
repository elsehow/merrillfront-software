"""Dated issuer assertions from corroborated Vanguard rows and GLEIF facts.

No name matching, current API backdating, ADR underlying inference, or network.
Callers retain and verify original retrieval receipts and archive bytes. Inputs
are sealed outputs of vanguard_bridge.compare and security_master_gleif.select_archive.
"""
from datetime import date, timedelta
import re

from tools.comparison.contract import digest, seal
from tools.facts.security_master import create, revise, validate

INSTRUMENTS = {'EQ.STOCK': 'ordinary', 'EQ.PREF': 'preferred', 'EQ.REIT': 'reit'}

AUTHORITIES = {
    'vanguard_dated_holdings': dict(claims=['identifier'],
        usage_basis='Exact identifiers in corroborated dated Vanguard holdings exports'),
    'gleif_anna': dict(claims=['security_company'],
        usage_basis='Public dated GLEIF/ANNA ISIN-to-LEI mapping'),
}


def dated_registry(bridge, subsets, *, source_uri, observed_on, valid_until, master=None):
    """Assertions apply only on the holdings date, independent of observation day.

    Evidence freshness is explicitly supplied; replay cannot advance observed_on.
    Ordinary, preferred and explicitly classified REIT securities use issuer relationships.
    """
    if (seal(bridge) != bridge or bridge.get('kind') != 'vanguard_dated_export_bridge'
            or bridge.get('schema_version') != 1):
        raise ValueError('Unchanged dated Vanguard bridge required')
    if not re.fullmatch(r'https://investor\.vanguard\.com/irr/funds/profile/\d+-AdditionalFundData', source_uri):
        raise ValueError('Official Vanguard holdings endpoint required')
    stamp = date.fromisoformat(bridge['as_of'])
    observed, expiry = date.fromisoformat(observed_on), date.fromisoformat(valid_until)
    if not stamp <= observed < expiry:
        raise ValueError('Invalid observation/freshness dates')
    until = (stamp + timedelta(days=1)).isoformat()
    mappings = {}
    archive_hashes = set()
    for subset in subsets:
        if (seal(subset) != subset or subset.get('kind') != 'gleif_isin_issuer_subset'
                or subset.get('schema_version') != 1 or subset['as_of'] != bridge['as_of']):
            raise ValueError('Unchanged same-date GLEIF subsets required')
        archive_hashes.add(subset['source_sha256'])
        for isin, rows in subset['rows'].items():
            mappings.setdefault(isin, set()).update(r['lei'] for r in rows)
    if len(archive_hashes) != 1:
        raise ValueError('Exactly one source archive required')
    if master is None:
        master = create(AUTHORITIES)
    else:
        validate(master)
        if any(master['authorities'].get(k) != v for k, v in AUTHORITIES.items()):
            raise ValueError('Prior registry authority policy differs')
    identifier_evidence = dict(authority='vanguard_dated_holdings', source_uri=source_uri,
        source_sha256=bridge['supplement_sha256'], observed_on=observed_on, valid_until=valid_until,
        rationale='Dated holdings identifiers corroborated by exact supplied identifiers and source precision; bridge '+bridge['content_sha256'])
    issuer_evidence = dict(authority='gleif_anna', source_uri=subsets[0]['source_uri'],
        source_sha256=next(iter(archive_hashes)), observed_on=observed_on, valid_until=valid_until,
        rationale='Same holdings-date ISIN-to-issuer LEI snapshot; no ultimate-parent or depositary underlying inference')
    entities, assertions, audit = {}, [], []
    for row in bridge['rows']:
        ids = row.get('supplement_identifiers', {})
        isin = ids.get('isin')
        leis = mappings.get(isin, set())
        issue = None
        if row['status'] != 'corroborated': issue = 'uncorroborated_source_row'
        elif row.get('security_type') not in INSTRUMENTS: issue = 'unsupported_instrument'
        elif not isin: issue = 'missing_isin'
        elif len(leis) != 1: issue = 'missing_or_conflicting_issuer'
        audit.append(dict(primary_index=row['primary_index'], isin=isin, status=issue or 'dated_issuer_asserted'))
        if issue:
            continue
        lei = next(iter(leis)); security = 'security:isin:'+isin; company = 'company:lei:'+lei
        instrument = INSTRUMENTS[row['security_type']]
        entity = dict(kind='security', name=isin, instrument=instrument)
        if security in entities and entities[security] != entity:
            raise ValueError('Conflicting instrument types')
        entities[security] = entity
        entities[company] = dict(kind='company', name='Issuer LEI '+lei, lei=lei)
        base = dict(subject=security, **{'from': bridge['as_of'], 'to': until})
        assertions.extend(dict(base, kind='identifier', namespace=k, value=v, evidence=digest(identifier_evidence)) for k,v in ids.items())
        assertions.append(dict(base, kind='security_company', object=company, relationship='issuer', evidence=digest(issuer_evidence)))
    master = revise(master, entities=entities, evidence=[identifier_evidence, issuer_evidence], assertions=assertions)
    return master, seal(dict(kind='vanguard_dated_issuer_audit', bridge_id=bridge['content_sha256'],
        master_id=master['content_sha256'], as_of=bridge['as_of'], rows=audit, recommendation_eligible=False))


def main():
    import argparse
    import json
    from pathlib import Path
    from tools.facts.security_master import write
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bridge', type=Path, required=True)
    parser.add_argument('--subset', type=Path, action='append', required=True)
    parser.add_argument('--source-uri', required=True)
    parser.add_argument('--observed-on', required=True)
    parser.add_argument('--valid-until', required=True)
    parser.add_argument('--master', type=Path)
    parser.add_argument('--destination', type=Path, required=True)
    args = parser.parse_args()
    master, audit = dated_registry(json.loads(args.bridge.read_text()),
        [json.loads(p.read_text()) for p in args.subset], source_uri=args.source_uri,
        observed_on=args.observed_on, valid_until=args.valid_until,
        master=json.loads(args.master.read_text()) if args.master else None)
    args.destination.mkdir(parents=True, exist_ok=False)
    path = write(master, args.destination/'registry')
    (args.destination/'audit.json').write_text(json.dumps(audit, indent=2, sort_keys=True)+'\n')
    print(path)


if __name__ == '__main__':
    main()
