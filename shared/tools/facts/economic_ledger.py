"""Admit explicitly reviewed, dated economic ledgers; no exposure arithmetic.

Raw files and economic interpretations remain separate. Explicit authority
capabilities authorize reviewed facts; hashes alone never establish authority.
Native Rust performs NAV reconciliation, coefficient construction and scoring.
"""
from copy import deepcopy
from datetime import date
import hashlib
from pathlib import Path
import re

from tools.comparison.contract import digest, seal
from tools.facts.security_master import Resolver, validate


def _admit(review, *, authorities, evidence_root, master, today, max_age_days):
    if (seal(review) != review or review.get('kind') != 'economic_ledger_reviews'
            or review.get('schema_version') != 1):
        raise ValueError('Unchanged reviewed economic ledger packet required')
    if type(max_age_days) is not int or max_age_days < 1:
        raise ValueError('Explicit positive economic ledger age limit required')
    validate(master)
    if not isinstance(authorities, dict) or not authorities:
        raise ValueError('Explicit economic evidence authorities required')
    for authority in authorities.values():
        if (not authority.get('usage_basis') or not authority.get('claims')
                or set(authority['claims']) - {'nav', 'company_exposure'}):
            raise ValueError('Invalid economic evidence authority')
    if not review.get('funds') or len(review['funds']) > 10_000:
        raise ValueError('Empty or oversized economic fund packet')
    evidence = review['evidence']
    if not isinstance(evidence, dict) or len(evidence) > 100_000:
        raise ValueError('Invalid economic evidence collection')
    for identity, record in evidence.items():
        if (identity != digest(record) or record.get('authority') not in authorities
                or not record.get('rationale') or not record.get('source_uri','').startswith('https://')):
            raise ValueError('Changed or untrusted economic evidence')
        sha = record['source_sha256']
        if not isinstance(sha,str) or not re.fullmatch('[0-9a-f]{64}',sha):
            raise ValueError('Invalid economic source hash')
        if hashlib.sha256((Path(evidence_root)/(sha+'.raw')).read_bytes()).hexdigest() != sha:
            raise ValueError('Changed retained economic evidence bytes')
        if not date.fromisoformat(record['observed_on']) <= today < date.fromisoformat(record['valid_until']):
            raise ValueError('Expired or future economic evidence')
    ledgers, resolutions = {}, {}
    for symbol, fund in review['funds'].items():
        if not re.fullmatch('[A-Za-z0-9_.-]+',symbol) or not re.fullmatch('[A-Z]{3}',fund['currency']):
            raise ValueError('Invalid economic fund symbol or currency')
        day = date.fromisoformat(fund['as_of'])
        if not 0 <= (today-day).days <= max_age_days:
            raise ValueError('Stale or future economic fund date')
        ledger = fund['ledger']
        def authorized(identity, capability):
            record = evidence.get(identity)
            if (record is None or capability not in authorities[record['authority']]['claims']
                    or not date.fromisoformat(record['from']) <= day < date.fromisoformat(record['to'])):
                raise ValueError('Economic evidence lacks dated '+capability+' authority')
            return record
        source = authorized(fund['source_evidence'], 'nav')
        if date.fromisoformat(source['observed_on']) < day:
            raise ValueError('Holdings source observed before its valuation date')
        if source['source_sha256'] != ledger['source_id']:
            raise ValueError('Economic ledger source differs from evidence')
        rows = ledger['rows']
        if not 0 < len(rows) == ledger['source_rows'] <= 100_000:
            raise ValueError('Incomplete economic source rows')
        row_ids = {row['row_id'] for row in rows}
        if len(row_ids) != len(rows) or set(fund['identities']) != row_ids:
            raise ValueError('Economic row identity inventory differs')
        resolver = Resolver(master,as_of=fund['as_of'],evaluated_on=today.isoformat())
        resolved = []
        for row in rows:
            authorized(row['evidence_id'],'nav')
            exposure = row['exposure']; kind = exposure['kind']
            if kind == 'stock':
                expected = {exposure['company']}
            elif kind == 'derivative':
                authorized(row['evidence_id'],'company_exposure')
                if exposure.get('company_exposure') is None:
                    raise ValueError('Unquantified derivative company exposure')
                expected = set(exposure['company_exposure'])
            elif kind in ('cash','financing','receivable'):
                expected = set()
            else:
                raise ValueError('Unsupported economic row kind')
            identities = fund['identities'][row['row_id']]
            if set(identities) != expected:
                raise ValueError('Economic company identities differ from exposures')
            for company, identity in identities.items():
                hit = resolver.resolve(identity['provider'],identity['metadata'])
                if hit['status'] != 'resolved' or hit['company_id'] != company:
                    raise ValueError('Economic company lacks dated issuer evidence')
                resolved.append(dict(row_id=row['row_id'],resolution=hit))
        ledgers[symbol] = deepcopy(ledger)
        resolutions[symbol] = resolved
    return ledgers, seal(dict(kind='economic_ledger_admission',review_id=review['content_sha256'],
        authorities_id=digest(authorities),security_master_id=master['content_sha256'],evaluated_on=today.isoformat(),
        implementation_id=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        max_age_days=max_age_days,resolutions=resolutions,arithmetic_validated=False,
        evidence_root=str(Path(evidence_root).resolve()),
        retained_source_hashes=sorted({record['source_sha256'] for record in evidence.values()})))


def admit(review, *, authorities, evidence_root, master, today, max_age_days):
    try:
        return _admit(review, authorities=authorities, evidence_root=evidence_root,
            master=master, today=today, max_age_days=max_age_days)
    except (KeyError, TypeError, AttributeError) as error:
        raise ValueError('Malformed reviewed economic ledger packet') from error


def verify_retained(admission):
    if seal(admission) != admission or admission.get('kind') != 'economic_ledger_admission':
        raise ValueError('Changed economic admission')
    if admission.get('implementation_id') != hashlib.sha256(Path(__file__).read_bytes()).hexdigest():
        raise ValueError('Economic admission software changed; regenerate the proposal')
    for sha in admission['retained_source_hashes']:
        if not isinstance(sha,str) or not re.fullmatch('[0-9a-f]{64}',sha):
            raise ValueError('Invalid economic evidence digest')
        if hashlib.sha256((Path(admission['evidence_root'])/(sha+'.raw')).read_bytes()).hexdigest()!=sha:
            raise ValueError('Changed retained economic evidence bytes')
