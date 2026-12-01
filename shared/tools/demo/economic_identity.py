"""Invented complete ledger and explicit review authority; no public data."""
from datetime import date, timedelta
import hashlib
import json
from pathlib import Path

from tools.comparison.contract import digest, seal


def reference(root, *, as_of='2026-10-28', symbol='SIGNED'):
    day=date.fromisoformat(as_of)
    rows=[dict(row_id='1'*64,nav_value='110',exposure=dict(kind='stock',company='company:cedar')),
          dict(row_id='2'*64,nav_value='-10',exposure=dict(kind='financing')),
          dict(row_id='3'*64,nav_value='0',exposure=dict(kind='derivative',company_exposure={'company:elm':'-20'}))]
    identities={'1'*64:{'company:cedar':dict(provider='invented',metadata=dict(cusip='123456101'))},
                '2'*64:{},'3'*64:{'company:elm':dict(provider='invented',metadata=dict(cusip='654321101'))}}
    raw=json.dumps(dict(symbol=symbol,as_of=as_of,currency='USD',net_assets='100',rows=rows,identities=identities),sort_keys=True).encode()
    sha=hashlib.sha256(raw).hexdigest();root=Path(root);root.mkdir(parents=True,exist_ok=True)
    path=root/(sha+'.raw')
    if path.exists() and path.read_bytes()!=raw:raise ValueError('Invented evidence changed')
    path.write_bytes(raw)
    evidence=dict(authority='invented_economic_reviewer',source_uri='https://example.invalid/economic-ledger',
        source_sha256=sha,observed_on=as_of,valid_until=(day+timedelta(days=7)).isoformat(),
        **{'from':as_of,'to':(day+timedelta(days=1)).isoformat()},
        rationale='Independently invented complete NAV and linear company sensitivity facts')
    eid=digest(evidence)
    ledger=dict(source_id=sha,source_rows=3,net_assets='100',rows=[dict(r,evidence_id=eid) for r in rows])
    review=seal(dict(kind='economic_ledger_reviews',schema_version=1,evidence={eid:evidence},
        funds={symbol:dict(as_of=as_of,currency='USD',source_evidence=eid,ledger=ledger,identities=identities)}))
    authorities={'invented_economic_reviewer':dict(claims=['nav','company_exposure'],usage_basis='Invented development facts only')}
    return review,authorities
