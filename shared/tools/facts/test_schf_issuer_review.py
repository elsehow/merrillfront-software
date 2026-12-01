"""Invented observations only; the report must keep current/history separate."""
import hashlib
import pytest
from tools.comparison.contract import digest
from tools.facts.schf_issuer_review import nonstock_rows, review_rows
from tools.facts.security_master import create, revise


def test_current_issuer_does_not_resolve_older_source_or_conflicting_identifier(tmp_path):
    evidence = dict(authority='test', source_uri='https://example.invalid/issuer', source_sha256='a'*64,
        observed_on='2026-10-28', valid_until='2026-10-29', rationale='Invented same-day facts')
    base = dict(subject='security:invented', evidence=digest(evidence), **{'from':'2026-10-28','to':'2026-10-29'})
    master = revise(create({'test':dict(claims=['identifier','security_company'],usage_basis='Invented test')}),
        entities={'security:invented':dict(kind='security',name='Invented security',instrument='ordinary'),
                  'company:invented':dict(kind='company',name='Invented issuer')}, evidence=[evidence], assertions=[
        dict(base,kind='identifier',namespace='figi',value='BBG000000001'),
        dict(base,kind='security_company',object='company:invented',relationship='issuer')])
    row = dict(name='Invented security',ticker='INV',weight_decimal='1')
    def run(row):
        key = digest(row)
        bundle = dict(snapshots={'SCHF':dict(fund=dict(as_of='2026-10-26',rows=[row]))})
        return review_rows(bundle,[dict(row_id=key,status='exact_figi_link')],
            {key:dict(figi='BBG000000001',exchange='INVENTED')},master,[],
            evaluated_on='2026-10-28',evidence_root=tmp_path)[0]
    result = run(row)
    assert result['status'] == 'current_issuer_resolved'
    assert result['historical_applicability_verified'] is False
    assert result['source_date_resolution']['status'] == 'unresolved'
    assert run(dict(row,cusip='999999999'))['status'] == 'current_issuer_unresolved'


def test_zero_weight_nonstock_and_missing_sector_are_preserved():
    raw = (b'As-Of-Date,Symbol,Name,Percent of Assets,Country,Sector\n'
           b'2026-10-26,INV,Invented stock,100,US,Industrials\n'
           b'2026-10-26,FUT,Invented future,0,US,\n')
    ids = {'row':dict(raw_sha256=hashlib.sha256(raw).hexdigest())}
    assert nonstock_rows(raw,ids,'2026-10-26')[0]['Name'] == 'Invented future'
    with pytest.raises(ValueError,match='original retained'):
        nonstock_rows(raw+b'\n',ids,'2026-10-26')
