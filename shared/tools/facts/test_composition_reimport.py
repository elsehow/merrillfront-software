from datetime import date
import json
import pytest
from tools.facts.compositions import Store
from tools.facts.composition_reimport import reimport


def source(tmp_path):
    catalog=dict(schema_version=1,sources={'VT':dict(provider='vanguard',page='https://example.invalid/page',
        url='https://example.invalid/holdings',min_published_weight=1,max_turnover=.9)},
        policy=dict(max_checked_age_days=7,retry_after_days=1,max_holdings_age_days={'vanguard':40}))
    store=Store(tmp_path/'original',catalog)
    raw=json.dumps({'latestEffectiveDate':'2026-10-01','2026-10-01':{'equity':[
        dict(holdingName='Invented stock',ticker='INV',cusip='123456101',percentOfFunds=100)]}}).encode()
    store.ingest('VT',raw,date(2026,10,2))
    return store,store.freeze(['VT'],date(2026,10,2))


def test_reimport_preserves_source_check_date_and_original_bytes(tmp_path):
    store,bundle=source(tmp_path)
    before={p:p.read_bytes() for p in store.root.rglob('*') if p.is_file()}
    new=reimport(bundle,store.root/'raw',tmp_path/'new',today=date(2026,10,3))
    assert new['checks']==bundle['checks']=={'VT':'2026-10-02'}
    assert all(p.read_bytes()==raw for p,raw in before.items())
    with pytest.raises(FileExistsError):reimport(bundle,store.root/'raw',tmp_path/'new',today=date(2026,10,3))
    with pytest.raises(ValueError,match='refresh check was 18 days'):
        reimport(bundle,store.root/'raw',tmp_path/'stale',today=date(2026,10,20))


def test_changed_bytes_cannot_be_reissued_as_new_evidence(tmp_path):
    store,bundle=source(tmp_path)
    raw=next((store.root/'raw').glob('*.raw'));raw.write_bytes(b'changed')
    with pytest.raises(ValueError,match='Changed retained raw'):
        reimport(bundle,store.root/'raw',tmp_path/'new',today=date(2026,10,3))
