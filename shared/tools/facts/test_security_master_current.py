"""Invented exact-identifier agreement; historical candidates are not proof."""
from copy import deepcopy
import hashlib
import json
import pytest
from tools.comparison.contract import seal
from tools.facts.security_master import Resolver
from tools.facts.security_master_current import current_registry

DAY='2026-10-29';ISIN='ZZ0000000017';LEI='00000000000000000191'


def fixture(tmp_path, *, change=None):
    subset=seal(dict(kind='gleif_isin_issuer_subset',as_of=DAY,
        source_uri='https://mapping.gleif.org/api/v2/isin-lei/invented/download',source_sha256='1'*64,
        rows={ISIN:[dict(lei=LEI,line=2)]}))
    candidates=[dict(row_id='row',metadata=dict(cusip='000000001',sedol='0000001'),candidate_isins=[ISIN])]
    queries=[dict(idType=t,idValue=v) for t,v in [('ID_CUSIP','000000001'),('ID_SEDOL','0000001'),('ID_ISIN',ISIN)]]
    answers=[]
    for i in range(3):
        row=dict(figi='BBG000000002' if change=='figi' and i==0 else 'BBG000000001',
                 shareClassFIGI='BBG000000010',marketSector='Equity',name='Invented company',ticker='X',
                 securityType='Depositary Receipt' if change=='adr' else 'Common Stock',securityType2='Common Stock')
        answers.append(dict(data=[row]))
    request=json.dumps(queries).encode();response=json.dumps(answers).encode()
    (tmp_path/'0000.request.json').write_bytes(request);(tmp_path/'0000.response.json').write_bytes(response)
    (tmp_path/'0000.receipt.json').write_text(json.dumps(dict(endpoint='https://api.openfigi.com/v3/mapping',
        status=200,failure=None,observed_at=('2026-10-28' if change=='date' else DAY)+'T00:00:00+00:00',
        request_sha256=hashlib.sha256(request).hexdigest(),response_sha256=hashlib.sha256(response).hexdigest())))
    return subset,candidates


def test_every_identifier_resolves_currently_but_never_backdates(tmp_path):
    subset,rows=fixture(tmp_path)
    master,audit=current_registry(subset,rows,tmp_path,evaluated_on=DAY)
    for row in [rows[0]['metadata'],dict(isin=ISIN)]:
        assert Resolver(master,as_of=DAY,evaluated_on=DAY).resolve('direct',row)['company_id']=='company:lei:'+LEI
        assert Resolver(master,as_of='2026-09-30',evaluated_on=DAY).resolve('direct',row)['status']=='unresolved'
    assert current_registry(subset,rows,tmp_path,evaluated_on=DAY,master=master)[0]==master
    assert not audit['recommendation_eligible']


@pytest.mark.parametrize('change',['figi','date','adr'])
def test_conflicting_identifier_stale_capture_and_adr_do_not_admit(tmp_path,change):
    subset,rows=fixture(tmp_path,change=change)
    master,audit=current_registry(subset,rows,tmp_path,evaluated_on=DAY)
    assert not master['assertions'] and audit['rows'][0]['status']=='unresolved'


def test_source_identifier_and_issuer_conflicts_remain_explicit(tmp_path):
    subset,rows=fixture(tmp_path)
    bad=deepcopy(subset);bad['rows'][ISIN].append(dict(lei='00000000000000000288',line=3))
    assert not current_registry(seal(bad),rows,tmp_path,evaluated_on=DAY)[0]['assertions']
    rows[0]['candidate_isins'].append('ZZ0000000025')
    assert not current_registry(subset,rows,tmp_path,evaluated_on=DAY)[0]['assertions']
    rows[0]['candidate_isins']=[ISIN];rows[0]['metadata']['figi']='BBG000000099'
    assert current_registry(subset,rows,tmp_path,evaluated_on=DAY)[1]['rows'][0]['status']=='unsupported_source_identifiers'
    with pytest.raises(ValueError,match='same-day'):
        current_registry(subset,rows,tmp_path,evaluated_on='2026-10-30')


def test_authorities_are_extended_explicitly_without_changing_prior_facts(tmp_path):
    from tools.facts.security_master import create
    subset,rows=fixture(tmp_path)
    old=create({'invented_prior':dict(claims=['identifier'],usage_basis='Invented prior reviewed facts')})
    original=deepcopy(old)
    master,_=current_registry(subset,rows,tmp_path,evaluated_on=DAY,master=old)
    assert old==original and master['authorities']['invented_prior']==old['authorities']['invented_prior']
    assert master['authorities']['openfigi_current_identifiers']['claims']==['identifier']
    master['authorities']['openfigi_current_identifiers']['claims'].append('security_company')
    with pytest.raises(ValueError,match='authority policy'):
        current_registry(subset,rows,tmp_path,evaluated_on=DAY,master=seal(master))


def test_query_candidates_require_both_identifiers_and_never_send_account_fields(tmp_path):
    from tools.facts.security_master_current import candidates,query_plan
    subset,_=fixture(tmp_path)
    source=[dict(cusip='000000001',sedol='0000001',name='Invented stock',balance='1000')]
    refs=[dict(cusip='000000001',sedol='0000001',isin=ISIN)]
    rows=candidates(source,refs)
    assert 'balance' not in rows[0]['metadata']
    plan=query_plan(rows,subset)
    assert len(plan['queries'])==3
    assert all(set(q['request'])=={'idType','idValue'} for q in plan['queries'])
    assert candidates(source,[dict(refs[0],sedol='0000002')])[0]['candidate_isins']==[]
    ambiguous=candidates(source,[*refs,dict(refs[0],isin='ZZ0000000025')])
    assert query_plan(ambiguous,subset)['queries']==[]
