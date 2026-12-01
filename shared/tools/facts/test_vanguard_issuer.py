"""Invented dated-reference assertions and adversarial date/type checks."""
from copy import deepcopy
import pytest
from tools.comparison.contract import seal
from tools.facts.security_master import Resolver
from tools.facts.vanguard_issuer import dated_registry

ISIN='ZZ0000000017'
LEI='00000000000000000191'
URI='https://investor.vanguard.com/irr/funds/profile/0000-AdditionalFundData'


def inputs():
    bridge=seal(dict(kind='vanguard_dated_export_bridge',schema_version=1,as_of='2026-09-30',
        supplement_sha256='1'*64,rows=[dict(primary_index=0,status='corroborated',security_type='EQ.STOCK',
            supplement_identifiers=dict(isin=ISIN,sedol='0000001'))]))
    subset=seal(dict(kind='gleif_isin_issuer_subset',schema_version=1,as_of='2026-09-30',
        source_uri='https://mapping.gleif.org/api/v2/isin-lei/invented/download',source_sha256='2'*64,
        rows={ISIN:[dict(lei=LEI,line=2)]}))
    return bridge,subset


def run(bridge,subset,**kwargs):
    return dated_registry(bridge,[subset],source_uri=URI,observed_on='2026-10-28',valid_until='2026-10-30',**kwargs)


def test_historical_applicability_is_distinct_from_evidence_observation():
    b,s=inputs(); master,audit=run(b,s)
    row=dict(isin=ISIN,sedol='0000001')
    assert Resolver(master,as_of='2026-09-30',evaluated_on='2026-10-29').resolve('vanguard',row)['status']=='resolved'
    for as_of,evaluated in [('2026-09-29','2026-10-29'),('2026-10-01','2026-10-29'),('2026-09-30','2026-10-27'),('2026-09-30','2026-10-30')]:
        assert Resolver(master,as_of=as_of,evaluated_on=evaluated).resolve('vanguard',row)['status']=='unresolved'
    assert run(b,s,master=master)[0]==master
    assert not audit['recommendation_eligible']
    assert Resolver(master,as_of='2026-09-30',evaluated_on='2026-10-29').resolve('vanguard',dict(row,cusip='000000002'))['status']=='unresolved'


@pytest.mark.parametrize('instrument',['EQ.DRCPT','EQ.WRT','EQ.RIGHT','EQ.FSH'])
def test_unsupported_instruments_do_not_gain_issuer_claims(instrument):
    b,s=inputs();b['rows'][0]['security_type']=instrument;b=seal(b)
    master,audit=run(b,s)
    assert not master['assertions'] and audit['rows'][0]['status']=='unsupported_instrument'


def test_changed_mismatched_conflicting_and_missing_evidence():
    b,s=inputs();b['as_of']='2026-09-29'
    with pytest.raises(ValueError,match='bridge'):run(b,s)
    b=seal(b)
    with pytest.raises(ValueError,match='same-date'):run(b,s)
    b,s=inputs();s['rows'][ISIN].append(dict(lei='00000000000000000288',line=3));s=seal(s)
    master,audit=run(b,s)
    assert not master['assertions'] and audit['rows'][0]['status']=='missing_or_conflicting_issuer'
    b,s=inputs();b['rows'][0]['status']='quantity_conflict';b=seal(b)
    assert not run(b,s)[0]['assertions']


def test_explicit_reit_uses_dated_issuer_without_inventing_property_lookthrough():
    from tools.comparison.contract import digest
    from tools.facts.security_master import validate
    b,s=inputs();b['rows'][0]['security_type']='EQ.REIT';b=seal(b)
    master,audit=run(b,s)
    hit=Resolver(master,as_of='2026-09-30',evaluated_on='2026-10-29').resolve('vanguard',dict(isin=ISIN,sedol='0000001'))
    assert hit['status']=='resolved' and hit['company_id']=='company:lei:'+LEI
    assert master['entities'][hit['security_id']]['instrument']=='reit'
    links=[c for c in master['assertions'].values() if c['kind']=='security_company']
    assert len(links)==1 and links[0]['relationship']=='issuer'
    assert run(b,s,master=master)[0]==master
    wrong=dict(links[0],relationship='underlying_company')
    broken=deepcopy(master);broken['assertions'].pop(digest(links[0]));broken['assertions'][digest(wrong)]=wrong
    with pytest.raises(ValueError,match='relationship'):validate(seal(broken))
    assert Resolver(master,as_of='2026-10-01',evaluated_on='2026-10-29').resolve('vanguard',dict(isin=ISIN))['status']=='unresolved'
