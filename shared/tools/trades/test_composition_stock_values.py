"""Invented provider values, including blank percentage and zero-value rows."""
from datetime import date
import json
import pytest
from tools.demo.security_identity import reference
from tools.facts.compositions import Store
from tools.facts.security_master import create,revise
from tools.trades.composition import prepare


def fixture(tmp_path, *, missing_value=False, investor=False):
    source=dict(provider='vanguard',page='https://example.invalid/page',url='https://example.invalid/file',
        min_published_weight=.9,max_turnover=.9)
    store=Store(tmp_path/'store',dict(schema_version=1,sources={'VT':source},
        policy=dict(max_checked_age_days=7,retry_after_days=1,max_holdings_age_days={'vanguard':40})))
    rows=[dict(holdingName='Invented Cedar',cusip='123456101',percentOfFunds=98,marketValue=980),
          dict(holdingName='Invented Elm',cusip='654321101',percentOfFunds='',marketValue=None if missing_value else 20),
          dict(holdingName='Invented zero position',percentOfFunds=0,marketValue=0)]
    payload={'latestEffectiveDate':'2026-10-28','2026-10-28':{'equity':rows}}
    if investor:
        payload=dict(holdingDetails=dict(asOfDate='10/28/2026',equityHoldings=[
            dict(securityLongDescription=r['holdingName'],cusip=r.get('cusip',''),
                 marketValuePercentage=r['percentOfFunds'],
                 marketValueBaseCurrency=None if r['marketValue'] is None else '$'+str(r['marketValue'])) for r in rows],
            derivativeHoldings=[dict(marketValuePercentage='0%')]))
    store.ingest('VT',json.dumps(payload).encode(),date(2026,10,28))
    bundle=store.freeze(['VT'],date(2026,10,28))
    authorities,records,_=reference()
    return bundle,revise(create(authorities),**records)


def test_target_transport_retains_all_values_without_filling_actual_weights(tmp_path):
    bundle,master=fixture(tmp_path)
    def run(basis):
        return prepare(bundle,[dict(symbol='USD',asset_class='Cash',value_usd='100')],[],
            dict(equity='1',bond='0',reit='0',cash='0'),today=date(2026,10,28),
            target_basis=basis,identity_basis='security_master_v1',security_master=master)
    old=run('published_stock_only_v1');new=run('reported_stock_market_values_v1')
    assert old['request']['book']==new['request']['book']
    assert old['request']['book']['fund_coverage']['VT']['unweighted_equity_rows']==1
    assert 'target_stock_values' not in old['request']
    values=new['request']['target_stock_values']
    assert values['source_rows']==3
    assert [r['market_value'] for r in values['rows']]==['980','20','0']
    assert [r['company'] for r in values['rows']]==['company:cedar','company:elm',None]
    assert len(new['target_value_resolution'])==3


def test_absent_market_value_stays_missing_and_registry_is_required(tmp_path):
    bundle,master=fixture(tmp_path,missing_value=True)
    args=dict(bundle=bundle,holdings=[],direct_rows=[],allocation=dict(equity='1',bond='0',reit='0',cash='0'),
        today=date(2026,10,28),target_basis='reported_stock_market_values_v1')
    with pytest.raises(ValueError,match='dated issuer'):
        prepare(**args, identity_basis='provider_and_estimated_v1')
    packet=prepare(**args,identity_basis='security_master_v1',security_master=master)
    assert packet['request']['target_stock_values']['rows'][1]['market_value'] is None


def test_investor_precision_is_retained_in_bound_target_evidence(tmp_path):
    bundle,master=fixture(tmp_path,investor=True)
    packet=prepare(bundle,[],[],dict(equity='1',bond='0',reit='0',cash='0'),
        today=date(2026,10,28),target_basis='reported_stock_market_values_v1',
        identity_basis='security_master_v1',security_master=master)
    assert packet['target_value_resolution'][0]['reported_value_display']['quantum']=='1'
    assert packet['target_value_resolution'][2]['reported_value_display']['source_text']=='$0'
    assert packet['request']['book']['fund_coverage']['VT']['reported_categories']['derivatives']['rows']==1
