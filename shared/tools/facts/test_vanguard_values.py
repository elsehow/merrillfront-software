"""Invented investor export values and non-stock disclosure."""
import json
import pytest
from tools.facts.exposures import parse


def payload(value='$1,234'):
    return dict(holdingDetails=dict(asOfDate='09/30/2026',equityHoldings=[
        dict(securityLongDescription='Invented stock',marketValuePercentage='90%',marketValueBaseCurrency=value),
        dict(securityLongDescription='Invented small stock',marketValuePercentage='0.00%',marketValueBaseCurrency='$0'),
        dict(securityLongDescription='Invented missing stock',marketValuePercentage='')],
        derivativeHoldings=[dict(marketValuePercentage='0.00%')],
        shortTermReservesHoldings=[dict(marketValuePercentage='10%')] ))


def test_reported_values_keep_display_precision_missing_and_zero():
    result=parse('vanguard',json.dumps(payload()).encode())
    rows=result['reported_stock_values']['rows']
    assert [r['market_value_decimal'] for r in rows]==['1234','0',None]
    assert rows[0]['reported_value_display']==dict(source_field='marketValueBaseCurrency',source_text='$1,234',quantum='1')
    assert result['coverage']['unweighted_equity_rows']==1
    assert result['coverage']['reported_categories']['derivatives']==dict(rows=1,reported_weight='0',unweighted_rows=0)
    assert result['coverage']['reported_categories']['short_term_reserves']['reported_weight']=='0.1'
    assert parse('vanguard',json.dumps(payload('$1,234.50')).encode())['reported_stock_values']['rows'][0]['reported_value_display']['quantum']=='0.01'


@pytest.mark.parametrize('value',['$1,23','$NaN','-$1',1234,'$1000000000000001','1234'])
def test_invalid_display_values_rejected(value):
    with pytest.raises(ValueError):parse('vanguard',json.dumps(payload(value)).encode())


def test_conflicting_fields_rejected():
    data=payload();data['holdingDetails']['equityHoldings'][0]['marketValue']=999
    with pytest.raises(ValueError,match='Conflicting'):parse('vanguard',json.dumps(data).encode())
