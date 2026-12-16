"""Invented provider exports; corroboration is not issuer admission."""
import csv
import io
import pytest
from tools.comparison.contract import seal
from tools.facts.ishares_evidence import bridge, inventory, read

HEADER = ['Ticker','Name','Asset Class','Location','Exchange','Currency',
          'Market Value','Notional Value','Quantity','Price','FX Rate','Weight (%)']
ROW = ['CEDAR','Invented Cedar','Equity','United States','Invented Exchange','USD',
       '100.00','100','10','10','1','100']


def export(rows=None, ids=False, day='Oct 26, 2026', name='iShares Invented Fund'):
    data=io.StringIO();w=csv.writer(data)
    w.writerow([name]);w.writerow(['Fund Holdings as of',day])
    w.writerow(HEADER+(['CUSIP','ISIN','SEDOL'] if ids else []))
    w.writerows(rows if rows is not None else [ROW+(['123456101','',''] if ids else [])])
    return data.getvalue().encode()


def test_same_date_full_observation_adds_only_provider_claims():
    result=bridge(export(),export(ids=True))
    assert result['rows'][0]['identifiers']=={'CUSIP':'123456101'}
    assert result['statuses']=={'corroborated_provider_identifiers':1}
    assert not result['verified_issuer_relationships'] and not result['recommendation_eligible']
    assert bridge(export(),export(ids=True))==result


@pytest.mark.parametrize('field',range(11))
def test_ticker_or_name_alone_cannot_transfer_identifiers(field):
    changed=ROW.copy();changed[field]='OTHER' if field<6 else '11'
    result=bridge(export(),export([changed+['123456101','','']],ids=True))
    assert result['rows'][0]['status']=='no_exact_observation'
    assert result['rows'][0]['identifiers']=={}


def test_ambiguous_conflicting_missing_and_cross_date_evidence():
    hit=ROW+['123456101','','']
    assert bridge(export(),export([hit,hit],ids=True))['rows'][0]['status']=='ambiguous_observation'
    assert bridge(export([ROW,ROW]),export(ids=True))['rows'][0]['status']=='ambiguous_observation'
    conflicting=ROW+['654321101','','']
    result=bridge(export(ids=True),export([conflicting],ids=True))
    assert result['rows'][0]['status']=='identifier_conflict'
    assert result['rows'][0]['identifiers']=={}
    assert bridge(export(),export())['rows'][0]['status']=='identifiers_absent'
    for args in [dict(day='Oct 27, 2026'),dict(name='iShares Other Fund')]:
        with pytest.raises(ValueError):bridge(export(),export(ids=True,**args))


def test_zero_value_future_is_retained_and_nonfinite_numbers_rejected():
    future=['FUT','Invented Index Future','Futures','United States','Exchange','USD',
            '0','250','1','5','1','0']
    data=inventory(export([ROW,future]),evaluated_on='2026-11-10')
    assert data['age_days']==15
    assert data['categories']=={'Equity':1,'Futures':1}
    assert data['rows'][1]['notional_value_usd']=='250'
    for bad in ['NaN','Infinity','--','100000000000000001']:
        invalid=ROW.copy();invalid[6]=bad
        with pytest.raises(ValueError):read(export([invalid]))
    with pytest.raises(ValueError):inventory(export(),evaluated_on='2026-10-01')


def test_native_inventory_replays_existing_receipt_with_unicode_fields():
    stock = ROW.copy()
    stock[1] = 'Invented Cèdre \U0001f332 \x7f'
    future = ['FUT', 'Invented Index Future', 'Futures', 'United States', 'Exchange', 'USD',
              '0', '250', '1', '5', '1', '0']
    raw = export([stock, future])
    result = inventory(raw, evaluated_on='2026-11-10')
    assert result == seal(result)
    assert result['source_id'] == read(raw)['content_sha256']
    assert result['source_id'] == 'e10a357dfc3c17fa6168831af1039827c0eb9f52cfbb0a01348aeff37496f184'
    assert result['content_sha256'] == 'cb753057746582cf15b5234e5a09dee2b8dbe39d04babadf7a892108dc194d6e'
    stock[5] = 'CAD'
    with pytest.raises(ValueError, match='USD reporting currency required'):
        inventory(export([stock]), evaluated_on='2026-11-10')


def test_bridge_compares_exact_values_across_display_formats():
    original = ROW.copy()
    original[6:11] = ['+1,000.00', '1.000e3', '.1', '-0.000', '0.12345678901234567890123456789012345']
    enriched = ROW.copy()
    enriched[6:11] = ['1000', '1000.000', '1e-1', '-0E+4', '0.123456789012345678901234567890123450']
    result = bridge(export([original]), export([enriched + ['123456101', '', '']], ids=True))
    assert result['rows'][0]['identifiers'] == {'CUSIP': '123456101'}
    assert read(export([original]))['rows'][0]['fields']['FX Rate'] == original[10]
    enriched[10] = '0.12345678901234567890123456789012346'
    result = bridge(export([original]), export([enriched + ['123456101', '', '']], ids=True))
    assert result['rows'][0]['status'] == 'no_exact_observation'


def test_regional_column_aliases_and_dates_preserve_original_hash():
    import hashlib
    raw = export(ids=True).replace(b'Ticker,Name', b'Issuer Ticker,Name').replace(
        b'Quantity,Price', b'Nominal,Price').replace(b'Oct 26, 2026', b'26-Oct-2026')
    result = bridge(export(), raw)
    assert result['rows'][0]['status'] == 'corroborated_provider_identifiers'
    assert result['enriched_sha256'] == hashlib.sha256(raw).hexdigest()


def test_spreadsheet_to_csv_bridge_and_entity_rejection():
    from xml.sax.saxutils import escape
    table = [['10/26/2026'], ['iShares Invented Fund'],
             ['Fund Holdings as of', 'Oct 26, 2026'], HEADER, ROW]
    body = ''.join('<ss:Row>'+''.join('<ss:Cell><ss:Data ss:Type="String">'+
                    escape(value)+'</ss:Data></ss:Cell>' for value in row)+
                    '</ss:Row>' for row in table)
    raw = ('<ss:Workbook xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet">'
           '<ss:Worksheet ss:Name="Holdings"><ss:Table>'+body+
           '</ss:Table></ss:Worksheet></ss:Workbook>').encode()
    assert bridge(raw, export(ids=True))['rows'][0]['identifiers'] == {'CUSIP':'123456101'}
    with pytest.raises(ValueError):read(b'<!DOCTYPE x>'+raw)


def test_regional_xml_with_repeated_bom_preserves_numbers_and_identifiers():
    from xml.sax.saxutils import escape
    import hashlib
    header = ['Issuer Ticker' if h == 'Ticker' else 'Nominal' if h == 'Quantity' else h
              for h in HEADER] + ['CUSIP']
    values = ROW.copy()
    exact = '0.12345678901234567890123456789012345'
    values[HEADER.index('FX Rate')] = exact
    table = [['09-Nov-2026'], ['iShares Invented Fund'],
             ['Fund Holdings as of', '09-Nov-2026'], header, values + ['123456101']]
    body = ''.join('<ss:Row>'+''.join('<ss:Cell><ss:Data ss:Type="'+
                    ('Number' if value == exact else 'String')+'">'+
                    escape(value)+'</ss:Data></ss:Cell>' for value in row)+
                    '</ss:Row>' for row in table)
    raw = ('\ufeff\ufeff<?xml version="1.0"?>'
           '<ss:Workbook xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet">'
           '<ss:Worksheet ss:Name="Holdings"><ss:Table>'+body+
           '</ss:Table></ss:Worksheet></ss:Workbook>').encode()
    result = read(raw)
    assert result['as_of'] == '2026-11-09'
    assert result['rows'][0]['fields']['Quantity'] == '10'
    assert result['rows'][0]['fields']['Market Value'] == '100'
    assert result['rows'][0]['fields']['FX Rate'] == exact
    assert result['rows'][0]['identifiers'] == {'CUSIP': '123456101'}
    assert result['source_sha256'] == hashlib.sha256(raw).hexdigest()
    assert bridge(export([values], day='Nov 09, 2026'),raw)['rows'][0]['status'] == 'corroborated_provider_identifiers'
    numeric_id = raw.replace(b'ss:Type="String">123456101', b'ss:Type="Number">123456101')
    with pytest.raises(ValueError, match='provider identifiers must be text'):
        read(numeric_id)
    with pytest.raises(ValueError):read(b'\xef\xbb\xbf\xef\xbb\xbf<!DOCTYPE x>'+raw)
