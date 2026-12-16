"""Invented exports only."""
import hashlib
import json
import pytest
from tools.comparison.contract import seal
from tools.facts import native_readers
from tools.facts.vanguard_bridge import compare


def pair():
    return ({'latestEffectiveDate': '2026-09-30', '2026-09-30': {'equity': [
        dict(holdingName='Invented', cusip='123456789', sedol='1234567', marketValue=1234.49, quantity=10)]}},
        {'holdingDetails': {'asOfDate': '09/30/2026', 'equityHoldings': [
            dict(cusip='123456789', sedol='1234567', isin='XX1234567890', securityType='EQ.STOCK',
                 marketValueBaseCurrency='$1,234', shareQuantity='10')]}})


def run(a, b):
    x, y = json.dumps(a).encode(), json.dumps(b).encode()
    return compare(x, y, primary_sha256=hashlib.sha256(x).hexdigest(), supplement_sha256=hashlib.sha256(y).hexdigest())


def test_precision_and_missing_values():
    a, b = pair()
    assert run(a, b)['counts'] == {'corroborated': 1}
    assert run(a, b)['rows'][0]['reported_value']['display_quantum'] == '1'
    a['2026-09-30']['equity'][0]['marketValue'] = None
    b['holdingDetails']['equityHoldings'][0]['marketValueBaseCurrency'] = '$0'
    row = run(a, b)['rows'][0]
    assert row['primary_value_missing'] and row['reported_value']['value'] == '0'
    b['holdingDetails']['equityHoldings'][0]['marketValueBaseCurrency'] = ''
    assert run(a, b)['rows'][0]['reported_value'] is None


def test_native_replay_preserves_v1_receipt_and_source_hashes(tmp_path):
    a, b = pair()
    receipt = run(a, b)
    assert receipt == seal(receipt)
    assert receipt['content_sha256'] == '207b113deca492fb2502d0e7fa8d5f9ab8450088e863ce3e76a09a4f050ba157'
    primary, supplement = tmp_path / 'primary.json', tmp_path / 'supplement.json'
    primary.write_bytes(json.dumps(a).encode())
    supplement.write_bytes(json.dumps(b).encode())
    assert native_readers.read('reference', 'vanguard-bridge', primary, supplement,
        receipt['primary_sha256'], receipt['supplement_sha256'], required=True) == receipt


@pytest.mark.parametrize('field,value,status', [
    ('sedol', '7654321', 'missing_or_ambiguous_identifiers'),
    ('marketValueBaseCurrency', '$1,235', 'market_value_conflict'),
    ('shareQuantity', '11', 'quantity_conflict')])
def test_conflicts(field, value, status):
    a, b = pair(); b['holdingDetails']['equityHoldings'][0][field] = value
    assert run(a, b)['rows'][0]['status'] == status


def test_duplicates_dates_hashes():
    a, b = pair(); a['2026-09-30']['equity'] *= 2
    assert run(a, b)['counts'] == {'duplicate_primary_identity': 2}
    a, b = pair(); b['holdingDetails']['equityHoldings'] *= 2
    assert run(a, b)['counts'] == {'missing_or_ambiguous_identifiers': 1}
    b['holdingDetails']['asOfDate'] = '10/01/2026'
    with pytest.raises(ValueError, match='dates differ'): run(a, b)
    with pytest.raises(ValueError, match='hash mismatch'):
        compare(b'{}', b'{}', primary_sha256='0'*64, supplement_sha256='0'*64)


@pytest.mark.parametrize('value', ['$NaN', '$-1', '$1,23', '0', 0, '$1e3', '$1000000000000001'])
def test_bad_dollars(value):
    a, b = pair()
    b['holdingDetails']['equityHoldings'][0]['marketValueBaseCurrency'] = value
    with pytest.raises(ValueError, match='dollar value'):
        run(a, b)


def test_quantity_comparison_respects_display_precision():
    a, b = pair()
    a['2026-09-30']['equity'][0]['quantity'] = 10.4
    assert run(a, b)['counts'] == {'corroborated': 1}
    b['holdingDetails']['equityHoldings'][0]['shareQuantity'] = '10.0'
    assert run(a, b)['counts'] == {'quantity_conflict': 1}


def test_comparison_respects_exact_half_display_unit_and_exponent():
    a, b = pair()
    primary = a['2026-09-30']['equity'][0]
    supplement = b['holdingDetails']['equityHoldings'][0]
    primary.update(marketValue='1234.5', quantity='9.5e-8')
    supplement['shareQuantity'] = '1.0E-7'
    receipt = run(a, b)
    assert receipt['counts'] == {'corroborated': 1}
    assert receipt['rows'][0]['quantity_display_quantum'] == '1E-8'
    primary['quantity'] = '0.00000009499999999999999999999999999'
    assert run(a, b)['counts'] == {'quantity_conflict': 1}


def test_every_supplied_identifier_must_match_and_unused_rows_are_retained():
    a, b = pair()
    original = a['2026-09-30']['equity'][0]
    supplement = b['holdingDetails']['equityHoldings'][0]
    b['holdingDetails']['equityHoldings'].append(dict(supplement, cusip='987654321', isin='XX0987654321'))
    assert run(a, b)['unused_supplement_indices'] == [1]
    original['isin'] = 'XX0987654321'
    receipt = run(a, b)
    assert receipt['unused_supplement_indices'] == [0, 1]
    assert receipt['rows'][0]['identifiers'] == {'cusip': '123456789', 'sedol': '1234567', 'isin': 'XX0987654321'}
    assert receipt['rows'][0]['status'] == 'missing_or_ambiguous_identifiers'
    original['isin'] = ' XX0987654321'
    with pytest.raises(ValueError, match='unmodified text'):
        run(a, b)
