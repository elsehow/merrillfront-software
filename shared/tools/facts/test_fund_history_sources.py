"""Independent issuer payouts must not disappear behind an adjusted-close feed."""
from copy import deepcopy
from datetime import datetime, timezone
import struct
import pytest

from fund_history_sources import (issuer_distribution_prices, issuer_etf_market_prices, issuer_reinvested_months,
                                 msci_month_end_levels, provider_daily_prices)


def monthly_index_fixture():
    request = dict(index_codes='664204', index_variant='GRTR', currency_symbol='USD',
                   data_frequency='END_OF_MONTH', start_date='19970101', end_date='20010228')
    payload = dict(msci_index_code='664204', index_variant_type='GRTR', ISO_currency_symbol='USD',
                   indexes={'INDEX_LEVELS': [dict(calc_date=20001229, level_eod=100.),
                                             dict(calc_date=20010131, level_eod=110.),
                                             dict(calc_date=20010228, level_eod=99.)]})
    return payload, request


def test_monthly_index_preserves_source_scale_dates_and_missing_prefix():
    payload, request = monthly_index_fixture(); before = deepcopy((payload, request))
    result = msci_month_end_levels(payload, request)
    assert result['levels'] == [dict(month='2000-12', value=100.),
                               dict(month='2001-01', value=110.), dict(month='2001-02', value=99.)]
    assert result['audit']['first_observation'] == '2000-12-29'
    assert result['audit']['missing_requested_prefix'] is True
    assert result['audit']['returns_computed'] is False
    assert result['audit']['variant'] == 'GRTR'
    assert (payload, request) == before
    payload['index_variant_type'] = request['index_variant'] = 'NETR'
    assert msci_month_end_levels(payload, request)['audit']['variant'] == 'NETR'


@pytest.mark.parametrize('change', ['price', 'mismatch', 'identity', 'currency', 'daily', 'error',
                                   'partial_end', 'outside', 'reordered', 'duplicate', 'boolean', 'nan', 'zero'])
def test_monthly_index_rejects_wrong_identity_or_invalid_source(change):
    payload, request = monthly_index_fixture(); rows = payload['indexes']['INDEX_LEVELS']
    if change == 'price': payload['index_variant_type'] = request['index_variant'] = 'STRD'
    elif change == 'mismatch': payload['index_variant_type'] = 'NETR'
    elif change == 'identity': payload['msci_index_code'] = '892400'
    elif change == 'currency': payload['ISO_currency_symbol'] = 'CAD'
    elif change == 'daily': request['data_frequency'] = 'DAILY'
    elif change == 'error': payload['error_code'] = '100'
    elif change == 'partial_end': request['end_date'] = '20010227'
    elif change == 'outside': rows[0]['calc_date'] = 19961231
    elif change == 'reordered': rows.reverse()
    elif change == 'duplicate': rows[1]['calc_date'] = rows[0]['calc_date']
    elif change == 'boolean': rows[1]['level_eod'] = True
    elif change == 'nan': rows[1]['level_eod'] = float('nan')
    elif change == 'zero': rows[1]['level_eod'] = 0
    with pytest.raises(ValueError): msci_month_end_levels(payload, request)


def fixture():
    timestamps = [int(datetime(2026, 9, day, 20, tzinfo=timezone.utc).timestamp()) for day in (29,30)]
    chart = {'chart':dict(error=None, result=[dict(
        meta=dict(currency='USD', exchangeTimezoneName='America/New_York',
                  symbol='VBISX', dataGranularity='1d'),
        timestamp=timestamps, indicators=dict(quote=[dict(close=[10., 9.99])],
            adjclose=[dict(adjclose=[999.,999.])]), events={})])}
    payouts = [dict(typeCode='INC', amount=.03366094, reinvestDate='2026-09-30', reinvestPrice=9.99)]
    return chart, payouts


def run(chart, payouts):
    return issuer_distribution_prices(chart,payouts,start='2026-09-01',end='2026-10-01')


def provider_run(chart):
    return provider_daily_prices(chart, symbol='VBISX', start='2026-09-01', end='2026-10-01')


def test_provider_observations_preserve_each_cash_channel_once_without_adjusted_close():
    chart, _ = fixture(); source = chart['chart']['result'][0]
    stamp = source['timestamp'][1]
    source['events'] = dict(dividends={'a': dict(date=stamp, amount=.03)},
                            capitalGains={'b': dict(date=stamp, amount=.02)})
    before = deepcopy(chart)
    result = provider_run(chart)
    assert result['prices'][1] == dict(date='2026-09-30', close=9.99,
                                      distribution=.03, capital_gain_distribution=.02)
    assert result['audit']['event_counts'] == dict(dividends=1, capitalGains=1)
    for field in ['issuer_verified', 'returns_computed', 'source_completeness_validated',
                  'tax_character_validated', 'recommendation_authority', 'adjusted_close_used']:
        assert result['audit'][field] is False
    assert chart == before


@pytest.mark.parametrize('change', ['monthly', 'identity', 'split', 'currency', 'null',
                                   'duplicate', 'unpriced', 'negative', 'unknown'])
def test_provider_rejects_substituted_or_ambiguous_evidence(change):
    chart, _ = fixture(); source = chart['chart']['result'][0]
    stamp = source['timestamp'][1]
    source['events']['dividends'] = {'a': dict(date=stamp, amount=.03)}
    if change == 'monthly': source['meta']['dataGranularity'] = '1mo'
    elif change == 'identity': source['meta']['symbol'] = 'OTHER'
    elif change == 'split': source['events']['splits'] = {'a': dict(date=stamp)}
    elif change == 'currency': source['meta']['currency'] = 'CAD'
    elif change == 'null': source['indicators']['quote'][0]['close'][1] = None
    elif change == 'duplicate': source['events']['dividends']['b'] = dict(date=stamp, amount=.01)
    elif change == 'unpriced': source['events']['dividends']['a']['date'] = stamp - 86400 * 2
    elif change == 'negative': source['events']['dividends']['a']['amount'] = -.01
    elif change == 'unknown': source['events']['mystery'] = {'a': dict(date=stamp)}
    with pytest.raises(ValueError): provider_run(chart)


def test_issuer_reconciliation_also_rejects_silent_monthly_interval_substitution():
    chart, payouts = fixture()
    chart['chart']['result'][0]['meta']['dataGranularity'] = '1mo'
    with pytest.raises(ValueError): run(chart, payouts)


def test_missing_provider_dividend_is_retained_once_and_flagged():
    chart,payouts=fixture(); before=deepcopy((chart,payouts))
    result=run(chart,payouts)
    assert result['prices'][1] == dict(date='2026-09-30',close=9.99,distribution=.03366094,capital_gain_distribution=0.)
    assert result['audit']['missing_price_provider_payouts'] == [dict(date='2026-09-30',issuer_category='INC',amount=.03366094)]
    assert result['audit']['adjusted_close_used'] is False
    assert result['audit']['returns_computed'] is False
    assert result['audit']['calibration_validated'] is False
    assert (chart,payouts)==before
    chart['chart']['result'][0]['events']['dividends']={'event':dict(date=chart['chart']['result'][0]['timestamp'][1],amount=.034)}
    result=run(chart,payouts)
    assert result['prices'][1]['distribution']==.03366094
    assert result['audit']['missing_price_provider_payouts']==[]


def test_float32_quote_representation_and_capital_categories():
    chart,payouts=fixture()
    chart['chart']['result'][0]['indicators']['quote'][0]['close'][1]=struct.unpack('!f',struct.pack('!f',9.99))[0]
    payouts += [dict(payouts[0],typeCode='CGST',amount=.01),dict(payouts[0],typeCode='CGLT',amount=.02)]
    result=run(chart,payouts)
    assert result['prices'][1]['capital_gain_distribution']==.02
    assert result['prices'][1]['distribution']==.04366094
    assert result['audit']['tax_character_validated'] is False


@pytest.mark.parametrize('change', ['nav','unknown','duplicate','missing_quote','negative','nan','split','currency','unordered','empty','length','boolean'])
def test_conflicting_or_incomplete_source_coordinates_reject(change):
    chart,payouts=fixture(); source=chart['chart']['result'][0]
    if change=='nav': payouts[0]['reinvestPrice']=9.98
    elif change=='unknown': payouts[0]['typeCode']='UNKNOWN'
    elif change=='duplicate': payouts.append(dict(payouts[0]))
    elif change=='missing_quote': payouts[0]['reinvestDate']='2026-09-28'
    elif change=='negative': payouts[0]['amount']=-.01
    elif change=='nan': payouts[0]['amount']=float('nan')
    elif change=='split': source['events']['splits']={'split':{}}
    elif change=='currency': source['meta']['currency']='CAD'
    elif change=='unordered': source['timestamp'].reverse()
    elif change=='empty': payouts=[]
    elif change=='length': source['timestamp'].pop()
    elif change=='boolean': payouts[0]['amount']=True
    with pytest.raises(ValueError):run(chart,payouts)


def performance_fixture():
    return dict(isDataAvailable=True, monthly={
        '2024-02-29': dict(annualizedReturns={'1MTH': -2., '1YR': 99.}),
        '2024-01-31': dict(annualizedReturns={'1MTH': 1.}),
        '2023-12-31': dict(annualizedReturns={'1MTH': 0.}),
    })


def test_reported_returns_keep_dates_losses_and_percent_units_without_annualizing():
    source = performance_fixture(); before = deepcopy(source)
    result = issuer_reinvested_months(source, start='2023-12', end='2024-02')
    assert result['months'] == [
        dict(month='2023-12', nominal_total_return=0.),
        dict(month='2024-01', nominal_total_return=.01),
        dict(month='2024-02', nominal_total_return=-.02)]
    assert result['audit']['distributions_inferred'] is False
    assert result['audit']['recommendation_authority'] is False
    assert source == before
    assert len(issuer_reinvested_months(source, start='2024-02', end='2024-02')['months']) == 1


@pytest.mark.parametrize('change', ['gap', 'non_month_end', 'false', 'boolean', 'nan', 'inf', 'total_loss', 'missing_field', 'reversed'])
def test_reported_returns_do_not_fill_missing_or_invalid_evidence(change):
    source = performance_fixture(); start, end = '2023-12', '2024-02'
    if change == 'gap': del source['monthly']['2024-01-31']
    elif change == 'non_month_end': source['monthly']['2024-02-28'] = source['monthly'].pop('2024-02-29')
    elif change == 'false': source['isDataAvailable'] = False
    elif change == 'missing_field': del source['monthly']['2024-02-29']['annualizedReturns']['1MTH']
    elif change == 'reversed': start, end = end, start
    else:
        source['monthly']['2024-02-29']['annualizedReturns']['1MTH'] = {
            'boolean': True, 'nan': float('nan'), 'inf': float('inf'), 'total_loss': -100.}[change]
    with pytest.raises((ValueError, KeyError)):
        issuer_reinvested_months(source, start=start, end=end)


def test_issuer_short_term_fund_gains_are_ordinary_dividends_not_capital_distributions():
    # IRS Schedule D instructions: a RIC's distributed net short-term gains
    # belong to ordinary dividends, regardless of the shareholder's holding age.
    chart, payouts = fixture()
    payouts[0]['typeCode'] = 'CGST'
    payouts[0]['amount'] = .07
    before = deepcopy((chart, payouts))
    result = run(chart, payouts)
    assert result['prices'][1]['distribution'] == .07
    assert result['prices'][1]['capital_gain_distribution'] == 0.
    assert result['audit']['issuer_category_columns'] == {
        'INC': 'distribution', 'CGST': 'distribution', 'CGLT': 'capital_gain_distribution'}
    assert result['audit']['tax_character_validated'] is False
    assert result['audit']['recommendation_authority'] is False
    assert (chart, payouts) == before


def etf_fixture():
    chart, payouts = fixture()
    chart['chart']['result'][0]['meta'].update(symbol='VGSH', instrumentType='ETF')
    for row in payouts:
        row.update(exDividendDate='2026-09-30', payableDate='2026-10-05', reinvestDate='2026-10-01', reinvestPrice=9.95)
    return chart, payouts


def etf_run(chart, payouts):
    return issuer_etf_market_prices(chart, payouts, symbol='VGSH', start='2026-09-01', end='2026-10-01')


def test_etf_market_price_does_not_pretend_to_be_nav_or_payment_date():
    chart, payouts = etf_fixture()
    payouts += [dict(payouts[0], typeCode='CGST', amount=.01), dict(payouts[0],typeCode='CGLT',amount=.02)]
    before=deepcopy((chart,payouts))
    result=etf_run(chart,payouts)
    assert result['prices'][1] == dict(date='2026-09-30', close=9.99,
        distribution=.04366094, capital_gain_distribution=.02)
    audit=result['audit']
    assert audit['price_basis']=='etf_market_close'
    assert audit['distribution_date']=='issuer_ex_dividend_date'
    assert audit['source_payout_dates'][0]==dict(ex_date='2026-09-30', payable_date='2026-10-05',
        reinvestment_date='2026-10-01', category='INC', reinvestment_nav=9.95, market_close=9.99)
    assert audit['adjusted_close_used'] is False
    assert audit['tax_character_validated'] is False
    assert (chart,payouts)==before


@pytest.mark.parametrize('change',['symbol','not_etf','missing_payment','early_payment','early_reinvest','missing_price'])
def test_etf_payout_identity_and_dates_fail_closed(change):
    chart,payouts=etf_fixture()
    if change=='symbol': chart['chart']['result'][0]['meta']['symbol']='WRONG'
    elif change=='not_etf': chart['chart']['result'][0]['meta']['instrumentType']='MUTUALFUND'
    elif change=='missing_payment': del payouts[0]['payableDate']
    elif change=='early_payment': payouts[0]['payableDate']='2026-09-29'
    elif change=='early_reinvest': payouts[0]['reinvestDate']='2026-09-29'
    elif change=='missing_price': payouts[0]['exDividendDate']='2026-09-28'
    with pytest.raises(ValueError): etf_run(chart,payouts)
