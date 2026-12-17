"""Exercise the Python glue for provider evidence kept by the native readers."""
from datetime import datetime, timezone

from tools.comparison.contract import seal
from tools.facts import ishares_evidence
from tools.facts.fund_history_sources import provider_daily_prices
from tools.facts.test_provider_tables import ishares_csv


def test_ishares_wrapper_and_native_inventory_agree_on_the_observation_seal():
    raw = ishares_csv()
    result = ishares_evidence.inventory(raw, evaluated_on='2026-11-10')
    assert result == seal(result)
    assert result['source_id'] == ishares_evidence.read(raw)['content_sha256']


def test_fund_history_transport_uses_the_exchange_calendar_date():
    stamp = int(datetime(2026, 9, 30, 1, tzinfo=timezone.utc).timestamp())
    packet = {'chart': {'result': [{
        'meta': dict(currency='USD', exchangeTimezoneName='America/New_York',
                     symbol='EXAMPLE', dataGranularity='1d'),
        'timestamp': [stamp],
        'indicators': {'quote': [{'close': [10.0]}]},
        'events': {'dividends': {'row': {'date': stamp, 'amount': 0.1}}},
    }]}}
    report = provider_daily_prices(packet, symbol='EXAMPLE', start='2026-09-28', end='2026-09-29')
    assert report['prices'] == [dict(date='2026-09-29', close=10.0,
                                      distribution=0.1, capital_gain_distribution=0.0)]
