"""Transport observed fund history to the offline native source readers."""
from datetime import datetime
import json
from zoneinfo import ZoneInfo

from tools.facts import native_readers


def _read(operation, **packet):
    return native_readers.read('fund-history', operation, '-', input_bytes=json.dumps(packet).encode())


def msci_month_end_levels(payload, request):
    return _read('msci', payload=payload, request=request)


def issuer_reinvested_months(performance, *, start, end):
    return _read('monthly', performance=performance, start=start, end=end)


def _local_dates(chart):
    """Decode provider timestamps using the exchange's IANA time zone."""
    source = next(iter(chart.get('chart', {}).get('result') or ()), {})
    zone_name = source.get('meta', {}).get('exchangeTimezoneName')
    if not zone_name:
        return {}
    zone = ZoneInfo(zone_name)
    timestamps = list(source.get('timestamp') or ())
    for field in ('dividends', 'capitalGains'):
        events = (source.get('events') or {}).get(field)
        if isinstance(events, dict):
            timestamps.extend(row.get('date') for row in events.values() if isinstance(row, dict))
    return {str(value): datetime.fromtimestamp(value, zone).date().isoformat()
            for value in timestamps if type(value) is int}


def provider_daily_prices(chart, *, symbol, start, end):
    return _read('provider-daily', chart=chart, local_dates=_local_dates(chart),
                 symbol=symbol, start=start, end=end)


def issuer_distribution_prices(chart, distributions, *, start, end):
    return _read('issuer-daily', chart=chart, local_dates=_local_dates(chart),
                 distributions=distributions, start=start, end=end)


def issuer_etf_market_prices(chart, distributions, *, symbol, start, end):
    return _read('etf-daily', chart=chart, local_dates=_local_dates(chart),
                 distributions=distributions, symbol=symbol, start=start, end=end)
