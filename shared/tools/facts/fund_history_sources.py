"""Source normalization only; native market code computes investment returns.

Normalize observed daily fund prices/payouts or issuer monthly total returns.
These are explicit research inputs, not verification of source completeness,
tax character, pre-inception proxies or fund calibration. Source dates are
preserved with their meaning; reinvestment dates are not relabeled as payment
dates or independently verified ex-dates.
"""
from calendar import monthrange
from datetime import date, datetime
from decimal import Decimal
import math
import struct
from zoneinfo import ZoneInfo


def msci_month_end_levels(payload, request):
    """Normalize the public chart's declared USD monthly total-return levels.

    Preserve calculation dates in the audit. The native monthly-index reader
    computes returns and rejects missing months; no daily quotes, missing
    pre-coverage levels, dividends or withholding are inferred here.
    """
    if (request.get('data_frequency') != 'END_OF_MONTH'
            or request.get('currency_symbol') != 'USD'
            or request.get('index_variant') not in ('GRTR', 'NETR')
            or not isinstance(request.get('index_codes'), str)
            or len(request['index_codes']) != 6 or not request['index_codes'].isascii()
            or not request['index_codes'].isdigit()
            or payload.get('error_code') is not None
            or payload.get('msci_index_code') != request['index_codes']
            or payload.get('index_variant_type') != request['index_variant']
            or payload.get('ISO_currency_symbol') != 'USD'):
        raise ValueError('Require matching USD monthly gross or net total-return identity')

    def parse_day(value):
        if not isinstance(value, str) or len(value) != 8 or not value.isascii() or not value.isdigit():
            raise ValueError('Require canonical YYYYMMDD source dates')
        return date(int(value[:4]), int(value[4:6]), int(value[6:]))

    start, end = (parse_day(request[k]) for k in ('start_date', 'end_date'))
    if start >= end or end.day != monthrange(end.year, end.month)[1]:
        raise ValueError('Require an increasing window ending at a completed month boundary')
    levels, dates, previous = [], [], None
    for row in payload['indexes']['INDEX_LEVELS']:
        stamp = row['calc_date']
        if type(stamp) is not int:
            raise ValueError('Calculation date must be an integer YYYYMMDD')
        day = parse_day(str(stamp))
        if not start <= day <= end or (previous is not None and day <= previous):
            raise ValueError('Index dates must be ordered inside the requested window')
        previous = day
        levels.append(dict(month=day.isoformat()[:7], value=_number(row['level_eod'], positive=True)))
        dates.append(day.isoformat())
    if len(levels) < 2:
        raise ValueError('Monthly index needs at least two observed levels')
    return dict(levels=levels, audit=dict(
        kind='issuer_month_end_index_levels_v1', index_code=request['index_codes'],
        variant=request['index_variant'], currency='USD', source_frequency='END_OF_MONTH',
        requested_start=start.isoformat(), requested_end=end.isoformat(),
        first_observation=dates[0], last_observation=dates[-1], calculation_dates=dates,
        missing_requested_prefix=dates[0][:7] > start.isoformat()[:7],
        observations=len(levels), returns_computed=False, distributions_inferred=False,
        source_completeness_validated=False, tax_character_validated=False,
        calibration_validated=False, recommendation_authority=False))


def issuer_reinvested_months(performance, *, start, end):
    """Normalize Vanguard's reported monthly percent returns, without fitting.

    Bounds are inclusive YYYY-MM strings. Read only 1MTH, despite the issuer's
    `annualizedReturns` container name; no annualization, price reconstruction,
    interpolation or distribution inference is performed. Native admission still
    checks the common bootstrap calendar and deferred reinvesting account route.
    """
    def month_bound(value):
        parsed = date.fromisoformat(value + '-01')
        if parsed.isoformat()[:7] != value:
            raise ValueError('Require canonical YYYY-MM fund source bounds')
        return parsed

    first, last = month_bound(start), month_bound(end)
    if first > last or performance.get('isDataAvailable') is not True:
        raise ValueError('Require an increasing window and available issuer data')
    selected = {}
    for stamp, row in performance['monthly'].items():
        day = date.fromisoformat(stamp)
        current = day.replace(day=1)
        if not first <= current <= last:
            continue
        if day.isoformat() != stamp or day.day != monthrange(day.year, day.month)[1]:
            raise ValueError('Issuer monthly return must be dated at calendar month end')
        value = row['annualizedReturns']['1MTH']
        if type(value) not in (int, float) or not math.isfinite(value) or value <= -100:
            raise ValueError('Issuer monthly percent return must be finite and greater than -100')
        selected[current] = dict(month=stamp[:7], nominal_total_return=value / 100.)
    months, current = [], first
    while current <= last:
        if current not in selected:
            raise ValueError(f'Missing issuer monthly return for {current:%Y-%m}')
        months.append(selected[current])
        if current == last:
            break
        current = date(current.year + current.month // 12, current.month % 12 + 1, 1)
    return dict(months=months, audit=dict(
        kind='issuer_reported_monthly_returns_v1', start=start, end=end,
        source_field='monthly[calendar_month_end].annualizedReturns.1MTH',
        source_unit='percent_per_month', output_unit='fraction_per_month',
        observations=len(months), source_completeness_validated=False,
        distributions_inferred=False, tax_character_validated=False,
        calibration_validated=False, recommendation_authority=False))


def _number(value, *, positive=False):
    if (type(value) not in (int, float) or not math.isfinite(value)
            or value < 0 or (positive and value == 0)):
        raise ValueError('Fund source requires finite nonnegative numeric values')
    return value


def _daily_price_rows(chart, start, end, symbol=None):
    start, end = date.fromisoformat(start), date.fromisoformat(end)
    if start >= end:
        raise ValueError('Fund source window must increase')
    result = chart['chart']['result']
    if chart['chart'].get('error') is not None or len(result) != 1:
        raise ValueError('Require exactly one successful price history')
    source = result[0]
    if source['meta'].get('dataGranularity') != '1d':
        raise ValueError('Require observed daily granularity, not just a daily request')
    if symbol is not None and source['meta'].get('symbol') != symbol:
        raise ValueError('Price source symbol does not match the requested fund')
    if source['meta']['currency'] != 'USD' or source.get('events', {}).get('splits'):
        raise ValueError('Require USD prices on a verified, unsplit share basis')
    zone = ZoneInfo(source['meta']['exchangeTimezoneName'])

    def local_day(timestamp):
        if type(timestamp) is not int:
            raise ValueError('Fund source timestamps must be integer seconds')
        return datetime.fromtimestamp(timestamp, zone).date()

    quotes = source['indicators']['quote']
    if len(quotes) != 1:
        raise ValueError('Require exactly one unadjusted price series')
    prices, previous = {}, None
    for timestamp, close in zip(source['timestamp'], quotes[0]['close'], strict=True):
        day = local_day(timestamp)
        if previous is not None and day <= previous:
            raise ValueError('Fund source quote dates must be strictly increasing')
        previous = day
        if start <= day <= end:
            prices[day] = dict(date=day.isoformat(), close=_number(close, positive=True),
                               distribution=0., capital_gain_distribution=0.)
    if not prices:
        raise ValueError('Fund source window has no prices')
    return source, prices, local_day, start, end


def provider_daily_prices(chart, *, symbol, start, end):
    """Transport observed provider prices/payouts to the native return engine.

    These payouts are provider evidence, not issuer-verified tax character.
    Reject interval substitution, splits, duplicate events and unpriced payouts.
    No adjusted-close return, missing payout, or missing quote is inferred.
    """
    if not isinstance(symbol, str) or not symbol.strip():
        raise ValueError('Require an explicit fund symbol')
    source, prices, local_day, start, end = _daily_price_rows(chart, start, end, symbol)
    events = source.get('events', {})
    if any(rows for kind, rows in events.items()
           if kind not in ('dividends', 'capitalGains', 'splits')):
        raise ValueError('Unknown provider event category')
    counts = {}
    for kind, field in [('dividends', 'distribution'),
                        ('capitalGains', 'capital_gain_distribution')]:
        seen = set()
        for event in events.get(kind, {}).values():
            day = local_day(event['date'])
            if not start <= day <= end:
                continue
            if day in seen:
                raise ValueError('Duplicate provider payout date and category')
            if day not in prices:
                raise ValueError('Provider payout date has no observed price')
            seen.add(day)
            prices[day][field] = _number(event['amount'])
        counts[kind] = len(seen)
    return dict(prices=list(prices.values()), audit=dict(
        kind='provider_daily_fund_observations_v1', symbol=symbol, currency='USD',
        source_frequency='1d', start=start.isoformat(), end=end.isoformat(),
        first_observation=min(prices).isoformat(), last_observation=max(prices).isoformat(),
        observations=len(prices), event_counts=counts,
        quote_field='unadjusted_close', distribution_date='provider_event_date',
        adjusted_close_used=False, returns_computed=False, distributions_inferred=False,
        issuer_verified=False, source_completeness_validated=False,
        tax_character_validated=False, calibration_validated=False,
        recommendation_authority=False))


def issuer_distribution_prices(chart, distributions, *, start, end):
    """Return native DailyFundPrice inputs and an explicit source discrepancy audit.

    The caller supplies the inclusive source window; the native loader admits
    calendar coverage and discards incomplete boundary months. No adjusted close
    is read, so issuer distributions cannot be counted a second time. Sources
    must already have one consistent share basis; splits are rejected.
    Issuer CGST is ordinary dividend cash under the US RIC route contract;
    only CGLT enters the capital-distribution column (IRS Schedule D instructions,
    https://www.irs.gov/instructions/i1040sd). This source mapping does not
    certify complete 1099 character, qualified dividends, or account eligibility.
    """
    return _issuer_distribution_prices(chart, distributions, start=start, end=end,
                                       symbol=None, market_prices=False)


def issuer_etf_market_prices(chart, distributions, *, symbol, start, end):
    """Combine an explicit ETF's unadjusted market closes with issuer payouts.

    Ex-dividend dates locate reinvested return entitlements; payable dates and
    reinvestment NAVs remain in the audit. Market closes need not equal NAV.
    This is a market-price return series, not NAV performance or a tax calendar.
    """
    if not isinstance(symbol, str) or not symbol.strip():
        raise ValueError('Require an explicit ETF symbol')
    return _issuer_distribution_prices(chart, distributions, start=start, end=end,
                                       symbol=symbol, market_prices=True)


def _issuer_distribution_prices(chart, distributions, *, start, end, symbol, market_prices):
    source, prices, local_day, start, end = _daily_price_rows(chart, start, end, symbol)
    if market_prices and source['meta'].get('instrumentType') != 'ETF':
        raise ValueError('Require an explicitly identified ETF market-price source')
    date_field = 'exDividendDate' if market_prices else 'reinvestDate'
    source_dates = []
    provider_income = {local_day(e['date']) for e in source.get('events', {}).get('dividends', {}).values()}
    provider_capital = {local_day(e['date']) for e in source.get('events', {}).get('capitalGains', {}).values()}
    seen, missing = set(), []
    amounts = {}
    category_columns = {'INC': 'distribution', 'CGST': 'distribution',
                        'CGLT': 'capital_gain_distribution'}
    for event in distributions:
        day = date.fromisoformat(event[date_field])
        if not start <= day <= end:
            continue
        kind = event['typeCode']
        if kind not in category_columns:
            raise ValueError('Unknown issuer distribution category')
        if (day, kind) in seen:
            raise ValueError('Duplicate issuer distribution record')
        seen.add((day, kind))
        if day not in prices:
            raise ValueError('Issuer distribution date has no observed price')
        nav = _number(event['reinvestPrice'], positive=True)
        # Yahoo often transports an exact float32 NAV as a JSON float64. Admit
        # only that representation or the original number, not a price band.
        try:
            nav_f32 = struct.unpack('!f', struct.pack('!f', nav))[0]
        except OverflowError:
            nav_f32 = None
        if not market_prices and prices[day]['close'] not in (nav, nav_f32):
            raise ValueError('Issuer reinvestment NAV differs from the price source')
        if market_prices:
            try:
                paid = date.fromisoformat(event['payableDate'])
                reinvested = date.fromisoformat(event['reinvestDate'])
            except (KeyError, ValueError) as error:
                raise ValueError('ETF payouts require issuer payable and reinvestment dates') from error
            if paid < day or reinvested < day:
                raise ValueError('Issuer payout dates precede ex-dividend entitlement')
            source_dates.append(dict(ex_date=day.isoformat(), payable_date=paid.isoformat(),
                reinvestment_date=reinvested.isoformat(), category=kind,
                reinvestment_nav=nav, market_close=prices[day]['close']))
        amount = _number(event['amount'])
        field = category_columns[kind]
        key = (day, field)
        amounts[key] = amounts.get(key, Decimal(0)) + Decimal(str(amount))
        provider = provider_income if kind == 'INC' else provider_capital
        if amount > 0 and day not in provider:
            missing.append(dict(date=day.isoformat(), issuer_category=kind, amount=amount))
    if not seen:
        raise ValueError('No issuer distribution evidence in the selected window')
    for (day, field), amount in amounts.items():
        prices[day][field] = _number(float(amount))
    return dict(prices=list(prices.values()), audit=dict(
        kind='issuer_distribution_source_reconciliation_v2',
        issuer_category_columns=category_columns,
        start=start.isoformat(), end=end.isoformat(), quote_field='unadjusted_close',
        distribution_date='issuer_ex_dividend_date' if market_prices else 'issuer_reinvestment_date',
        price_basis='etf_market_close' if market_prices else 'reinvestment_nav_matched',
        source_payout_dates=source_dates, issuer_records=len(seen),
        missing_price_provider_payouts=sorted(missing, key=lambda r:(r['date'], r['issuer_category'])),
        missing_payout_scope='not_listed_in_supplied_event_arrays; no_claim_about_adjusted_close_adjustments',
        adjusted_close_used=False, returns_computed=False,
        source_completeness_validated=False, tax_character_validated=False,
        calibration_validated=False, recommendation_authority=False))
