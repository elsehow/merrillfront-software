#!/usr/bin/env python3
"""Canonical, offline household equity look-through. No tax or return model.

Raw provider files live in an ignored, content-addressed cache. `refresh` checks
all configured public funds; `import` supports a provider's browser download.
`view` consumes native PlanView JSON on stdin; balances/mixes stay in Rust.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
from datetime import date, datetime
from decimal import Decimal, InvalidOperation, localcontext
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import tempfile
import urllib.request
import urllib.parse

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools import runtime
from tools.facts import provider_tables
DEFAULT_CACHE = None


def cache_path():
    return runtime.state_dir()/'exposures'

# Provider Location vocabulary; never infer country from a ticker suffix.
COUNTRIES = dict(pair.split(':', 1) for pair in (
    'US:United States|CA:Canada|GB:United Kingdom|NL:Netherlands|CH:Switzerland|'
    'JP:Japan|FR:France|DE:Germany|AU:Australia|KR:Korea (South)|TW:Taiwan|'
    'CN:China|HK:Hong Kong|IN:India|BR:Brazil|ZA:South Africa|MX:Mexico|'
    'SA:Saudi Arabia|AE:United Arab Emirates|QA:Qatar|KW:Kuwait|IL:Israel|'
    'IE:Ireland|SE:Sweden|DK:Denmark|FI:Finland|NO:Norway|IT:Italy|ES:Spain|'
    'PT:Portugal|BE:Belgium|AT:Austria|NZ:New Zealand|SG:Singapore|MY:Malaysia|'
    'ID:Indonesia|TH:Thailand|PH:Philippines|TR:Turkey|PL:Poland|CZ:Czech Republic|'
    'HU:Hungary|GR:Greece|CL:Chile|CO:Colombia|PE:Peru|EG:Egypt|RO:Romania|'
    'IS:Iceland|BM:Bermuda|RU:Russian Federation|PK:Pakistan|VN:Vietnam'
).split('|'))
COUNTRY_CODES = {v: k for k, v in COUNTRIES.items()}
COUNTRY_CODES['South Korea'] = 'KR'


def number(value):
    n = float(str(value).replace(',', '').replace('%', ''))
    if not math.isfinite(n):
        raise ValueError('Non-finite constituent weight')
    return n


def published_fraction(value):
    """Preserve provider decimal precision; floats are legacy display only."""
    text = str(value).replace(',', '').replace('%', '')
    if len(text) > 256:
        raise ValueError('Unsupported constituent percentage precision')
    try:
        value = Decimal(text)
    except InvalidOperation as error:
        raise ValueError('Invalid constituent percentage') from error
    if not value.is_finite():
        raise ValueError('Non-finite constituent percentage')
    sign, digits, exponent = value.as_tuple()
    digits = list(digits)
    exponent -= 2
    while len(digits) > 1 and digits[-1] == 0:
        digits.pop()
        exponent += 1
    coefficient = int(''.join(map(str, digits)))
    if coefficient == 0:
        return Decimal(0)
    if exponent < -28 or exponent > 28 or coefficient * 10 ** max(exponent, 0) > (1 << 96) - 1:
        raise ValueError('Constituent percentage is not exactly representable by the native decimal type')
    return Decimal((sign, tuple(digits), exponent))


def exact_weight_sum(values):
    # Native weights have at most 29 significant digits. Avoid the Python
    # default 28-digit context hiding a tiny overfull source before validation.
    with localcontext() as context:
        context.prec = 60
        return sum(values, Decimal(0))


SHAPE_ERRORS = (TypeError, AttributeError, LookupError, ArithmeticError, StopIteration,
                RecursionError, csv.Error)


def parse(provider, raw):
    """Physical stocks only, with exact weights and explicit excluded-source facts.

    Category percentages are provider reports, NOT audited NAV or derivative
    delta exposures. Never add duplicated underlying-fund/look-through views.

    Raises only ValueError: a payload of the wrong shape is as much a rejected
    source as one with a wrong value, and every caller records it the same way.
    """
    try:
        return _parse(provider, raw)
    except SHAPE_ERRORS as error:
        raise ValueError(f'Malformed composition payload: {type(error).__name__}: {error}') from error


def _parse(provider, raw):
    rows, categories = [], {}
    stock_values = []
    missing = zeros = 0

    def identifiers(record, columns):
        # Keep additional source identifiers/qualifiers without inventing absent
        # fields. They are observations, not authority to merge securities.
        return {key: record[column] for key, column in columns.items() if column in record}

    def add(weight, metadata, market_value=None, displayed_value=None):
        nonlocal missing, zeros
        # Provider identifiers must remain textual: coercing a numeric CUSIP
        # would conceal lost leading zeros. Null metadata stays explicitly absent.
        for key, item in metadata.items():
            if item is None:
                metadata[key] = ''
            elif not isinstance(item, str):
                raise ValueError('Invalid constituent metadata: ' + key + ' must be text or null')
        if provider == 'vanguard':
            # Preserve every source equity row, including blank/zero percentage
            # rows. Values are provider-reported common fund-value units; no NAV
            # denominator or missing percentage is inferred here.
            amount = None
            if market_value not in ('', None):
                try:
                    amount = Decimal(str(market_value))
                except InvalidOperation as error:
                    raise ValueError('Invalid reported equity market value') from error
                if not amount.is_finite() or amount < 0 or amount > Decimal('1e15'):
                    raise ValueError('Invalid reported equity market value')
                amount = str(amount)
            fact = dict(metadata, market_value_decimal=amount)
            if displayed_value is not None:
                fact['reported_value_display'] = displayed_value
            stock_values.append(fact)
        if weight in ('', None):
            missing += 1
            return
        value = published_fraction(weight)
        if value < 0:
            raise ValueError('Missing or negative equity holdings')
        if value == 0:
            zeros += 1
            return
        rows.append(dict(metadata, weight=float(value), weight_decimal=str(value)))

    def category(name, records, field):
        values = [published_fraction(r[field]) for r in records if r.get(field) not in ('', None)]
        categories[name] = dict(reported_weight=str(exact_weight_sum(values)),
                                rows=len(records), unweighted_rows=len(records) - len(values))

    if provider == 'vanguard':
        native = provider_tables.vanguard_source(raw)
        data = json.loads(raw, parse_float=Decimal) if native is None else None
        layout = native['layout'] if native is not None else (
            'holdingDetails' if 'holdingDetails' in data else
            'stockPage' if isinstance(data.get('fund'), dict) and 'entity' in data['fund'] else
            'effectiveDate')
        if layout == 'holdingDetails':
            if native is not None:
                stamp, equity, categories_in = native['as_of'], native['equity'], native['categories']
            else:
                details = data['holdingDetails']
                stamp = datetime.strptime(details['asOfDate'], '%m/%d/%Y').date().isoformat()
                equity = details['equityHoldings']
                categories_in = {name: details[source] for source, name in
                                 [('shortTermReservesHoldings', 'short_term_reserves'),
                                  ('derivativeHoldings', 'derivatives')] if source in details}
            for r in equity:
                value, display = r.get('marketValue'), None
                if r.get('marketValueBaseCurrency') not in ('', None):
                    text = r['marketValueBaseCurrency']
                    if not isinstance(text, str) or not re.fullmatch(
                            r'\$(?:0|[1-9]\d*|[1-9]\d{0,2}(?:,\d{3})+)(?:\.\d{1,6})?', text):
                        raise ValueError('Invalid displayed equity market value')
                    amount = Decimal(text[1:].replace(',', ''))
                    if value not in ('', None) and Decimal(str(value)) != amount:
                        raise ValueError('Conflicting equity market value fields')
                    value = str(amount)
                    display = dict(source_field='marketValueBaseCurrency', source_text=text,
                                   quantum=str(Decimal(1).scaleb(amount.as_tuple().exponent)))
                add(r.get('marketValuePercentage'), dict(name=r['securityLongDescription'],
                    ticker=r.get('ticker', ''), cusip=r.get('cusip', ''),
                    sedol=r.get('sedol', ''), country=r.get('country', ''),
                    **identifiers(r, {key: key for key in ('figi', 'isin', 'exchange', 'currency')})), value, display)
            for name, records in categories_in.items():
                category(name, records, 'marketValuePercentage')
        elif layout == 'stockPage':
            # Vanguard's portfolio-holding/stock API page. The page reports its
            # total size; a truncated or multi-date page is not a holdings file.
            if native is not None:
                stamp, entities = native['as_of'], native['equity']
            else:
                entities = data['fund']['entity']
                if not isinstance(entities, list) or data.get('size') != len(entities):
                    raise ValueError('Vanguard holdings page is incomplete')
                dates = {data.get('asOfDate')} | {r.get('asOfDate') for r in entities}
                if len(dates) != 1 or not isinstance(data.get('asOfDate'), str):
                    raise ValueError('Vanguard holdings page must have exactly one source date')
                stamp = date.fromisoformat(data['asOfDate'][:10]).isoformat()
            for r in entities:
                if native is None and r.get('type') != 'portfolioHolding':
                    raise ValueError('Unsupported Vanguard holdings entity')
                add(r.get('percentWeight'), dict(name=r['longName'], ticker=r.get('ticker', ''),
                    cusip=r.get('cusip', ''), sedol=r.get('sedol', ''), country=r.get('country', ''),
                    **identifiers(r, {key: key for key in ('isin',)})), r.get('marketValue'))
        else:
            if native is not None:
                stamp, equity, categories_in = native['as_of'], native['equity'], native['categories']
            else:
                stamp = data['latestEffectiveDate']
                holdings = data[stamp]
                equity = holdings['equity']
                categories_in = {name: holdings[source] for source, name in
                                 [('fixedIncome', 'fixed_income'),
                                  ('shortTermReserves', 'short_term_reserves'),
                                  ('derivatives', 'derivatives')] if source in holdings}
            for r in equity:
                add(r.get('percentOfFunds'), dict(name=r['holdingName'], ticker=r.get('ticker', ''),
                    cusip=r.get('cusip', ''), sedol=r.get('sedol', ''), country=r.get('country', ''),
                    **identifiers(r, {key: key for key in ('figi', 'isin', 'exchange', 'currency')})), r.get('marketValue'))
            for name, records in categories_in.items():
                category(name, records, 'percentOfFunds')
    elif provider == 'ishares':
        stamp, records, _ = provider_tables.ishares_source(raw)
        other = defaultdict(list)
        for r in records:
            if r.get('Asset Class') != 'Equity':
                if r.get('Asset Class'):
                    other[r['Asset Class']].append(r)
                continue
            ticker = '' if r['Ticker'] in ('-', '--') else r['Ticker']
            add(r['Weight (%)'], dict(name=r['Name'], ticker=ticker,
                cusip=r.get('CUSIP', ''), sedol=r.get('SEDOL', ''),
                country=COUNTRY_CODES.get(r['Location'], r['Location']),
                **identifiers(r, {'figi': 'FIGI', 'isin': 'ISIN', 'exchange': 'Exchange',
                                   'currency': 'Market Currency'})))
        for name, records in other.items():
            category('provider:' + name, records, 'Weight (%)')
    elif provider == 'schwab':
        stamp, records = provider_tables.schwab_records(raw)
        other = []
        for r in records:
            if not r.get('Sector') or r['Sector'] in ('Cash and/or Derivatives', 'Cash', 'N/A'):
                other.append(r)
                continue
            # Schwab's official export labels the identifier "BBG FIGI".
            # Preserve both supported schemas without ignoring conflicting IDs.
            if r.get('FIGI') and r.get('BBG FIGI') and r['FIGI'] != r['BBG FIGI']:
                raise ValueError('Conflicting Schwab FIGI columns')
            observed = identifiers(r, {'isin': 'ISIN', 'exchange': 'Exchange', 'currency': 'Currency'})
            if 'FIGI' in r or 'BBG FIGI' in r:
                observed['figi'] = r.get('FIGI') or r.get('BBG FIGI', '')
            add(r.get('Percent of Assets'), dict(name=r['Name'], ticker=r['Symbol'],
                country=r['Country'], cusip=r.get('CUSIP', ''), sedol=r.get('SEDOL', ''), **observed))
        category('provider:Cash and/or Derivatives or unclassified', other, 'Percent of Assets')
    else:
        raise ValueError(f'Unsupported constituent provider {provider}')
    date.fromisoformat(stamp)
    if not rows:
        raise ValueError('Missing or negative equity holdings')
    total = exact_weight_sum(Decimal(r['weight_decimal']) for r in rows)
    if total > 1:
        raise ValueError('Published equity weights exceed 100%; signed exposure/financing is unsupported')
    result = dict(as_of=stamp, rows=rows, published_weight=float(total),
        coverage=dict(published_equity_weight=str(total), unweighted_equity_rows=missing,
                      zero_weight_equity_rows=zeros, reported_categories=categories))
    if provider == 'vanguard':
        result['reported_stock_values'] = dict(basis='provider_reported_common_market_value_units', rows=stock_values)
    return result


def atomic_write(path, raw):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(raw)
            stream.close()
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def save_snapshot(cache, ticker, source, raw, url, checked_on):
    fund = parse(source['provider'], raw)
    if date.fromisoformat(fund['as_of']) > checked_on:
        raise ValueError('Fund holdings are dated in the future')
    cache.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(raw).hexdigest()
    path = cache / (digest + '.raw')
    atomic_write(path, raw)
    receipt = dict(schema_version=1, symbol=ticker, provider=source['provider'],
                   url=url, page=source['page'], as_of=fund['as_of'], sha256=digest,
                   checked_on=checked_on.isoformat(), file=path.name)
    atomic_write(cache / (ticker + '.json'), (json.dumps(receipt, indent=2) + '\n').encode())
    (cache / (ticker + '.error.json')).unlink(missing_ok=True)
    return receipt


def freshness(receipt, policy, today):
    warnings = []
    age = (today - date.fromisoformat(receipt['as_of'])).days
    checked_age = (today - date.fromisoformat(receipt['checked_on'])).days
    if age < 0 or checked_age < 0:
        raise ValueError('Future-dated fund snapshot or refresh receipt')
    limit = policy['max_holdings_age_days'][receipt['provider']]
    if age > limit:
        warnings.append(f'Holdings are {age} days old (limit {limit})')
    if checked_age > policy['max_checked_age_days']:
        warnings.append(f'Last successful refresh check was {checked_age} days ago')
    return warnings


def load_funds(cache, sources, policy, today):
    funds, receipts = {}, []
    for ticker, source in sorted(sources.items()):
        entry = dict(symbol=ticker, page=source['page'], warnings=[])
        try:
            receipt = json.loads((cache / (ticker + '.json')).read_text())
            if (receipt['schema_version'] != 1 or receipt['symbol'] != ticker
                    or receipt['provider'] != source['provider']
                    or receipt['file'] != receipt['sha256'] + '.raw'):
                raise ValueError('Invalid source receipt')
            raw = (cache / receipt['file']).read_bytes()
            if hashlib.sha256(raw).hexdigest() != receipt['sha256']:
                raise ValueError('Constituent file hash mismatch')
            fund = parse(source['provider'], raw)
            if fund['as_of'] != receipt['as_of']:
                raise ValueError('Constituent date differs from receipt')
            entry.update(receipt)
            entry['warnings'] = freshness(receipt, policy, today)
            entry['published_weight'] = fund['published_weight']
            funds[ticker] = fund
        except (OSError, ValueError, KeyError, StopIteration) as error:
            entry['warnings'] = [f'Unavailable: {error}']
        failure = cache / (ticker + '.error.json')
        entry['refresh_due'] = ticker not in funds or not entry.get('checked_on') or (today - date.fromisoformat(entry['checked_on'])).days > policy['max_checked_age_days']
        if failure.exists():
            last = json.loads(failure.read_text())
            if last['attempted_on'] == today.isoformat():
                entry['refresh_due'] = False
            entry['warnings'].append(f"Refresh failed {last['attempted_on']}: {last['error']}")
        receipts.append(entry)
    return funds, receipts


class Identities:
    """Exact CUSIP/SEDOL links, then explicitly estimated ticker+country links.

    CUSIP issuer prefixes combine share classes. They do NOT establish all
    ultimate-parent/ADR relationships. Ambiguous ticker matches stay unresolved.
    """
    def __init__(self, rows):
        self.parent = {}
        for r in rows:
            ids = self.ids(r)
            for ident in ids:
                self.parent.setdefault(ident, ident)
            for ident in ids[1:]:
                a, b = self.find(ids[0]), self.find(ident)
                self.parent[max(a, b)] = min(a, b)
        # A SEDOL observed under different CUSIP issuers is conflicting source
        # evidence, not permission to infer an ultimate-parent relationship.
        issuers = defaultdict(set)
        for ident in self.parent:
            if ident.startswith('cusip-issuer:'):
                issuers[self.find(ident)].add(ident)
        self.conflicted = {root for root, values in issuers.items() if len(values) > 1}
        self.tickers = defaultdict(set)
        self.names = {}
        for r in rows:
            ids = self.ids(r)
            if ids:
                ident = self.find(ids[0])
                self.names.setdefault(ident, r['name'])
                if r.get('ticker') and r.get('country'):
                    self.tickers[r['ticker'], r['country']].add(ident)

    @staticmethod
    def ids(r):
        ids = []
        c, s = r.get('cusip') or '', r.get('sedol') or ''
        if re.fullmatch(r'[A-Z0-9]{9}', c):
            ids.append('cusip-issuer:' + c[:6])
        if re.fullmatch(r'[A-Z0-9]{7}', s):
            ids.append('sedol:' + s)
        return ids

    def find(self, ident):
        root = ident
        while self.parent[root] != root:
            root = self.parent[root]
        while ident != root:
            parent = self.parent[ident]
            self.parent[ident] = root
            ident = parent
        return root

    def resolve(self, row):
        ids = self.ids(row)
        if ids:
            if any(ident not in self.parent for ident in ids):
                return None, False
            root = self.find(ids[0])
            return (None if root in self.conflicted else root), False
        matches = self.tickers[row.get('ticker'), row.get('country')]
        if len(matches) == 1 and not (matches & self.conflicted):
            return next(iter(matches)), True
        return None, False


def aggregate(accounts, positions, funds, policy):
    direct_rows = [dict(name=r['description'], ticker=r['symbol'], cusip=r['cusip'],
                        country=r['issuerCountryCode'], **{'position': r})
                   for ps in positions.values() for r in ps
                   if r['subCategory'] in ('COMMON', 'REIT') and r['listingExchange'] != 'VALUE']
    ids = Identities([r for f in funds.values() for r in f['rows']] + direct_rows)
    companies, gaps, account_sources = {}, [], []
    total_equity = math.fsum(a['equity_usd'] for a in accounts)
    total_balance = math.fsum(a['balance_usd'] for a in accounts)
    assumed = estimated = 0.0

    def add(row, amount, channel, account, symbol):
        nonlocal estimated
        ident, inferred = ids.resolve(row)
        if ident is None:
            return False
        if inferred:
            estimated += amount
        company = companies.setdefault(ident, dict(id=ident, name=ids.names[ident],
            direct_usd=0.0, funds_usd=0.0, assumed_vt_usd=0.0, total_usd=0.0,
            inferred_identity_usd=0.0, contributions=[]))
        company[channel] += amount
        company['total_usd'] += amount
        if inferred:
            company['inferred_identity_usd'] += amount
        company['contributions'].append(dict(account=account, symbol=symbol, value_usd=amount,
                                             identity='ticker-country estimate' if inferred else 'identifier'))
        return True

    def fund_exposure(symbol, value, channel, account):
        mapped = 0.0
        if symbol in funds:
            for row in funds[symbol]['rows']:
                amount = value * row['weight']
                if add(row, amount, channel, account, symbol):
                    mapped += amount
        remainder = max(0, value - mapped)
        if remainder > .00001:
            gaps.append(dict(account=account, symbol=symbol, value_usd=remainder,
                             reason='Missing source' if symbol not in funds else 'Unmatched identities, unpublished weights or non-equity fund holdings'))

    for account in accounts:
        name, equity = account['name'], account['equity_usd']
        if any(not math.isfinite(account[k]) or account[k] < 0 for k in ('equity_usd', 'bond_usd', 'cash_usd', 'balance_usd')):
            raise ValueError('Invalid native account allocation')
        if abs(account['balance_usd'] - sum(account[k] for k in ('equity_usd', 'bond_usd', 'cash_usd'))) > .02:
            raise ValueError('Native account allocation does not reconcile')
        if account['lot_backed']:
            ps = positions[name]
            classes = account['security_classes']
            if any(classes.get(r['symbol']) not in ('Equity', 'Reit', 'Bond') for r in ps):
                raise ValueError('Missing native security classification')
            bonds = math.fsum(r['value_usd'] for r in ps if classes[r['symbol']] == 'Bond')
            equities = math.fsum(r['value_usd'] for r in ps if classes[r['symbol']] != 'Bond')
            if abs(bonds - account['bond_usd']) > .02 or abs(equities - equity) > .02:
                raise ValueError('Broker positions disagree with native sleeves; check source revisions')
            account_sources.append(dict(account=name, kind='reported', equity_usd=equity))
            for r in ps:
                if classes[r['symbol']] == 'Bond':
                    continue
                if r['subCategory'] == 'ETF':
                    fund_exposure(r['symbol'], r['value_usd'], 'funds_usd', name)
                else:
                    row = dict(name=r['description'], ticker=r['symbol'], cusip=r['cusip'], country=r['issuerCountryCode'])
                    if r['subCategory'] not in ('COMMON', 'REIT') or r['listingExchange'] == 'VALUE' or not add(row, r['value_usd'], 'direct_usd', name, r['symbol']):
                        gaps.append(dict(account=name, symbol=r['symbol'], value_usd=r['value_usd'], reason='Unresolved direct security or non-tradable right'))
        elif equity > 0:
            symbol = policy['equity_proxy'].get(name)
            if symbol:
                assumed += equity
                fund_exposure(symbol, equity, 'assumed_vt_usd', name)
                account_sources.append(dict(account=name, kind='assumed', symbol=symbol, equity_usd=equity))
            else:
                gaps.append(dict(account=name, symbol=None, value_usd=equity, reason='No reported holdings or authorized proxy'))
                account_sources.append(dict(account=name, kind='unresolved', equity_usd=equity))
    ordered = sorted(companies.values(), key=lambda r: (-r['total_usd'], r['id']))
    mapped = math.fsum(r['total_usd'] for r in ordered)
    unresolved = math.fsum(r['value_usd'] for r in gaps)
    if abs(mapped + unresolved - total_equity) > .02:
        raise ValueError('Exposure dollars do not conserve native equity balance')
    return dict(schema_version=1, equity_usd=total_equity, balance_usd=total_balance,
                mapped_usd=mapped, unresolved_usd=unresolved, assumed_equity_usd=assumed,
                inferred_identity_usd=estimated, companies=ordered,
                gaps=sorted(gaps, key=lambda r: -r['value_usd']), account_sources=account_sources)


def view(plan_path, native, cache, policy, sources, today, *, composition_bundle=None):
    import yaml
    from opening import PlanLoader
    from flex import security_positions
    plan = yaml.load(plan_path.read_text(), Loader=PlanLoader)
    positions, reports = {}, []
    for account in plan['accounts']:
        if account.get('lots_file'):
            lots = plan_path.parent / account['lots_file']
            manifest = lots.with_name(lots.name.replace('.positions.csv', '.activity.json'))
            audit, positions[account['name']] = security_positions(manifest)
            reports.append(dict(account=account['name'], as_of=audit['report_date'],
                                sha256=audit['files']['statement']['sha256']))
    funds, receipts = composition_inputs(cache, sources, policy, today, bundle=composition_bundle)
    result = aggregate(native['accounts'], positions, funds, policy)
    result.update(as_of=today.isoformat(), plan_date=str(plan['evaluation_date']),
                  policy=policy, sources=receipts, reports=reports,
                  warnings=[f"{s['symbol']}: {w}" for s in receipts for w in s['warnings']],
                  refresh_due=any(s['refresh_due'] for s in receipts))
    return result


def composition_inputs(cache, sources, policy, today, *, bundle=None):
    """One opt-in frozen source for reports, trade look-through and calibration."""
    if bundle is None:
        return load_funds(cache, sources, policy, today)
    from tools.facts.compositions import load_bundle
    funds, receipts = load_bundle(bundle, today)
    if set(sources) - funds.keys():
        raise ValueError('Composition bundle omits configured fund dependencies')
    for symbol, source in sources.items():
        frozen_source = bundle['snapshots'][symbol]['source']
        if any(source[key] != frozen_source.get(key) for key in ('provider', 'url', 'page') if key in source):
            raise ValueError('Composition bundle differs from configured source: ' + symbol)
    # A consumer may have tightened its freshness requirements since freezing.
    if policy:
        for receipt in receipts:
            warnings = freshness(receipt, policy, today)
            if warnings:
                raise ValueError(receipt['symbol'] + ': ' + '; '.join(warnings))
    return funds, receipts


def download(url):
    request = urllib.request.Request(url, headers={'User-Agent': 'Mozilla/5.0'})
    with urllib.request.urlopen(request, timeout=45) as response:
        return response.read()


def refresh(cache, sources, checked_on, fetch):
    """One attempt per fund. A failure keeps the previous snapshot and leaves a receipt."""
    def one(item):
        ticker, source = item
        try:
            url = source.get('url')
            if source['provider'] == 'schwab':
                page = fetch(source['page']).decode()
                href = re.search(r'href="([^"]*/SCHF_FundHoldings_[^"]+\.CSV)"', page)
                if not href:
                    raise ValueError('Official holdings download link missing')
                url = urllib.parse.urljoin(source['page'], href[1])
            receipt = save_snapshot(cache, ticker, source, fetch(url), url, checked_on)
            print(f"{ticker}: holdings {receipt['as_of']}; checked {receipt['checked_on']}")
        except (OSError, ValueError, KeyError, StopIteration) as error:
            cache.mkdir(parents=True, exist_ok=True)
            atomic_write(cache / (ticker + '.error.json'),
                         json.dumps(dict(attempted_on=checked_on.isoformat(), error=str(error))).encode())
            print(f'{ticker}: refresh failed; previous snapshot retained: {error}', file=sys.stderr)
            return False
        return True
    with ThreadPoolExecutor(max_workers=4) as pool:
        return dict(zip(sorted(sources), pool.map(one, sorted(sources.items()))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['view', 'refresh', 'import'])
    parser.add_argument('--plan', type=Path, default=None)
    parser.add_argument('--cache', type=Path, default=DEFAULT_CACHE)
    parser.add_argument('--as-of', type=date.fromisoformat, default=date.today())
    parser.add_argument('--symbol')
    parser.add_argument('--file', type=Path)
    parser.add_argument('--url')
    parser.add_argument('--composition-bundle', type=Path)
    args = parser.parse_args()
    args.cache = args.cache or cache_path()
    args.plan = args.plan or runtime.plan_path()
    sources = json.loads(runtime.private_file('MERRILLFRONT_FUND_SOURCES').read_text())
    policy = json.loads(runtime.private_file('MERRILLFRONT_EXPOSURE_POLICY').read_text())
    if args.command == 'view':
        bundle = json.loads(args.composition_bundle.read_text()) if args.composition_bundle else None
        print(json.dumps(view(args.plan, json.load(sys.stdin), args.cache, policy, sources, args.as_of,
                              composition_bundle=bundle), allow_nan=False))
    elif args.command == 'import':
        source = sources[args.symbol]
        if not args.file or not args.url or not args.url.startswith(source['page'].split('/products/')[0] + '/'):
            parser.error('import requires --symbol, --file, and the official --url')
        print(json.dumps(save_snapshot(args.cache, args.symbol, source, args.file.read_bytes(), args.url, args.as_of)))
    elif not all(refresh(args.cache, sources, args.as_of, download).values()):
        sys.exit(1)


if __name__ == '__main__':
    main()
