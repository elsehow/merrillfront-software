#!/usr/bin/env python3
"""Build provisional opening basis from local public price/FX downloads.

This tool makes no network requests. Supply Yahoo chart JSON (close, never
adjclose) and Bank of Canada Valet FXUSDCAD JSON. It never changes broker data.
Use --proxy-only while ticker-specific history is unavailable. The proxy year
and Canadian basis date must be supplied explicitly; neither is a tax finding.
"""
from __future__ import annotations
import argparse
import csv
import datetime as dt
import hashlib
import io
import json
import math
from pathlib import Path
import yaml


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def prices(path, expected_symbol):
    document = json.loads(path.read_text())
    result = document['chart']['result'][0]
    if result['meta'].get('symbol') != expected_symbol:
        raise ValueError(f'{path}: quote identity differs from {expected_symbol}')
    if result['meta']['currency'] != 'USD':
        raise ValueError(f'{path}: historical price is not USD')
    close = result['indicators']['quote'][0]['close']
    series = {}
    for stamp, value in zip(result['timestamp'], close, strict=True):
        if value is None:
            continue
        if not math.isfinite(value) or value <= 0:
            raise ValueError(f'{path}: invalid close')
        day = dt.datetime.fromtimestamp(stamp, dt.timezone.utc).date().isoformat()
        series[day] = value
    if not series:
        raise ValueError(f'{path}: no prices')
    return series

def amount(value, bounds, provenance):
    low, high = min(bounds), max(bounds)
    if not all(math.isfinite(x) and x >= 0 for x in (low, value, high)) or not low <= value <= high:
        raise ValueError('invalid provisional basis interval')
    return dict(value=value, low=low, high=high, provenance=provenance)

def build(args):
    basis_date = dt.date.fromisoformat(args.ca_basis_date).isoformat()
    if not 1900 <= args.us_proxy_year <= dt.date.fromisoformat(args.as_of).year:
        raise ValueError('US proxy year must be no later than the opening year')
    if basis_date >= args.as_of:
        raise ValueError('Canadian basis date must precede the opening date')
    basis_month = basis_date[:7] + '-'
    sources = args.sources
    vt_path = sources / 'VT-price-history.json'
    fx_path = sources / 'boc-usdcad.json'
    vt = prices(vt_path, 'VT')
    fx = {r['d']: float(r['FXUSDCAD']['v']) for r in json.loads(fx_path.read_text())['observations'] if 'FXUSDCAD' in r}
    if not fx or any(not math.isfinite(v) or v <= 0 for v in fx.values()):
        raise ValueError('historical FX must be finite and positive')
    def rate(day):
        available = [d for d in fx if d <= day]
        if not available:
            raise ValueError(f'no historical FX at {day}')
        selected = max(available)
        if (dt.date.fromisoformat(day) - dt.date.fromisoformat(selected)).days > 4:
            raise ValueError(f'stale historical FX at {day}')
        return fx[selected]
    # The ledger opens at the start of as_of; that day's close is future data.
    dt.date.fromisoformat(args.as_of)
    mark_date = max(d for d in vt if d < args.as_of)
    if (dt.date.fromisoformat(args.as_of) - dt.date.fromisoformat(mark_date)).days > 4:
        raise ValueError('VT opening mark is stale')
    current = vt[mark_date]
    year = {d: p for d, p in vt.items() if d.startswith(f'{args.us_proxy_year}-')}
    may = {d: p for d, p in vt.items() if d.startswith(basis_month)}
    if not year or basis_date not in may:
        raise ValueError('required proxy-year/basis-month history missing')
    us_day = min(year)
    common = f'VT split-adjusted close (not dividend-adjusted); opening mark {mark_date}; Yahoo source SHA256 {sha(vt_path)}'
    proxy = dict(as_of=args.as_of, provenance=(
        'Provisional broad global-equity proxy because no security roster is available. '
        f'US: first trading day of {args.us_proxy_year}; CAD: explicitly declared {basis_date}. '
        'Ranges vary dates within those periods only; they are not conservative tax bounds '
        'or confidence intervals. Holding periods and reinvested distributions are not reconstructed.'),
        equity=dict(
            us_per_usd=amount(year[us_day]/current, [v/current for v in year.values()], f'{common}; US convention {us_day}'),
            cad_per_usd=amount(may[basis_date]*rate(basis_date)/current, [v*rate(d)/current for d,v in may.items()], f'{common}; CAD convention {basis_date}; transaction-date BoC FXUSDCAD, source SHA256 {sha(fx_path)}')))
    documents = {'equity-proxy.yaml': proxy}
    exceptions_path = getattr(args, 'exceptions', None)
    exceptions = yaml.safe_load(exceptions_path.read_text()) if exceptions_path else {}
    if not isinstance(exceptions, dict):
        raise ValueError('exceptions must be a symbol mapping')
    exception_used, exception_market = set(), 0.0
    if not args.proxy_only:
        raw = args.lots.read_text()
        lines = raw.splitlines()
        header = next(i for i,l in enumerate(lines) if l.split(',')[0].strip('"') == 'Symbol')
        rows = [r for r in csv.DictReader(io.StringIO('\n'.join(lines[header:]))) if r.get('AssetClass') == 'STK' and float(r['PositionValue']) > 0]
        costs = []
        for i, row in enumerate(rows):
            day = dt.datetime.strptime(row['OpenDateTime'][:8], '%Y%m%d').date().isoformat()
            symbol = row['Symbol']
            value = float(row['PositionValue'])
            if symbol in exceptions and day <= basis_date:
                spec = exceptions[symbol]
                if spec.get('method') != 'reported_us_cost_at_fx' or not spec.get('provenance', '').strip():
                    raise ValueError(f'{symbol}: unsupported or unsourced exception')
                fx_rate = rate(str(spec['fx_date']))
                high_multiple = spec['high_market_multiple']
                if not math.isfinite(high_multiple) or high_multiple <= 0:
                    raise ValueError(f'{symbol}: invalid exception stress magnitude')
                base = float(row['CostBasisMoney']) * fx_rate / value
                high = max(base, high_multiple * fx_rate)
                estimate = amount(base, [0.0, high],
                    f"Explicit corporate-action proxy: reported allocated US cost times {spec['fx_date']} BoC FX. "
                    f"Stress from zero to max(reference, {high_multiple} times opening market value at this FX); "
                    f"not date bounds or reconstructed Canadian ACB. {spec['provenance']} "
                    f"Exception source SHA256 {sha(exceptions_path)}; BoC SHA256 {sha(fx_path)}")
                exception_used.add(symbol)
                exception_market += value
            elif day > basis_date:
                if day >= args.as_of:
                    raise ValueError(f'{symbol}: acquisition is not before opening date')
                base = float(row['CostBasisMoney']) * rate(day) / value
                estimate = amount(base, [base], f'Post-basis-date acquisition {day}: actual reported US cost times historical BoC FX. Proxy for CAD ACB; not adjusted for distinct Canadian anti-loss rules. BoC source SHA256 {sha(fx_path)}')
            else:
                quote_file = sources / 'native-history' / (symbol.replace(' ', '-') + '.json')
                history = {d:p for d,p in prices(quote_file, symbol.replace(' ', '-')).items() if d.startswith(basis_month)}
                if basis_date not in history:
                    raise ValueError(f'{symbol}: required basis-date quote missing; explicit source correction needed')
                quantity = float(row['Quantity'])
                values = [quantity*p*rate(d)/value for d,p in history.items()]
                base = quantity*history[basis_date]*rate(basis_date)/value
                estimate = amount(base, values, f'{basis_date} split-adjusted USD close times current units and date-specific BoC FX. Basis-month trading-date range only. Yahoo source SHA256 {sha(quote_file)}; BoC SHA256 {sha(fx_path)}')
            costs.append(dict(row=i, symbol=symbol, cad_per_usd=estimate))
        if exception_used != set(exceptions):
            raise ValueError(f'unused exception symbols: {sorted(set(exceptions) - exception_used)}')
        documents['ibkr-native-cad.yaml'] = dict(as_of=args.as_of,
            provenance=f'Provisional CAD basis: explicitly declared {basis_date} prices and BoC FX for earlier lots; reported US cost at acquisition FX for later lots. Explicit corporate-action exceptions use reported allocated US costs at stated FX with wide authored stresses. Exact Canadian ACB adjustments and immigration exceptions are unresolved. Imported US costs remain unchanged.',
            lots_sha256=sha(args.lots), lots=costs)
    # Compute and validate everything before publishing any output.
    args.out.mkdir(parents=True, exist_ok=True)
    for name, doc in documents.items():
        (args.out / name).write_text(yaml.safe_dump(doc, sort_keys=False, allow_unicode=True))
    print(json.dumps({'written': list(documents), 'opening_mark_date': mark_date,
        'us_proxy_date': us_day, 'ca_convention_date': basis_date,
        'exception_symbols': sorted(exception_used), 'exception_market_usd': exception_market,
        'limitations': 'Date sensitivities plus explicit corporate-action stresses; not reconstructed tax records or guaranteed conservative bounds.'}, indent=2))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources', type=Path, required=True)
    parser.add_argument('--lots', type=Path)
    parser.add_argument('--exceptions', type=Path, help='Explicit symbol-specific corporate-action proxies; no automatic missing-quote fallback')
    parser.add_argument('--as-of', required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--proxy-only', action='store_true')
    parser.add_argument('--us-proxy-year', type=int, required=True)
    parser.add_argument('--ca-basis-date', required=True, help='Explicit deemed-acquisition date; confirm tax treatment separately')
    args = parser.parse_args()
    if not args.proxy_only and args.lots is None:
        parser.error('--lots is required unless --proxy-only')
    build(args)

if __name__ == '__main__':
    main()
