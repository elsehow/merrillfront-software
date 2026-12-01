#!/usr/bin/env python3
"""Refresh monthly adjusted closes for reported stocks and VT; local, ignored data.

Only symbols go to Yahoo Finance. No balances, quantities, basis or account IDs.
The series is for exploratory calibration; current survivors cannot establish a
survivorship-free delisting model. Failed/short histories remain explicit.
"""
import argparse
from datetime import date
import hashlib
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]


def refresh(plan_path, output, today):
    import yaml
    import yfinance as yf
    from opening import PlanLoader
    from flex import security_positions
    plan=yaml.load(plan_path.read_text(),Loader=PlanLoader)
    symbols=set()
    for account in plan['accounts']:
        if account.get('lots_file'):
            path=plan_path.parent/account['lots_file']
            _,rows=security_positions(path.with_name(path.name.replace('.positions.csv','.activity.json')))
            symbols.update(r['symbol'] for r in rows if r['subCategory'] in ('COMMON','REIT') and r['listingExchange']!='VALUE')
    symbols.add('VT')
    aliases={s:s.replace(' ','-').replace('.','-') for s in sorted(symbols)}
    output.parent.mkdir(parents=True,exist_ok=True)
    cache=output.parent/'yahoo-cache';cache.mkdir(exist_ok=True)
    yf.set_tz_cache_location(str(cache))
    end=today.replace(day=1)
    start=end.replace(year=end.year-7)
    previous=json.loads(output.read_text()) if output.exists() else {}
    series=previous.get('prices',{}) if previous.get('checked_on')==today.isoformat() else {}
    for symbol in sorted(symbols,key=lambda s:(s!='VT',s)):
        if series.get(symbol):continue
        alias=aliases[symbol]
        try:
            data=yf.Ticker(alias).history(start=start.isoformat(),end=end.isoformat(),
                interval='1mo',auto_adjust=True,timeout=25,raise_errors=True)
            series[symbol]={str(index.date()):float(value) for index,value in data['Close'].dropna().items()
                            if value>0 and index.date()<end}
        except Exception as error:
            series[symbol]={}
            print(f'{symbol}: {type(error).__name__}',file=sys.stderr)
    result=dict(schema_version=1,source='Yahoo Finance via yfinance',library_version=yf.__version__,
                checked_on=today.isoformat(),start=start.isoformat(),end_exclusive=end.isoformat(),
                price_convention='Monthly adjusted closes; completed months only; dividends/splits adjusted by provider',
                aliases=aliases,prices=series)
    output.write_text(json.dumps(result,allow_nan=False))
    output.with_suffix('.sha256').write_text(hashlib.sha256(output.read_bytes()).hexdigest()+'\n')
    print(json.dumps(dict(symbols=len(symbols),missing=[s for s,v in series.items() if not v],
                         fewer_than_61_prices=[s for s,v in series.items() if len(v)<61])))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan',type=Path,required=True)
    parser.add_argument('--output',type=Path,default=ROOT/'data/security-risk/history.json')
    args=parser.parse_args();refresh(args.plan,args.output,date.today())
