"""Create and project an entirely invented composition bundle, without network.

VT is only a policy label here. These weights are independently invented, not
observations of VT or evidence for any investment decision.
"""
import argparse
from datetime import date
import json
from pathlib import Path

from tools.facts.compositions import Store
from tools.trades.composition import paper, project
from tools.trades.composition_report import render


def create(destination, binary):
    destination = Path(destination)
    destination.mkdir(parents=True, exist_ok=False)
    today = date(2026, 10, 5)
    source = dict(provider='vanguard', page='https://example.invalid/invented',
        url='https://example.invalid/invented.json', min_published_weight=1, max_turnover=.25)
    catalog = dict(schema_version=1, sources={'VT': source, 'INVENTED_FUND': dict(source)},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40}))
    store = Store(destination / 'store', catalog)
    for symbol, weights in [('VT', (60, 40)), ('INVENTED_FUND', (20, 80))]:
        rows = [dict(holdingName=name, ticker=ticker, cusip=cusip, country=country, percentOfFunds=weight)
                for name, ticker, cusip, country, weight in [
                    ('Invented Company A', 'INVENTED_A', '123456101', 'US', weights[0]),
                    ('Invented Company B', 'INVENTED_B', '654321101', 'JP', weights[1])]]
        raw = json.dumps({'latestEffectiveDate': '2026-10-01', '2026-10-01': {'equity': rows}}).encode()
        (destination / (symbol + '.json')).write_bytes(raw)
        store.ingest(symbol, raw, today)
    bundle = store.freeze(['VT', 'INVENTED_FUND'], today)
    portfolio = dict(target_fund='VT', target_basis='published_stock_only_v1',
        identity_basis='provider_and_estimated_v1',
        paper_policy=dict(candidate_symbols=['INVENTED_A', 'INVENTED_FUND', 'VT'],
            step_usd='10', max_transfer_usd='100', max_one_way_turnover='0.1',
            min_squared_drift_improvement='0', evaluation_limit=100, invented_zero_tax_zero_costs=True),
        allocation=dict(equity='0.7', bond='0.2', reit='0', cash='0.1'),
        direct_rows=[dict(name='Invented Company A', ticker='INVENTED_A', cusip='123456101', country='US')],
        holdings=[dict(symbol=s, asset_class=c, value_usd=v) for s, c, v in [
            ('INVENTED_A', 'Equity', '300'), ('INVENTED_FUND', 'Equity', '400'),
            ('INVENTED_BONDS', 'Bond', '200'), ('USD', 'Cash', '100')]])
    result = project(bundle, portfolio['holdings'], portfolio['direct_rows'], portfolio['allocation'],
                     binary=binary, today=today, target_fund=portfolio['target_fund'], target_basis=portfolio['target_basis'],
                     identity_basis=portfolio['identity_basis'])
    exercise = paper(bundle, portfolio['holdings'], portfolio['direct_rows'], portfolio['allocation'],
                     portfolio['paper_policy'], binary=binary, today=today, target_fund=portfolio['target_fund'],
                     identity_basis=portfolio['identity_basis'])
    for name, packet in [('projection', result), ('paper', exercise)]:
        (destination / (name + '.md')).write_text(render(packet))
    for name, value in [('catalog', catalog), ('bundle', bundle), ('portfolio', portfolio),
                        ('projection', result), ('paper', exercise)]:
        (destination / (name + '.json')).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--destination', type=Path, required=True)
    parser.add_argument('--binary', type=Path, required=True)
    args = parser.parse_args()
    result = create(args.destination, args.binary)
    print(json.dumps(result['projection'], indent=2))


if __name__ == '__main__':
    main()
