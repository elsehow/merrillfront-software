"""Descriptive audit tables; native goal-diff remains the decision authority.

Dollar changes below are undiscounted diagnostics, not willingness to pay,
certainty equivalents, or a second ranking rule.
"""
import csv
from collections import defaultdict
import json
import math
from pathlib import Path
import statistics
import sys


def distribution(values):
    ordered = sorted(values)
    def q(p):
        pos = p * (len(ordered) - 1)
        lo = int(pos)
        return ordered[lo] + (ordered[min(lo + 1, len(ordered)-1)] - ordered[lo]) * (pos-lo)
    return dict(mean=statistics.mean(ordered), median=q(.5), p05=q(.05), p95=q(.95),
                min=ordered[0], max=ordered[-1], negative=sum(x < -1e-8 for x in ordered),
                positive=sum(x > 1e-8 for x in ordered), n=len(ordered))


def assessed_tax(row):
    """Read native-valued assessments; Python does no tax or price conversion."""
    accounting = row.get('accounting', 'legacy_real')
    names = ('us_remaining_usd', 'ca_remaining_usd', 'ftc_usd')
    if accounting == 'source_date_nominal':
        source = ('assessed_us_real_usd', 'assessed_ca_real_usd', 'ftc_real_usd')
    elif accounting == 'legacy_real':
        source = names
    else:
        raise ValueError('Unknown annual tax accounting contract')
    values = {key: float(row[value]) for key, value in zip(names, source)}
    if not all(math.isfinite(value) for value in values.values()):
        raise ValueError('Nonfinite native tax assessment')
    return accounting, values


def summarize(root):
    root = Path(root)
    if (root/'INVALIDATED.json').exists():
        raise ValueError('This audit was invalidated; rerun with the corrected model')
    receipt = json.loads((root/'receipt.json').read_text())
    a, b = receipt['reference'], receipt['candidate']
    result = dict(reference=a, candidate=b, delta='candidate minus reference', runs=[],
                  study=dict(predeclared_paths=receipt['predeclared_paths'],
                             completed_paths=[run['paths'] for run in receipt['runs']],
                             complete=[run['paths'] for run in receipt['runs']] == receipt['predeclared_paths'],
                             interruption=receipt.get('interruption'),
                             executable_sha256=receipt['executable_sha256']),
                  scope='Diagnostic only. Dollar totals are undiscounted real modeled dollars, not utility or a trade price.')
    for run in receipt['runs']:
        folder=root/str(run['paths'])
        comparison=json.loads((folder/'comparison.json').read_text())
        outputs={row['opening_trade']['id']:row for row in map(json.loads,(folder/'score.jsonl').read_text().splitlines())}
        paths={label:{r['seed']:r for r in outputs[label]['per_path']} for label in (a,b)}
        if paths[a].keys()!=paths[b].keys():raise ValueError('Mismatched path rosters')
        seeds=list(paths[a])
        metrics={key:distribution([paths[b][s][key]-paths[a][s][key] for s in seeds])
                 for key in ('terminal_wealth','essential_shortfall','lifespan_months')}
        tax={label:{r['seed']:r['years'] for r in json.loads((folder/f'accounting/tax.{label}.json').read_text())}
             for label in (a,b)}
        year_deltas=defaultdict(list)
        total_taxes=[]
        for seed in seeds:
            ya,yb=({r['year']:r for r in tax[label][seed]} for label in (a,b))
            if ya.keys()!=yb.keys():raise ValueError('Mismatched settlement years')
            total=0
            for year in ya:
                kind_a, values_a = assessed_tax(ya[year])
                kind_b, values_b = assessed_tax(yb[year])
                if kind_a != kind_b:
                    raise ValueError('Mismatched annual tax accounting contracts')
                da = {key: values_b[key] - values_a[key] for key in values_a}
                da['net_household_tax_usd']=da['us_remaining_usd']+da['ca_remaining_usd']
                total+=da['net_household_tax_usd']
                year_deltas[year].append(da)
            total_taxes.append(total)
        metrics['lifetime_tax_remaining_usd']=distribution(total_taxes)
        cashflows={label:defaultdict(lambda:defaultdict(float)) for label in (a,b)}
        for label in (a,b):
            with (folder/f'accounting/trace.{label}.csv').open() as f:
                for row in csv.DictReader(f):
                    for key in ('essential_withdrawn','flex_withdrawn','disc_withdrawn','tax_debit'):
                        cashflows[label][int(row['seed'])][key]+=float(row[key])
        for key in ('essential_withdrawn','flex_withdrawn','disc_withdrawn','tax_debit'):
            metrics[key]=distribution([cashflows[b][s][key]-cashflows[a][s][key] for s in seeds])
        opening={}
        for label in (a,b):
            ledger=json.loads((folder/f'accounting/opening.{label}.json').read_text())
            opening[label]={key:sum(l[key] for l in ledger['lots']) for key in ('value_usd','basis_usd','basis_cad')}
            for currency in ('Usd','Cad'):
                opening[label]['realized_'+currency]=sum(l['amount'] for l in ledger['realized_income'] if l['currency']==currency)
        first=min(year_deltas)
        result['runs'].append(dict(**run, native_decision=comparison['decision'], goals=comparison['goals'],
            opening_delta={k:opening[b][k]-opening[a][k] for k in opening[a]}, metrics=metrics,
            first_tax_year=first, first_year_tax={k:distribution([d[k] for d in year_deltas[first]]) for k in year_deltas[first][0]},
            annual_net_tax=[dict(year=y,**distribution([d['net_household_tax_usd'] for d in rows])) for y,rows in sorted(year_deltas.items())]))
    return result


if __name__=='__main__':
    print(json.dumps(summarize(sys.argv[1]),indent=2,allow_nan=False))
