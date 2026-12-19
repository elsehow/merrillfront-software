"""Carry existing provisional CAD basis into a newer IBKR Flex report.

This refreshes observed holdings, not the model's tax-year opening date or
income estimates. Corporate actions require explicit sourced rules; broker US
allocation weights are a planning proxy, not a determination of Canadian tax.
"""
from __future__ import annotations

from collections import defaultdict
import copy
from decimal import Decimal as D

from activity import previous_lots, sha


def dec(value):
    value = D(str(value))
    if not value.is_finite():
        raise ValueError('Non-finite lot or basis amount')
    return value


def identity(row):
    # Existing activity-derived snapshots retain dates but round USD costs to
    # cents. Flex reports carry more cost precision. Never match on row order.
    return (row['Symbol'], dec(row['Quantity']),
            dec(row['CostBasisMoney']).quantize(D('.01')),
            row['OpenDateTime'][:8], row['HoldingPeriodDateTime'][:8])


def reconcile(document, previous, current, rules, previous_date, current_date):
    old, new = previous_lots(previous), previous_lots(current)
    if document['lots_sha256'] != sha(previous) or len(document['lots']) != len(old):
        raise ValueError('Source basis hash/count does not match pinned positions')
    for i, (row, entry) in enumerate(zip(old, document['lots'], strict=True)):
        if entry['row'] != i or entry['symbol'] != row['Symbol']:
            raise ValueError('Source basis row/symbol mismatch')
        amounts = entry['cad_per_usd']
        low, value, high = [dec(amounts[k]) for k in ('low', 'value', 'high')]
        if not 0 <= low <= value <= high or not amounts['provenance'].strip():
            raise ValueError('Invalid source basis interval or provenance')
    for row in old + new:
        if dec(row['PositionValue']) <= 0 or dec(row['CostBasisMoney']) < 0:
            raise ValueError('Non-positive market value or negative cost needs review')
        identity(row)

    old_groups, new_groups = defaultdict(list), defaultdict(list)
    for i, row in enumerate(old):
        old_groups[identity(row)].append(i)
    for j, row in enumerate(new):
        new_groups[identity(row)].append(j)
    for key, indices in old_groups.items():
        if key not in new_groups:
            continue
        if len(indices) != len(new_groups[key]):
            raise ValueError(f'Ambiguous lot multiplicity: {key}')
        # Brokers can emit indistinguishable duplicate lots. They may be paired
        # in any order only when every old CAD cost/bound is also identical.
        for k in ('value', 'low', 'high'):
            costs = [dec(document['lots'][i]['cad_per_usd'][k]) * dec(old[i]['PositionValue'])
                     for i in indices]
            if max(costs) - min(costs) > D('.00000001'):
                raise ValueError(f'Ambiguous duplicate basis: {key}')

    available = set(range(len(new)))
    assignments = {}
    audit = []
    unmatched = []
    for i, row in enumerate(old):
        candidates = [j for j in new_groups.get(identity(row), []) if j in available]
        if candidates:
            j = candidates[0]
            available.remove(j)
            assignments[j] = (i, D(1), '')
        else:
            unmatched.append(i)

    for i in unmatched:
        row = old[i]
        matches = []
        for rule in rules:
            if not (previous_date < str(rule['effective_date']) <= current_date
                    and rule['parent'] == row['Symbol']):
                continue
            if (rule['method'] != 'broker_us_cost_weights_provisional_cad'
                    or not rule['source'].startswith('https://')
                    or not rule['provenance'].strip()):
                raise ValueError('Corporate action requires a sourced provisional allocation rule')
            children = []
            for symbol, ratio in rule['outputs'].items():
                candidates = [j for j in available
                              if new[j]['Symbol'] == symbol
                              and dec(new[j]['Quantity']) == dec(row['Quantity']) * dec(ratio)
                              and identity(new[j])[3:] == identity(row)[3:]]
                if len(candidates) != 1:
                    break
                children.append(candidates[0])
            else:
                total = sum((dec(new[j]['CostBasisMoney']) for j in children), D(0))
                if total > 0 and abs(total - dec(row['CostBasisMoney'])) <= D('.005'):
                    matches.append((rule, children, total))
        if len(matches) != 1:
            raise ValueError(f'Unexplained or ambiguous changed lot: {identity(row)}; '
                             'no unique sourced action conserves quantity, dates and US cost')
        rule, children, total = matches[0]
        for j in children:
            available.remove(j)
            assignments[j] = (i, dec(new[j]['CostBasisMoney']) / total,
                              f" Provisional CAD allocation using broker US cost weights; "
                              f"{rule['provenance']} Source: {rule['source']}")
        audit.append({'source_row': i, 'output_rows': children,
                      'parent': rule['parent'], 'source': rule['source'],
                      'method': rule['method']})
    if available:
        raise ValueError(f'Unexplained new lots: {[identity(new[j]) for j in sorted(available)]}')

    result = copy.deepcopy(document)
    result['lots_sha256'] = sha(current)
    result['provenance'] += (f' Holdings refreshed {previous_date} to {current_date}; '
                             'absolute CAD basis and stress totals preserved. '
                             'Tax-year opening date remains unchanged.')
    entries = []
    totals_before = {k: D(0) for k in ('value', 'low', 'high')}
    totals_after = dict(totals_before)
    for row, entry in zip(old, document['lots'], strict=True):
        for k in totals_before:
            totals_before[k] += dec(entry['cad_per_usd'][k]) * dec(row['PositionValue'])
    for j, row in enumerate(new):
        i, weight, note = assignments[j]
        amount = copy.deepcopy(document['lots'][i]['cad_per_usd'])
        for k in totals_before:
            absolute = dec(amount[k]) * dec(old[i]['PositionValue']) * weight
            amount[k] = float(absolute / dec(row['PositionValue']))
            totals_after[k] += dec(amount[k]) * dec(row['PositionValue'])
        amount['provenance'] += note
        entries.append({'row': j, 'symbol': row['Symbol'], 'cad_per_usd': amount})
    for k in totals_before:
        if abs(totals_before[k] - totals_after[k]) > D('.0001'):
            raise ValueError(f'CAD {k} total was not conserved')
    result['lots'] = entries
    return result, {'previous_positions_sha256': sha(previous),
                    'positions_sha256': sha(current), 'old_lots': len(old),
                    'new_lots': len(new), 'unchanged_lots': len(old) - len(unmatched),
                    'corporate_actions': audit,
                    'cad_totals_before': {k: str(v) for k, v in totals_before.items()},
                    'cad_totals_after': {k: str(v) for k, v in totals_after.items()}}
