#!/usr/bin/env python3
"""Carry existing provisional CAD basis into a newer, archived IBKR Flex pair.

Dry run by default. --write publishes a versioned basis, audit, and plan pin.
This refreshes observed holdings/FX, not the model's tax-year opening date or
income estimates. Corporate actions require explicit sourced rules; broker US
allocation weights are a planning proxy, not a determination of Canadian tax.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import copy
from datetime import date
from decimal import Decimal as D
import json
from pathlib import Path
import re
import sys

import yaml

from activity import previous_lots, sha
from check import ROOT, parse_positions, parse_realized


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--account', required=True)
    parser.add_argument('--date', help='Archived export date; default newest pair')
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    plan_path = args.plan.resolve(strict=True)
    config = plan_path.parent
    text = plan_path.read_text()
    plan = yaml.safe_load(text)
    account = next(a for a in plan['accounts'] if a['name'] == args.account)
    previous = config / account['lots_file']
    previous_date = previous.name[:10]
    day = args.date or max(p.name[:10] for p in previous.parent.glob('*.positions.csv'))
    date.fromisoformat(day)
    if day == previous_date:
        print(f'Already pinned to {day}; no changes')
        return
    if day < previous_date:
        raise ValueError('Refusing to move the holdings snapshot backwards')
    current = previous.parent / f'{day}.positions.csv'
    realized = previous.parent / f'{day}.realized_ytd.csv'
    pos, rea = parse_positions(current), parse_realized(realized)
    if (pos['errors'] or rea['errors'] or pos['fx_dates'] != {day.replace('-', '')}
            or (rea['max_trade_date'] or '') > day.replace('-', '')):
        raise ValueError(f'Invalid dated export pair: {pos["errors"]}, {rea["errors"]}')
    for path in (previous, current):
        parsed = parse_positions(path)
        if parsed['errors'] or len(parsed['lots']) != len(previous_lots(path)):
            raise ValueError('Unsupported position rows (shorts/non-stock/zero quantities) need review')
    basis_path = config / account['opening_basis_file']
    rules_path = config / 'opening_basis/corporate_actions.yaml'
    rules = yaml.safe_load(rules_path.read_text())['actions']
    result, audit = reconcile(yaml.safe_load(basis_path.read_text()), previous, current,
                              rules, previous_date, day)
    output = config / f'opening_basis/ibkr-native-cad-{day}.yaml'
    audit_path = output.with_suffix('.audit.json')
    audit.update(source_basis=str(basis_path.relative_to(config)),
                 source_basis_sha256=sha(basis_path), rules_sha256=sha(rules_path),
                 rules=rules, previous_positions=str(previous.relative_to(config)),
                 positions=str(current.relative_to(config)),
                 evaluation_date=str(plan['evaluation_date']), holdings_date=day)
    basis_text = yaml.safe_dump(result, sort_keys=False, allow_unicode=True)
    text = text.replace(f'lots_file: {account["lots_file"]}',
                        f'lots_file: {current.relative_to(config)}', 1)
    text = text.replace(f'opening_basis_file: {account["opening_basis_file"]}',
                        f'opening_basis_file: {output.relative_to(config)}', 1)
    # Native CAD balances are authoritative; use the new export FX consistently.
    fx = pos['fx'][('CAD', 'USD')]
    for a in plan['accounts']:
        if a.get('currency') == 'cad' and 'native_balance' in a:
            balance = (dec(a['native_balance']) * fx).quantize(D('.01'))
            pattern = r'(- \{ name: ' + re.escape(a['name']) + r',[^\n]*?balance: )\d+(?:\.\d+)?'
            text, count = re.subn(pattern, lambda m: m[1] + str(balance), text)
            if count != 1:
                raise ValueError(f'Cannot safely rewrite CAD balance: {a["name"]}')
    print(json.dumps(audit, indent=2))
    if not args.write:
        print('Dry run; --write updates basis, plan pin and CAD conversions. Evaluation date stays fixed.')
        return
    if output.exists() or audit_path.exists():
        raise ValueError('Versioned output already exists; refusing to overwrite evidence')
    # Compute and validate everything first, publish the plan last. Old basis is
    # retained so a later audit can reconstruct every input to this refresh.
    output.write_text(basis_text)
    audit_path.write_text(json.dumps(audit, indent=2) + '\n')
    plan_path.write_text(text)
    print(f'Wrote {output} and updated household.yaml')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError, StopIteration) as error:
        sys.exit(f'Refresh stopped without guessing: {error}')
