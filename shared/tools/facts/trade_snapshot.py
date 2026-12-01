#!/usr/bin/env python3
"""Stage a private household opening snapshot for exact proposed-trade scoring.

Uses the existing opening ledger, forecast intervals and verified Flex bundle.
Never edits the source plan or treats estimated payroll/withholding as observed.
"""
from __future__ import annotations
import argparse
import copy
import datetime as dt
import json
import hashlib
from pathlib import Path
import yaml
from opening import PlanLoader, rebase_references
from flex import verify_bundle


def input_revision(plan_path):
    """Content identity of the plan, referenced facts, and complete Flex bundle."""
    seen = {}
    def visit(path):
        path = path.resolve()
        if path in seen:
            return
        raw = path.read_bytes()
        seen[path] = hashlib.sha256(raw).hexdigest()
        if path.suffix in ('.yaml', '.yml'):
            def refs(node):
                if isinstance(node, dict):
                    for key, value in node.items():
                        if key in ('lots_file', 'opening_basis_file', 'template', 'lifecycle') and isinstance(value, str):
                            visit(path.parent/value)
                        else:
                            refs(value)
                elif isinstance(node, list):
                    for value in node:
                        refs(value)
            refs(yaml.load(raw, Loader=PlanLoader))
        if path.name.endswith('.positions.csv'):
            manifest = path.with_name(path.name.replace('.positions.csv', '.activity.json'))
            if manifest.exists():
                visit(manifest)
                for entry in json.loads(manifest.read_text())['files'].values():
                    visit(manifest.parent/entry['path'])
    visit(plan_path)
    return hashlib.sha256(json.dumps(sorted((str(p),h) for p,h in seen.items())).encode()).hexdigest()


def amount(value, provenance):
    return dict(value=value, low=value, high=value, provenance=provenance)


def prepare(plan_path, account_name, as_of, output):
    source = yaml.load(plan_path.read_text(), Loader=PlanLoader)
    plan = copy.deepcopy(source)
    old = dt.date.fromisoformat(str(plan['evaluation_date']))
    new = dt.date.fromisoformat(as_of)
    if not old <= new or old.year != new.year:
        raise ValueError('Opening estimates can advance only within the same tax year; reconcile annual ledgers first')
    opening = plan['opening_tax_year']
    if str(opening['as_of']) != str(old):
        raise ValueError('Opening tax year and household date disagree')
    account = next(a for a in plan['accounts'] if a['name'] == account_name)
    positions = plan_path.parent / account['lots_file']
    manifest = positions.with_name(positions.name.replace('.positions.csv', '.activity.json'))
    report = verify_bundle(manifest)
    if not old.year == dt.date.fromisoformat(report['period_start']).year or not dt.date.fromisoformat(report['report_date']) <= new:
        raise ValueError('Report and opening snapshot use incompatible tax periods')
    fx = float(report['cad_usd'])
    # Advance the authored remaining-pay forecast, preserving the known role
    # change embedded in it. Re-prorating an entire annual salary would erase it.
    end = dt.date(old.year + 1, 1, 1)
    elapsed = (new-old).days / (end-old).days
    for stream in plan.get('income', []):
        name = stream['name']
        remaining = opening['remaining_income'].get(name)
        if remaining is None or elapsed == 0:
            continue
        consumed = {k: remaining[k]*elapsed for k in ('value', 'low', 'high')}
        for k in consumed:
            remaining[k] -= consumed[k]
        note = f'Estimated accrual from {old} to {new} from existing remaining-pay forecast; actual pay/paid-date FX unavailable'
        remaining['provenance'] += '; ' + note
        character = stream.get('tax_character', 'ordinary_interest')
        if character == 'tax_free':
            continue
        matches = [i for i in opening['income'] if i['member'] == stream['member'] and i['tax_character'] == character]
        if len(matches) != 1:
            raise ValueError(f'Cannot unambiguously advance opening income for {name}')
        entry = matches[0]
        for currency, factor in (('usd', fx if stream.get('currency') == 'cad' else 1),
                                 ('cad', 1 if stream.get('currency') == 'cad' else 1/fx)):
            for k, value in consumed.items():
                entry[currency][k] += value*factor
            entry[currency]['provenance'] += '; ' + note
    owner = account['owner']
    for character, field in (('stcg', 'reported_short_term'), ('ltcg', 'reported_long_term')):
        entries = [i for i in opening['income'] if i['member'] == owner and i['tax_character'] == character]
        if len(entries) != 1 or 'IBKR' not in entries[0]['usd']['provenance']:
            raise ValueError('Broker gain replacement requires uniquely attributed IBKR opening entries')
        entries[0]['usd'] = amount(float(report[field]), f'Verified IBKR Flex {report["report_date"]}: {field}; replaces prior broker opening amount')
    # The existing ledger explicitly identifies dividends and broker interest.
    # Character of dividends is still provisional: retain its ordinary proxy.
    cash = report['cash_report']
    interest = sum(float(row['Broker Interest Paid and Received'])*(fx if currency == 'CAD' else 1)
                   for currency, row in cash.items() if currency in ('USD', 'CAD'))
    for token, value in (('dividend', float(report['dividend_cash'])), ('broker interest', interest)):
        entries = [i for i in opening['income'] if i['member'] == owner and i['tax_character'] == 'ordinary_interest'
                   and ('IBKR' in i['usd']['provenance'] or 'activity statement' in i['usd']['provenance'].lower())
                   and token in i['usd']['provenance'].lower()]
        if len(entries) != 1:
            raise ValueError(f'Cannot identify the previous IBKR {token} opening entry')
        entries[0]['usd'] = amount(value, f'IBKR {token} from verified Flex {report["report_date"]}; dividend qualification remains provisional')
        entries[0]['cad'] = amount(value/fx, f'Estimated IBKR {token} translated at report-end FX, not payment-date FX')
    plan['evaluation_date'] = new
    opening['as_of'] = new
    opening['provenance'] += f'; trade comparison staged {new}; payroll accruals estimated; existing tax-prepayment uncertainty retained'
    output.mkdir(parents=True, exist_ok=True)
    rebase_references(plan, plan_path, output)
    # Only the valuation anchor date changes here. Native acquisition costs and
    # source-lot bytes are carried forward unchanged, never reset to current FMV.
    for a in plan['accounts']:
        if a.get('opening_basis_file'):
            path = output / a['opening_basis_file']
            basis = yaml.load(path.read_text(), Loader=PlanLoader)
            basis['as_of'] = new
            basis['provenance'] += f'; native costs carried unchanged from {old} into comparison snapshot {new}'
            path.write_text(yaml.safe_dump(basis, sort_keys=False))
        elif a.get('opening_basis'):
            a['opening_basis']['as_of'] = new
    path = output/'household.yaml'
    path.write_text(yaml.safe_dump(plan, sort_keys=False, allow_unicode=True))
    limitations = [
        f'Household snapshot advanced from {old} to {new}; employment income accrued from existing forecasts, not actual pay records.',
        'Unknown tax withholding/prepayments retain the authored reference estimates and uncertainty ranges; no new verified credit is assumed.',
        'Canadian realized gains/bases remain provisional; dividend qualification and payment-date FX remain unresolved.',
        'Other-account balances are carried from the household plan; only the selected brokerage account receives current quote marks.',
        'Reference estimates only; uncertainty ranges are retained as inputs, not sampled or presented as confidence intervals.',
        f'Broker activity is observed through {report["report_date"]}; assumes no subsequent unimported trades or cash movements.',
    ]
    return dict(plan=str(path), source_date=str(old), as_of=str(new), report_date=report['report_date'], limitations=limitations)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--account')
    parser.add_argument('--as-of')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--fingerprint', action='store_true')
    args = parser.parse_args()
    if args.fingerprint:
        print(json.dumps(input_revision(args.plan)))
    else:
        if not all((args.account, args.as_of, args.output)):
            parser.error('--account, --as-of and --output are required when staging')
        print(json.dumps(prepare(args.plan, args.account, args.as_of, args.output)))
