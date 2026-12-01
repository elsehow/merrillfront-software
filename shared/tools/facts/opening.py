#!/usr/bin/env python3
"""Audit the opening ledger and emit deterministic uncertainty stress plans.

No tax advice or probability model: endpoints are authored planning assumptions.
No network access and no modification of the canonical plan.
"""
from __future__ import annotations

import argparse
import copy
import json
import hashlib
import shutil
import math
import re
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]


class PlanLoader(yaml.SafeLoader):
    """Match the engine's YAML booleans: bare on/off are strings."""
    yaml_implicit_resolvers = copy.deepcopy(yaml.SafeLoader.yaml_implicit_resolvers)


for initial, resolvers in PlanLoader.yaml_implicit_resolvers.items():
    PlanLoader.yaml_implicit_resolvers[initial] = [
        (tag, regex) for tag, regex in resolvers if tag != 'tag:yaml.org,2002:bool'
    ]
PlanLoader.add_implicit_resolver('tag:yaml.org,2002:bool',
    re.compile(r'^(?:true|false|True|False|TRUE|FALSE)$'), list('tTfF'))


def amounts(opening):
    for index, income in enumerate(opening['income']):
        for currency in ('usd', 'cad'):
            yield f'income[{index}].{currency}', 'income', income[currency]
    yield 'tax_paid_usd', 'paid', opening['tax_paid_usd']
    for member, amount in opening['tax_paid_cad'].items():
        yield f'tax_paid_cad.{member}', 'paid', amount
    for stream, amount in opening['remaining_income'].items():
        yield f'remaining_income.{stream}', 'remaining', amount


def rebase_references(variant, plan_path, output_dir):
    """Stage exact referenced bytes inside each generated plan's allowed root."""
    output_dir = output_dir.resolve()
    assets = output_dir / 'assets'
    assets.mkdir(parents=True, exist_ok=True)
    def stage(reference):
        source = (plan_path.resolve().parent / reference).resolve()
        manifest = source.with_name(source.name.replace('.positions.csv', '.activity.json'))
        if source.name.endswith('.positions.csv') and (
                'broker_reports' in source.parts
                or (manifest.exists() and json.loads(manifest.read_text()).get('schema_version') == 2)):
            # A study needs the entire source-bound read model, with its original
            # dated filenames. Copying/renaming just the CSV severs its evidence.
            from flex import verify_bundle
            report = verify_bundle(manifest)
            digest = hashlib.sha256(manifest.read_bytes()).hexdigest()[:16]
            destination = assets / 'broker_reports' / digest
            destination.mkdir(parents=True, exist_ok=True)
            for entry in report['files'].values():
                shutil.copyfile(manifest.parent / entry['path'], destination / entry['path'])
            shutil.copyfile(manifest, destination / manifest.name)
            verify_bundle(destination / manifest.name)
            return str((destination / source.name).relative_to(output_dir))
        digest = hashlib.sha256(source.read_bytes()).hexdigest()[:16]
        destination = assets / f'{digest}-{source.name}'
        shutil.copyfile(source, destination)
        return str(destination.relative_to(output_dir))
    for account in variant.get('accounts', []):
        for field in ('lots_file', 'opening_basis_file'):
            if account.get(field):
                account[field] = stage(account[field])
    if variant.get('children'):
        variant['children']['template'] = stage(variant['children']['template'])
    def stage_lifecycles(node):
        if isinstance(node, dict):
            for key, value in node.items():
                if key == 'lifecycle' and isinstance(value, str):
                    node[key] = stage(value)
                else:
                    stage_lifecycles(value)
        elif isinstance(node, list):
            for value in node:
                stage_lifecycles(value)
    stage_lifecycles(variant)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path)
    args = parser.parse_args()
    plan = yaml.load(args.plan.read_text(), Loader=PlanLoader)
    opening = plan['opening_tax_year']
    if opening['as_of'] != plan['evaluation_date']:
        parser.error('opening date differs from evaluation date')
    audit = []
    for name, kind, amount in amounts(opening):
        values = [amount[k] for k in ('low', 'value', 'high')]
        if not all(isinstance(v, (int, float)) and math.isfinite(v) for v in values):
            parser.error(f'{name}: amounts must be finite')
        if values != sorted(values) or not amount['provenance'].strip():
            parser.error(f'{name}: invalid interval or absent provenance')
        audit.append(dict(field=name, kind=kind, **amount))
    written = []
    if args.output_dir:
        args.output_dir.mkdir(parents=True, exist_ok=True)
        for scenario in ('reference', 'tax_cash_adverse', 'tax_cash_favorable'):
            variant = copy.deepcopy(plan)
            for _, kind, amount in amounts(variant['opening_tax_year']):
                if scenario != 'reference':
                    # Past income changes only the outstanding tax bill;
                    # future pay and already-paid tax change available cash.
                    higher = (kind == 'income') == (scenario == 'tax_cash_adverse')
                    amount['value'] = amount['high' if higher else 'low']
            rebase_references(variant, args.plan, args.output_dir)
            path = args.output_dir / f'{scenario}.yaml'
            path.write_text(yaml.safe_dump(variant, sort_keys=False, allow_unicode=True))
            if yaml.load(path.read_text(), Loader=PlanLoader) != variant:
                parser.error(f'{path}: YAML serialization changed the plan')
            written.append(str(path.resolve()))
    print(json.dumps(dict(
        as_of=str(opening['as_of']), inputs=audit, written=written,
        interpretation='Authored stress intervals, not confidence intervals or guaranteed worst cases. Tax interactions can be nonmonotone; inspect each result.',
    ), indent=2))


if __name__ == '__main__':
    main()
