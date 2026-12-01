#!/usr/bin/env python3
"""Emit the 3x3 US/CAD opening-basis sensitivities, with no network I/O.

Actual imported US costs stay unchanged. Each referenced estimate varies only
its value within its authored interval. These cases carry no probabilities.
"""
import argparse
import copy
import itertools
import json
from pathlib import Path
import yaml
from opening import PlanLoader, ROOT, rebase_references


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path, required=True)
    args = parser.parse_args()
    source = yaml.load(args.plan.read_text(), Loader=PlanLoader)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    written = []
    for us, ca in itertools.product(('low', 'value', 'high'), repeat=2):
        label = f'us_{us}_ca_{ca}'
        variant = copy.deepcopy(source)
        rebase_references(variant, args.plan, args.output_dir)
        basis_files = {}
        for account in variant.get('accounts', []):
            if not account.get('opening_basis_file'):
                continue
            path = args.output_dir.resolve() / account['opening_basis_file']
            if path not in basis_files:
                basis = yaml.load(path.read_text(), Loader=PlanLoader)
                if str(basis['as_of']) != str(variant['evaluation_date']):
                    parser.error(f'{path}: opening date mismatch')
                for sleeve in ('equity', 'bond'):
                    if sleeve in basis:
                        for key, edge in [('us_per_usd', us), ('cad_per_usd', ca)]:
                            basis[sleeve][key]['value'] = basis[sleeve][key][edge]
                for lot in basis.get('lots', []):
                    lot['cad_per_usd']['value'] = lot['cad_per_usd'][ca]
                destination = (args.output_dir / f'{label}_{len(basis_files)}.basis.yaml').resolve()
                destination.write_text(yaml.safe_dump(basis, sort_keys=False, allow_unicode=True))
                basis_files[path] = destination
            account['opening_basis_file'] = basis_files[path].name
        if not basis_files:
            parser.error('plan declares no opening-basis estimate files')
        out = args.output_dir / f'{label}.yaml'
        out.write_text(yaml.safe_dump(variant, sort_keys=False, allow_unicode=True))
        if yaml.load(out.read_text(), Loader=PlanLoader) != variant:
            parser.error('YAML serialization changed the plan')
        written.append(str(out.resolve()))
    print(json.dumps({'written': written, 'interpretation':
        'Independent authored US/CAD basis intervals. No probabilities or guaranteed tax extremes.'}, indent=2))


if __name__ == '__main__':
    main()
