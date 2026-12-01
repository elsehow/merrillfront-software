#!/usr/bin/env python3
"""Validate one private Flex XML, preserve CAD basis, then atomically select it.

Dry run by default. --write saves a content-addressed bundle under ignored
config/broker_reports and switches household.yaml last. No git operations.
"""
import argparse
import json
import os
import re
from pathlib import Path
import tempfile
import xml.etree.ElementTree as ET

import yaml

from activity import sha
from flex import normalize, write_bundle, verify_bundle
from refresh_basis import reconcile


def activate(source: Path, plan_path: Path, account_name: str, write=False):
    source, plan_path = source.resolve(), plan_path.resolve()
    original = plan_path.read_text()
    plan = yaml.safe_load(original)
    matches = [a for a in plan['accounts'] if a['name'] == account_name]
    if len(matches) != 1:
        raise ValueError('Select exactly one configured account')
    account = matches[0]
    config = plan_path.parent
    previous = (config / account['lots_file']).resolve()
    basis_path = (config / account['opening_basis_file']).resolve()
    for path in (previous, basis_path):
        if not path.is_relative_to(config):
            raise ValueError('Plan sources must stay in the plan directory')
    _, _, report = normalize(source)
    day = report['report_date']
    source_hash = sha(source)
    slug = re.sub(r'[^a-z0-9]+', '_', account_name.lower()).strip('_')
    target = config / 'broker_reports' / slug / f'{day}-{source_hash[:16]}'
    if previous.name[:10] > day:
        raise ValueError('Refusing to replace current holdings with an older report')
    old_manifest = previous.with_name(previous.name.replace('.positions.csv', '.activity.json'))
    if old_manifest.exists():
        old_report = json.loads(old_manifest.read_text())
        if old_report.get('schema_version') == 2:
            verify_bundle(old_manifest)
            if old_report['account_id'] != report['account_id']:
                raise ValueError('Report account differs from the active broker account')
            if old_report['files']['statement']['sha256'] == source_hash:
                return {'status': 'already_active', 'report_date': day, 'manifest': str(old_manifest)}
    rules_path = config / 'opening_basis' / 'corporate_actions.yaml'
    rules_doc = yaml.safe_load(rules_path.read_text()) if rules_path.exists() else {}
    rules = rules_doc.get('actions', []) if isinstance(rules_doc, dict) else rules_doc
    # Staging is always private and removed on failure. A rejected import never
    # changes the active plan or any original broker/basis document.
    with tempfile.TemporaryDirectory(prefix='ibkr-report-') as tmp:
        bundle = Path(tmp) / 'bundle'
        manifest = write_bundle(source, bundle)
        if sha(bundle / 'Household_Snapshot.xml') != source_hash:
            raise ValueError('Source report changed during import')
        verify_bundle(manifest)
        positions = bundle / f'{day}.positions.csv'
        basis, audit = reconcile(yaml.safe_load(basis_path.read_text()), previous, positions,
                                 rules, previous.name[:10], day)
        final_positions = target / positions.name
        final_basis = target / 'opening-basis.yaml'
        audit.update(source_basis=account['opening_basis_file'], source_basis_sha256=sha(basis_path),
                     previous_positions=account['lots_file'], positions=str(final_positions.relative_to(config)),
                     rules=rules)
        (bundle / 'opening-basis.yaml').write_text(yaml.safe_dump(basis, sort_keys=False, allow_unicode=True))
        (bundle / 'opening-basis.audit.json').write_text(json.dumps(audit, indent=2) + '\n')
        # Preserve comments and all unrelated household assumptions. The current
        # household plan uses these two explicit scalar paths exactly once.
        text = original
        for field, replacement in [('lots_file', final_positions), ('opening_basis_file', final_basis)]:
            old = f'{field}: {account[field]}'
            if text.count(old) != 1:
                raise ValueError(f'Cannot unambiguously replace {field}; use a plain scalar path')
            text = text.replace(old, f'{field}: {replacement.relative_to(config)}', 1)
        result = {'status': 'ready', 'report_date': day, 'open_lots': report['open_lot_count'],
                  'closed_lots': report['closed_lot_count'], 'bundle': str(target),
                  'cad_basis_preserved': audit['cad_totals_after'], 'written': write}
        if not write:
            return result
        # Complete bundle becomes visible first; the plan pointer is the commit
        # point. Both applications follow that pointer, never a directory glob.
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            verify_bundle(target / manifest.name)
            if any((target / p.name).read_bytes() != p.read_bytes() for p in bundle.iterdir()):
                raise ValueError('Existing immutable bundle differs; refusing overwrite')
        else:
            import shutil
            staged = target.with_name(target.name + '.staging')
            if staged.exists():
                raise ValueError('Import staging directory already exists')
            shutil.copytree(bundle, staged)
            staged.rename(target)
        if plan_path.read_text() != original:
            raise ValueError('Household plan changed during import; selection was not changed')
        fd, name = tempfile.mkstemp(prefix='.household-', suffix='.yaml', dir=config)
        try:
            with os.fdopen(fd, 'w') as handle:
                handle.write(text)
            os.replace(name, plan_path)
        finally:
            Path(name).unlink(missing_ok=True)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('report', type=Path)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--account', required=True)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    print(json.dumps(activate(args.report, args.plan, args.account, args.write), indent=2))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError, ArithmeticError, ET.ParseError) as error:
        raise SystemExit(f'Report import stopped: {error}')
