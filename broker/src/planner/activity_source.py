"""Read merrillfront's verified activity derivative and its immutable evidence.

Parsing current broker XML belongs to merrillfront/tools/facts/flex.py.
Both consumers use its dated CSVs; this companion provides reported tax totals
and the source audit, with hashes binding every input and derivative.
"""
import csv
import hashlib
import json
from decimal import Decimal
from pathlib import Path


def activity_manifest(realized: Path) -> Path:
    name = (realized.name[:-len('.realized_ytd.csv')] if realized.name.endswith('.realized_ytd.csv')
            else realized.stem)
    return realized.with_name(name + '.activity.json')


def load_activity(realized: Path) -> dict | None:
    manifest = activity_manifest(realized)
    with realized.open(newline='') as handle:
        derived = 'ActivitySchemaVersion' in next(csv.reader(handle), [])
    if not manifest.exists():
        if derived or 'broker_reports' in realized.parts:
            raise ValueError('Derived statement exports require their activity evidence manifest')
        return None
    report = json.loads(manifest.read_text())
    if report.get('schema_version') == 2:
        from .merrillfront_facts import verify_report
        report = verify_report(manifest)
        if (manifest.parent / report['files']['realized']['path']).resolve() != realized.resolve():
            raise ValueError('Shared report does not refer to these realized trades')
        return report
    if report.get('schema_version') != 1 or manifest.name != report['report_date'] + '.activity.json':
        raise ValueError('Unsupported or misdated activity evidence')
    if report.get('base_currency') != 'USD' or set(report['files']) != {'statement', 'holding_dates', 'positions', 'realized'}:
        raise ValueError('Activity evidence must identify USD base and all four source files')
    for entry in report['files'].values():
        path = (manifest.parent / entry['path']).resolve()
        if not path.is_relative_to(manifest.parent.parent.parent.resolve()):
            raise ValueError('Activity evidence must stay inside the shared config directory')
        if hashlib.sha256(path.read_bytes()).hexdigest() != entry['sha256']:
            raise ValueError(f'Activity evidence has changed: {path.name}; regenerate in merrillfront')
    if (manifest.parent / report['files']['realized']['path']).resolve() != realized.resolve():
        raise ValueError('Activity manifest does not refer to these realized trades')
    expected_positions = realized.with_name(report['report_date'] + '.positions.csv')
    if (manifest.parent / report['files']['positions']['path']).resolve() != expected_positions.resolve():
        raise ValueError('Activity manifest does not refer to the paired positions')
    money_keys = ('lot_pnl', 'wash_adjustments', 'trade_pnl', 'detail_short_term',
                  'detail_long_term', 'reported_short_term', 'reported_long_term', 'forex_pnl', 'dividend_cash')
    amounts = {key: Decimal(report[key]) for key in money_keys}
    extra_st = sum((Decimal(g['short_term']) for g in report['summary_only']), Decimal(0))
    extra_lt = sum((Decimal(g['long_term']) for g in report['summary_only']), Decimal(0))
    if not all(v.is_finite() for v in [*amounts.values(), extra_st, extra_lt]):
        raise ValueError('Non-finite activity reconciliation amount')
    differences = [amounts['lot_pnl'] + amounts['wash_adjustments'] - amounts['trade_pnl'],
                   amounts['detail_short_term'] + amounts['detail_long_term'] - amounts['trade_pnl'],
                   amounts['detail_short_term'] + extra_st - amounts['reported_short_term'],
                   amounts['detail_long_term'] + extra_lt - amounts['reported_long_term']]
    if any(abs(v) > Decimal('.0001') for v in differences):
        raise ValueError('Activity summary and detail reconciliation disagree')
    return report


def activity_inputs(realized: Path) -> list[Path]:
    report = load_activity(realized)
    if report is None:
        return []
    manifest = activity_manifest(realized)
    return [manifest] + [(manifest.parent / entry['path']).resolve() for entry in report['files'].values()]
