"""Source intake must reject incomplete evidence before it becomes active."""
import csv
import hashlib
import json
from pathlib import Path

import pytest
from click.testing import CliRunner

from src.planner.cli import main
from src.planner.loader import load_portfolio

FIXTURES = Path(__file__).parent / 'fixtures'
POSITIONS = FIXTURES / 'positions.csv'
REALIZED = FIXTURES / 'realized.csv'


def pair(tmp_path):
    paths = []
    for source, suffix in ((POSITIONS, 'positions'), (REALIZED, 'realized_ytd')):
        target = tmp_path / f'2026-10-02.{suffix}.csv'
        with source.open(newline='') as handle, target.open('w', newline='') as out:
            writer = csv.writer(out)
            writer.writerows([['AccountId', 'BaseCurrency'], ['fixture', 'USD']])
            extra = []
            for row in csv.reader(handle):
                if row[0] in ('Symbol', 'CurrencyPrimary'):
                    extra = ['CurrencyPrimary'] if row[0] == 'Symbol' else []
                    if 'OpenDateTime' in row and 'HoldingPeriodDateTime' not in row:
                        extra.append('HoldingPeriodDateTime')
                    writer.writerow(row + extra)
                else:
                    writer.writerow(row + ['USD' if field == 'CurrencyPrimary' else '' for field in extra])
            if suffix == 'positions':
                writer.writerows([['Date/Time', 'FromCurrency', 'ToCurrency', 'Rate'],
                                  ['20261002', 'USD', 'CAD', '1.35']])
        paths.append(target)
    return paths


def run_check(tmp_path, positions, realized):
    return CliRunner().invoke(main, ['--config-dir', str(tmp_path), '--json', 'check-inputs',
                                    '--positions', str(positions), '--realized', str(realized)])


def test_complete_pair_passes_with_account_information_and_fx(tmp_path):
    result = run_check(tmp_path, *pair(tmp_path))
    assert result.exit_code == 0, result.output
    report = json.loads(result.output)
    assert report['source_evidence_ready']
    assert report['export_date'] == '2026-10-02'
    assert report['issues'] == []


def test_incomplete_pair_reports_same_warnings_as_planner(tmp_path):
    result = run_check(tmp_path, POSITIONS, REALIZED)
    assert result.exit_code == 1, result.output
    report = json.loads(result.output)
    assert not report['source_evidence_ready']
    assert report['issues'] == list(load_portfolio(POSITIONS, REALIZED).data_warnings)
    assert any('adjusted holding dates' in issue for issue in report['issues'])


def test_legacy_positions_attestation_uses_the_export_being_loaded(tmp_path):
    positions, realized = pair(tmp_path)
    positions.write_bytes(POSITIONS.read_bytes())
    lots = load_portfolio(positions, realized).lots
    statement = tmp_path / 'statement.csv'
    with statement.open('w', newline='') as handle:
        rows = csv.writer(handle)
        rows.writerow(['Account Information', 'Data', 'Base Currency', 'USD'])
        rows.writerow(['Statement', 'Data', 'Period', 'October 2, 2026'])
        for lot in lots:
            rows.writerow(['Open Positions', 'Data', 'Lot', 'Stocks', 'USD', lot.symbol,
                           '', lot.quantity, '', '', lot.cost_basis, '', '', '', ''])
    # JSON is a YAML subset. The evidence binds both files independently.
    (tmp_path / 'source_evidence.yaml').write_text(json.dumps({
        'positions_sha256': hashlib.sha256(positions.read_bytes()).hexdigest(),
        'statement': statement.name,
        'statement_sha256': hashlib.sha256(statement.read_bytes()).hexdigest(),
    }))
    result = run_check(tmp_path, positions, realized)
    assert result.exit_code == 0, result.output
    positions.write_bytes(positions.read_bytes() + b'\n')
    revised = run_check(tmp_path, positions, realized)
    assert revised.exit_code == 1, revised.output
    assert any('security/payment currency is unverified' in issue
               for issue in json.loads(revised.output)['issues'])


@pytest.mark.parametrize('currency', ['', 'CAD'])
def test_blank_or_foreign_payment_currency_cannot_pass(tmp_path, currency):
    positions, realized = pair(tmp_path)
    with realized.open(newline='') as handle:
        rows = list(csv.reader(handle))
    rows[-1][-1] = currency
    with realized.open('w', newline='') as handle:
        csv.writer(handle).writerows(rows)
    result = run_check(tmp_path, positions, realized)
    assert result.exit_code == 1, result.output
    assert not json.loads(result.output)['source_evidence_ready']


def test_mismatched_report_dates_fail(tmp_path):
    positions, realized = pair(tmp_path)
    newer = realized.with_name('2026-10-03.realized_ytd.csv')
    realized.rename(newer)
    result = run_check(tmp_path, positions, newer)
    assert result.exit_code == 1
    assert 'report dates do not match' in result.output


def test_invalid_csv_returns_actionable_json(tmp_path):
    positions, realized = pair(tmp_path)
    positions.write_text('not an export\n')
    result = run_check(tmp_path, positions, realized)
    assert result.exit_code == 1
    assert 'No cash balance' in json.loads(result.output)['issues'][0]
