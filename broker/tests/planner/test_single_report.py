"""Exercise the shared parser across the application boundary, with synthetic data."""
import json
import os
from pathlib import Path
import subprocess
import sys

from click.testing import CliRunner
import pytest

from src.planner.activity_source import load_activity
from src.planner.cli import main
from src.planner.loader import load_portfolio
from src.planner.merrillfront_facts import script_path


@pytest.fixture
def bundle(tmp_path, monkeypatch):
    # Use the owner's synthetic fixture; never depend on private broker reports.
    original = script_path().resolve()
    assert original.exists(), 'Merrillfront single-report importer is required'
    installed = tmp_path/'read only installation'/'tools'/'facts'
    installed.mkdir(parents=True)
    for name in ('flex.py','activity.py','flex_fixture.py'):
        (installed/name).write_bytes((original.parent/name).read_bytes())
    monkeypatch.setenv('MERRILLFRONT_APP_ROOT',str(installed.parent.parent))
    monkeypatch.setenv('PYTHONDONTWRITEBYTECODE','1')
    config = tmp_path/'private inputs';config.mkdir()
    (config/'config.yaml').write_text('{}')
    monkeypatch.setenv('IBKR_TRANSITION_CONFIG',str(config/'config.yaml'))
    monkeypatch.chdir(tmp_path)
    script = script_path()
    installed.chmod(0o500)
    subprocess.run([sys.executable, '-c', '''
import sys
from pathlib import Path
import xml.etree.ElementTree as ET
sys.path.insert(0, sys.argv[1])
from flex_fixture import fixture
from flex import write_bundle
root=Path(sys.argv[2]); source=root/'source.xml'
ET.ElementTree(fixture()).write(source, encoding='utf-8')
write_bundle(source, root/'bundle')
''', str(script.parent), str(tmp_path)], check=True, capture_output=True)
    try:
        yield tmp_path/'bundle'
        assert sorted(p.name for p in installed.iterdir()) == ['activity.py','flex.py','flex_fixture.py']
    finally:
        installed.chmod(0o700)


def test_one_xml_loads_cash_lots_and_broker_character_without_extra_evidence(bundle):
    positions = bundle/'2026-10-02.positions.csv'
    realized = bundle/'2026-10-02.realized_ytd.csv'
    report = load_activity(realized)
    portfolio = load_portfolio(positions, realized)
    assert report['schema_version'] == 2
    assert report['reported_short_term'] == '5'
    assert report['reported_long_term'] == '-20'
    assert len(portfolio.lots) == 1
    assert portfolio.cash.amount == 107
    assert portfolio.data_warnings == ()
    result = CliRunner().invoke(main, ['--json', 'check-inputs', '--report', str(bundle/'Household_Snapshot.xml')])
    assert result.exit_code == 0, result.output
    assert json.loads(result.output)['source_evidence_ready']


def test_preserved_mtime_edit_invalidates_cached_verification(bundle):
    realized = bundle/'2026-10-02.realized_ytd.csv'
    load_activity(realized)
    source = bundle/'Household_Snapshot.xml'
    timestamp = source.stat()
    source.write_bytes(source.read_bytes().replace(b'markPrice="90"', b'markPrice="91"'))
    os.utime(source, ns=(timestamp.st_atime_ns, timestamp.st_mtime_ns))
    with pytest.raises(ValueError, match='verification failed'):
        load_activity(realized)


def test_changed_derivative_cannot_pass_by_updating_its_manifest_hash(bundle):
    import hashlib
    realized = bundle/'2026-10-02.realized_ytd.csv'
    realized.write_bytes(realized.read_bytes().replace(b'-20', b'-21'))
    manifest = bundle/'2026-10-02.activity.json'
    doc = json.loads(manifest.read_text())
    doc['files']['realized']['sha256'] = hashlib.sha256(realized.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(doc))
    with pytest.raises(ValueError, match='differ from the source'):
        load_activity(realized)


def test_missing_manifest_never_falls_back_to_legacy_loader(bundle):
    (bundle/'2026-10-02.activity.json').unlink()
    with pytest.raises(ValueError, match='require their activity evidence'):
        load_activity(bundle/'2026-10-02.realized_ytd.csv')


def test_current_broker_ytd_replaces_only_its_owners_opening_ledger(bundle, monkeypatch):
    from datetime import date
    from types import SimpleNamespace
    import yaml
    from src.planner import clock, facts
    from src.planner.shared_basis import shared_us_ytd
    def entry(member, character, value):
        return dict(member=member, tax_character=character,
                    usd=dict(value=value, low=value, high=value, provenance='synthetic'))
    entries = [entry('owner', 'stcg', 999), entry('owner', 'ltcg', 999),
               entry('spouse', 'stcg', 100), entry('spouse', 'ltcg', -200)]
    plan = bundle/'household.yaml'
    plan.write_text(yaml.safe_dump(dict(opening_tax_year=dict(as_of='2026-09-04', income=entries))))
    monkeypatch.setattr(clock, 'today', lambda: date(2026, 10, 5))
    monkeypatch.setattr(facts, 'active_export_pair', lambda _: (bundle/'2026-10-02.positions.csv', bundle/'2026-10-02.realized_ytd.csv'))
    ytd, warnings = shared_us_ytd(SimpleNamespace(plan_path=plan, owner='owner'))
    assert (ytd.net_st, ytd.net_lt) == (105, -220)
    assert not warnings
    entries.append(entry('owner', 'stcg', 500))
    plan.write_text(yaml.safe_dump(dict(opening_tax_year=dict(as_of='2026-09-04', income=entries))))
    with pytest.raises(ValueError, match='account attribution'):
        shared_us_ytd(SimpleNamespace(plan_path=plan, owner='owner'))
