"""Integrity and explicit-selection boundaries on independently invented files."""
import json
from pathlib import Path
import shutil
import subprocess

import pytest

from tools.migration import release


@pytest.fixture
def installation(tmp_path, monkeypatch):
    root = tmp_path/'install'
    root.mkdir()
    for component in release.COMPONENTS:
        (root/component).mkdir()
        source = root/component/'app.py'
        source.write_text('example = 1\n')
        (root/component/'export-receipt.json').write_text(json.dumps({
            'kind': 'reviewed_software_export', 'git_history_included': False,
            'review_sha256': 'a'*64,
            'files': {'app.py': {'sha256': release.file_digest(source)}}}))
    for name in ['bin/finplan', 'bin/finplan-tax', 'bin/merrillfront-web',
                 'shared/.venv/bin/python', 'broker/.venv/bin/python',
                 'shared/web/dist/index.html', 'broker/static/dist/index.html']:
        p = root/name; p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text('invented component\n')
        if '/bin/' in '/'+name:
            p.chmod(0o755)
    monkeypatch.setattr(release.subprocess, 'run', lambda *a, **kw: subprocess.CompletedProcess(
        a, 0, json.dumps({'synthetic_data': True, 'synthetic_housing_data': True})))
    yield root
    # Sealed fixture directories are intentionally read-only during each test.
    for path in sorted(tmp_path.rglob('*')):
        if not path.is_symlink():
            path.chmod(0o700 if path.is_dir() else 0o600)


def validation(root, sha, base):
    inputs = base/'inputs'; inputs.mkdir(exist_ok=True)
    plan = inputs/'plan.yaml'; plan.write_text('invented: true\n')
    config = base/'runtime.json'
    config.write_text(json.dumps({'schema_version': 1, 'environment': {
        'MERRILLFRONT_APP_ROOT': str(root/'shared'),
        'IBKR_TRANSITION_APP_ROOT': str(root/'broker'),
        'MERRILLFRONT_BIN_DIR': str(root/'bin'),
        'MERRILLFRONT_PYTHON': str(root/'shared/.venv/bin/python'),
        'IBKR_TRANSITION_PYTHON': str(root/'broker/.venv/bin/python'),
        'MERRILLFRONT_MODE': 'demo', 'MERRILLFRONT_PLAN': str(plan),
        'MERRILLFRONT_STATE_DIR': str(base/'state'),
    }}))
    record = base/'validation.json'
    record.write_text(json.dumps({'schema_version': 1, 'installation_sha256': sha,
        'runtime_sha256': release.file_digest(config),
        'inputs': {str(plan): release.file_digest(plan)},
        'checks': {key: True for key in ('facts', 'input_closure', 'shared_consumers', 'native_preflight')}}))
    return config, record, plan


def test_sealed_files_and_permissions_cannot_drift(installation):
    sha = release.seal(installation, 'demo')
    release.verify(installation, sha)
    source = installation/'shared/app.py'
    source.chmod(0o644)
    with pytest.raises(ValueError, match='contents changed'):
        release.verify(installation, sha)
    source.write_text('changed = 2\n'); source.chmod(0o444)
    with pytest.raises(ValueError, match='contents changed'):
        release.verify(installation, sha)


def test_refuse_external_python_and_unreviewed_source(installation, tmp_path):
    python = installation/'shared/.venv/bin/python'; python.unlink()
    other = tmp_path/'external'; other.write_text('external runtime'); other.chmod(0o755)
    python.symlink_to(other)
    with pytest.raises(ValueError, match='external dependency'):
        release.seal(installation, 'demo')
    python.unlink(); python.write_text('internal runtime'); python.chmod(0o755)
    (installation/'shared/app.py').write_text('unreviewed edit')
    with pytest.raises(ValueError, match='reviewed export'):
        release.seal(installation, 'demo')


def test_native_profile_must_match_and_manifest_cannot_be_substituted(installation):
    with pytest.raises(ValueError, match='data profile'):
        release.seal(installation, 'private')
    sha = release.seal(installation, 'demo')
    with pytest.raises(ValueError, match='selected digest'):
        release.verify(installation, '0'*64)
    with pytest.raises(ValueError, match='reseal'):
        release.seal(installation, 'demo')
    assert len(sha) == 64


def test_selection_and_rollback_require_exact_validation(installation, tmp_path):
    sha = release.seal(installation, 'demo')
    config, record, plan = validation(installation, sha, tmp_path)
    registry = tmp_path/'selection'
    first = release.select(installation, sha, config, record, registry, None)
    assert json.loads((registry/'current.json').read_text())['started'] is False
    with pytest.raises(ValueError, match='Selection changed'):
        release.select(installation, sha, config, record, registry, None)
    plan.write_text('changed input\n')
    with pytest.raises(ValueError, match='private input changed'):
        release.select(installation, sha, config, record, registry, first)
    assert release.file_digest(registry/'current.json') == first
    plan.write_text('invented: true\n')
    second = release.select(installation, sha, config, record, registry, first)
    assert json.loads((registry/'current.json').read_text())['previous'] == first
    assert release.file_digest(registry/'history'/(first+'.json')) == first
    assert second != first


def test_missing_private_check_does_not_change_selection(installation, tmp_path):
    sha = release.seal(installation, 'demo')
    config, record, _ = validation(installation, sha, tmp_path)
    data = json.loads(record.read_text()); data['checks']['input_closure'] = False
    record.write_text(json.dumps(data))
    with pytest.raises(ValueError, match='private validation'):
        release.select(installation, sha, config, record, tmp_path/'selection', None)
    assert not (tmp_path/'selection/current.json').exists()


def test_moved_installation_requires_a_new_native_build_manifest(installation, tmp_path):
    sha = release.seal(installation, 'demo')
    moved = tmp_path/'moved'; shutil.copytree(installation, moved)
    with pytest.raises(ValueError, match='path or native platform'):
        release.verify(moved, sha)


def test_upgrade_and_rollback_preserve_both_installations_and_state(installation, tmp_path):
    next_root = tmp_path/'next-install'
    shutil.copytree(installation, next_root)
    first_sha = release.seal(installation, 'demo')
    next_sha = release.seal(next_root, 'demo')
    first_slot = tmp_path/'first-slot'; first_slot.mkdir()
    next_slot = tmp_path/'next-slot'; next_slot.mkdir()
    a_config, a_validation, _ = validation(installation, first_sha, first_slot)
    b_config, b_validation, _ = validation(next_root, next_sha, next_slot)
    for slot in (first_slot, next_slot):
        (slot/'state').mkdir()
        (slot/'state/retained-study.json').write_text('immutable study example\n')
    registry = tmp_path/'selection'
    a = release.select(installation, first_sha, a_config, a_validation, registry, None)
    b = release.select(next_root, next_sha, b_config, b_validation, registry, a)
    rollback = release.select(installation, first_sha, a_config, a_validation, registry, b)
    assert rollback != a
    assert json.loads((registry/'current.json').read_text())['installation_sha256'] == first_sha
    assert len(list((registry/'history').glob('*.json'))) == 2
    release.verify(installation, first_sha)
    release.verify(next_root, next_sha)
    for slot in (first_slot, next_slot):
        assert (slot/'state/retained-study.json').read_text() == 'immutable study example\n'
