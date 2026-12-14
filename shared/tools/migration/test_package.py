import json
from pathlib import Path

import pytest

from tools.migration import package, release


def export(root):
    root.mkdir()
    (root/'app.py').write_text('invented = 1\n')
    (root/'export-receipt.json').write_text(json.dumps(dict(
        kind='reviewed_software_export', git_history_included=False,
        review_sha256='a'*64,
        files={'app.py': {'sha256': release.file_digest(root/'app.py')}})))
    return root


def test_source_admission_rejects_hitchhiking_and_mutation(tmp_path):
    root = export(tmp_path/'source')
    package.reviewed_tree(root)
    (root/'extra').write_text('not reviewed')
    with pytest.raises(ValueError, match='unreviewed'):
        package.reviewed_tree(root)
    (root/'extra').unlink()
    (root/'app.py').write_text('changed = 1')
    with pytest.raises(ValueError, match='reviewed bytes'):
        package.reviewed_tree(root)


def test_source_admission_never_follows_links(tmp_path):
    root = export(tmp_path/'source')
    (root/'linked').symlink_to(tmp_path, target_is_directory=True)
    with pytest.raises(ValueError, match='symlinks'):
        package.reviewed_tree(root)


def test_unlisted_empty_history_directory_is_not_copied(tmp_path):
    root = export(tmp_path/'source')
    (root/'.git').mkdir()
    with pytest.raises(ValueError, match='unreviewed directories'):
        package.reviewed_tree(root)


def test_runtime_cannot_depend_on_external_interpreter(tmp_path):
    root = tmp_path/'python'; (root/'bin').mkdir(parents=True)
    (root/'bin/python3').symlink_to('/usr/bin/true')
    with pytest.raises(ValueError, match='external dependency'):
        package.runtime_tree(root)


def test_build_environment_does_not_inherit_private_shell(monkeypatch, tmp_path):
    monkeypatch.setenv('PRIVATE_TOKEN', 'invented-secret')
    monkeypatch.setenv('MERRILLFRONT_PLAN', '/private/plan')
    monkeypatch.setenv('SSH_AUTH_SOCK', '/private/ssh')
    env = package.clean_environment(tmp_path, '/usr/bin', {})
    assert not {'PRIVATE_TOKEN', 'MERRILLFRONT_PLAN', 'SSH_AUTH_SOCK'} & env.keys()
    assert env['HOME'] == str(tmp_path/'build-home')
    assert env['CARGO_BUILD_JOBS'] == '2'


def test_invalid_profile_or_destination_fails_before_creating_outputs(tmp_path):
    shared, broker = [export(tmp_path/name) for name in ('shared', 'broker')]
    runtime = tmp_path/'python'; (runtime/'bin').mkdir(parents=True)
    executable = runtime/'bin/python3'; executable.write_text('fixture'); executable.chmod(0o755)
    for profile, data in [('private', {}), ('demo', {'MERRILLFRONT_MARKET_DATA_DIR': tmp_path})]:
        with pytest.raises(ValueError, match='external datasets'):
            package.build(shared, broker, runtime, tmp_path/'out', tmp_path/'work',
                          profile=profile, tool_path='/usr/bin', cargo_home=tmp_path,
                          rustup_home=tmp_path, private_data=data)
        assert not (tmp_path/'out').exists()
        assert not (tmp_path/'work').exists()
    with pytest.raises(ValueError, match='new canonical'):
        package.build(shared, broker, runtime, shared, tmp_path/'work',
                      profile='demo', tool_path='/usr/bin', cargo_home=tmp_path,
                      rustup_home=tmp_path)


def test_build_refuses_cargo_credentials_before_copying(tmp_path):
    shared, broker = [export(tmp_path/name) for name in ('shared', 'broker')]
    runtime = tmp_path/'python'; (runtime/'bin').mkdir(parents=True)
    executable = runtime/'bin/python3'; executable.write_text('fixture'); executable.chmod(0o755)
    cargo = tmp_path/'cargo'; cargo.mkdir(); (cargo/'credentials.toml').write_text('invented')
    with pytest.raises(ValueError, match='Cargo home'):
        package.build(shared, broker, runtime, tmp_path/'out', tmp_path/'work',
                      profile='demo', tool_path='/usr/bin', cargo_home=cargo,
                      rustup_home=tmp_path)
    assert not (tmp_path/'out').exists()


def test_demo_package_requires_only_locked_python_and_cli_builds(tmp_path, monkeypatch):
    """Exercise the packaging commands with invented sources and build outputs."""
    shared, broker = [export(tmp_path/name) for name in ('shared', 'broker')]
    for source in (shared, broker):
        pin = source/'.python-version'
        pin.write_text('3.12.12')
        receipt = source/'export-receipt.json'
        data = json.loads(receipt.read_text())
        data['files'][pin.name] = {'sha256': release.file_digest(pin)}
        receipt.write_text(json.dumps(data))
    runtime = tmp_path/'python'
    (runtime/'bin').mkdir(parents=True)
    python = runtime/'bin/python3'
    python.write_text('invented interpreter')
    python.chmod(0o755)
    out, work = tmp_path/'out', tmp_path/'work'
    native = {'finplan', 'finplan-tax', 'finplan-tpaw-preview'}

    def build_step(command, *, cwd, env, check):
        assert check and '--locked' in command and '--offline' in command
        if command[:2] == ['uv', 'sync']:
            assert '--no-dev' in command and '--no-editable' in command
            (cwd/'.venv/bin').mkdir(parents=True)
            (cwd/'.venv/bin/python').symlink_to(out/'python/bin/python3')
            return
        assert command[:2] == ['cargo', 'build']
        assert {command[i+1] for i, arg in enumerate(command) if arg == '-p'} == {'cli'}
        bins = {command[i+1] for i, arg in enumerate(command) if arg == '--bin'}
        assert bins == native
        target = Path(env['CARGO_TARGET_DIR'])/'debug'
        target.mkdir(parents=True)
        for name in bins:
            (target/name).write_text('invented binary')

    monkeypatch.setattr(package.subprocess, 'check_output',
                        lambda *a, **kw: json.dumps([[3, 12, 12], str(out/'python')]))
    monkeypatch.setattr(package.subprocess, 'run', build_step)
    monkeypatch.setattr(release, 'seal', lambda root, profile: None)
    package.build(shared, broker, runtime, out, work, profile='demo', offline=True,
                  tool_path='/invented', cargo_home=tmp_path, rustup_home=tmp_path)
    assert {p.name for p in (out/'bin').iterdir()} == native
    assert all((out/name/'.venv/bin/python').is_file() for name in ('shared', 'broker'))
