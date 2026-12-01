"""The gate names the command that unblocks it instead of dying on a missing file.

Replays the history of commits that landed with "full tools/check.py attempted
but blocked by missing shared/.venv/bin/python".
"""
import importlib.util
from pathlib import Path
import subprocess
import sys

spec = importlib.util.spec_from_file_location('check', Path(__file__).with_name('check.py'))
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)

CHECK = Path(__file__).with_name('check.py')


def tool(directory, name, output):
    directory.mkdir(parents=True, exist_ok=True)
    path = directory/name
    path.write_text(f'#!/bin/sh\necho "{output}"\n')
    path.chmod(0o755)


def checkout(tmp_path, node='24.22.0', rust='1.95'):
    root = tmp_path/'checkout'
    (root/'shared').mkdir(parents=True)
    (root/'broker').mkdir()
    (root/'shared/.node-version').write_text(node + '\n')
    (root/'shared/rust-toolchain.toml').write_text(f'[toolchain]\nchannel = "{rust}"\n')
    return root


def provision(root):
    for component in ('shared', 'broker'):
        tool(root/component/'.venv/bin', 'python', 'Python 3.12.12')
    (root/'shared/web/node_modules').mkdir(parents=True)
    (root/'broker/node_modules').mkdir()


def pinned_tools(tmp_path, node='v24.22.0', cargo='cargo 1.95.0 (invented 2026-01-01)'):
    bin = tmp_path/'tools/bin'
    tool(bin, 'node', node)
    tool(bin, 'npm', '11.0.0')
    tool(bin, 'cargo', cargo)
    return str(bin)


def test_a_provisioned_checkout_with_pinned_tools_has_nothing_missing(tmp_path):
    root = checkout(tmp_path)
    provision(root)
    assert check.missing_prerequisites(root, pinned_tools(tmp_path)) == []


def test_an_unsynced_checkout_is_told_the_sync_commands(tmp_path):
    root = checkout(tmp_path)
    fixes = dict(check.missing_prerequisites(root, pinned_tools(tmp_path)))
    assert fixes == {
        'shared/.venv': 'uv sync --locked --project shared',
        'broker/.venv': 'uv sync --locked --project broker',
        'shared/web/node_modules': 'npm --prefix shared/web ci',
        'broker/node_modules': 'npm --prefix broker ci',
    }


def test_tools_absent_from_path_point_at_the_recorded_tool_path(tmp_path):
    root = checkout(tmp_path)
    provision(root)
    record = tmp_path/'path.txt'
    missing = check.missing_prerequisites(root, str(tmp_path/'empty'), record)
    assert [what for what, _ in missing] == ['Node v24.22.0 (found none)', 'npm', 'cargo']
    assert all(str(record) in fix for _, fix in missing)


def test_a_different_node_or_rust_release_is_named_with_its_pin(tmp_path):
    root = checkout(tmp_path)
    provision(root)
    path = pinned_tools(tmp_path, node='v22.1.0', cargo='cargo 1.85.0 (invented 2025-01-01)')
    missing = dict(check.missing_prerequisites(root, path))
    assert 'Node v24.22.0 (found v22.1.0)' in missing
    assert missing['Rust 1.95 (found cargo 1.85.0 (invented 2025-01-01))'] == (
        'rustup toolchain install 1.95 --component rustfmt,clippy')


def test_the_recorded_tool_path_precedes_the_ambient_shell(tmp_path):
    record = tmp_path/'path.txt'
    assert check.tool_path(record, '/usr/bin') == '/usr/bin'
    record.write_text('/pinned/node/bin:/pinned/cargo/bin\n')
    assert check.tool_path(record, '/usr/bin') == '/pinned/node/bin:/pinned/cargo/bin:/usr/bin'


def test_a_blocked_gate_exits_with_its_own_status_and_runs_no_check(tmp_path):
    root = checkout(tmp_path)
    (root/'tools').mkdir()
    (root/'tools/check.py').write_bytes(CHECK.read_bytes())
    result = subprocess.run([sys.executable, str(root/'tools/check.py')], capture_output=True, text=True,
                            env={'PATH': str(tmp_path/'empty'), 'HOME': str(tmp_path/'home')})
    assert result.returncode == check.BLOCKED
    assert 'nothing was checked' in result.stderr
    assert 'fix: uv sync --locked --project shared' in result.stderr
    assert 'Traceback' not in result.stderr


def test_a_failing_step_does_not_hide_the_steps_after_it(tmp_path):
    root = checkout(tmp_path)
    provision(root)
    (root/'tools').mkdir()
    (root/'tools/check.py').write_bytes(CHECK.read_bytes())
    (root/'tools/publish_boundary.py').write_text('raise SystemExit("invented boundary failure")\n')
    for component in ('shared', 'broker'):
        (root/component/'.venv/bin/python').write_text(
            f'#!/bin/sh\necho ran >> {tmp_path}/{component}.ran\nexit 1\n')
    (root/'broker/node_modules/.bin').mkdir()
    tool(root/'broker/node_modules/.bin', 'tsc', 'checked')
    result = subprocess.run([sys.executable, str(root/'tools/check.py')], capture_output=True, text=True,
                            env={'PATH': pinned_tools(tmp_path) + ':/usr/bin:/bin', 'HOME': str(tmp_path/'home')})
    assert result.returncode == 1
    assert (tmp_path/'shared.ran').read_text().count('ran') == 2
    assert (tmp_path/'broker.ran').is_file()
    assert result.stderr.count('FAILED:') == 4
