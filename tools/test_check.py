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


def checkout(tmp_path, rust='1.95'):
    root = tmp_path/'checkout'
    (root/'shared').mkdir(parents=True)
    (root/'broker').mkdir()
    (root/'shared/spec').mkdir()
    (root/'shared/spec/lean-toolchain').write_text('leanprover/lean4:v4.36.0\n')
    (root/'shared/rust-toolchain.toml').write_text(f'[toolchain]\nchannel = "{rust}"\n')
    return root


def provision(root):
    for component in ('shared', 'broker'):
        tool(root/component/'.venv/bin', 'python', 'Python 3.12.12')


def pinned_tools(tmp_path, cargo='cargo 1.95.0 (invented 2026-01-01)'):
    bin = tmp_path/'tools/bin'
    tool(bin, 'lake', 'Lake version 5 (Lean version 4.36.0)')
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
    }


def test_tools_absent_from_path_point_at_the_recorded_tool_path(tmp_path):
    root = checkout(tmp_path)
    provision(root)
    record = tmp_path/'path.txt'
    missing = check.missing_prerequisites(root, str(tmp_path/'empty'), record)
    assert [what for what, _ in missing] == ['cargo',
                                         'Lake for leanprover/lean4:v4.36.0']
    assert all(str(record) in fix for _, fix in missing)


def test_a_different_rust_release_is_named_with_its_pin(tmp_path):
    root = checkout(tmp_path)
    provision(root)
    path = pinned_tools(tmp_path, cargo='cargo 1.85.0 (invented 2025-01-01)')
    missing = dict(check.missing_prerequisites(root, path))
    assert missing['Rust 1.95 (found cargo 1.85.0 (invented 2025-01-01))'] == (
        'rustup toolchain install 1.95 --component rustfmt,clippy')


def test_the_recorded_tool_path_precedes_the_ambient_shell(tmp_path):
    record = tmp_path/'path.txt'
    assert check.tool_path(record, '/usr/bin') == '/usr/bin'
    record.write_text('/pinned/python/bin:/pinned/cargo/bin\n')
    assert check.tool_path(record, '/usr/bin') == '/pinned/python/bin:/pinned/cargo/bin:/usr/bin'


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


def test_compatibility_entry_bootstraps_the_locked_native_runner(tmp_path):
    root = checkout(tmp_path)
    provision(root)
    (root/'tools').mkdir()
    (root/'tools/check.py').write_bytes(CHECK.read_bytes())
    target = root/'shared/target/workspace-check'
    (target/'debug').mkdir(parents=True)
    path = Path(pinned_tools(tmp_path))
    log = tmp_path/'bootstrap.log'
    invocation = tmp_path/'invocation.log'
    runner = target/'debug/mf-workspace-check'
    (path/'cargo').write_text(
        '#!/bin/sh\n'
        'if [ "$1" = --version ]; then echo "cargo 1.95.0"; exit 0; fi\n'
        f'printf "%s\\n" "$PWD" "$@" > "{log}"\n'
        'test -z "$IBKR_FLEX_TOKEN" || exit 1\n'
        f'cat > "{runner}" <<\'RUNNER\'\n'
        '#!/bin/sh\n'
        f'printf "%s\\n" "$@" > "{invocation}"\n'
        'exit 1\n'
        'RUNNER\n'
        f'chmod +x "{runner}"\n')
    result = subprocess.run([sys.executable, root/'tools/check.py'], capture_output=True, text=True,
                            env={'PATH': str(path) + ':/usr/bin:/bin', 'HOME': str(tmp_path/'home'),
                                 'IBKR_FLEX_TOKEN': 'invented-token'})
    assert result.returncode == 1, result.stderr
    assert log.read_text().splitlines() == [
        str(root/'shared'), 'build', '--locked', '--offline', '--quiet',
        '--manifest-path', str(root/'tools/workspace-check/Cargo.toml'),
        '--target-dir', str(target),
    ]
    assert invocation.read_text().splitlines() == [
        '--root', str(root), '--python', sys.executable,
    ]
