"""The gate names the command that unblocks it instead of dying on a missing file.

Replays the history of commits that landed with "full tools/check.py attempted
but blocked by missing shared/.venv/bin/python".
"""
import importlib.util
import os
from pathlib import Path
import subprocess
import sys

import pytest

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


@pytest.fixture(scope='module')
def native_gate():
    path = check.tool_path(check.TOOL_PATH_RECORD, os.environ.get('PATH', os.defpath))
    return check.build_runner(CHECK.parents[1], path)


def run_native(gate, root, path, home, **environment):
    return subprocess.run([gate, '--root', root, '--python', sys.executable],
                          capture_output=True, text=True,
                          env={'PATH': path + ':/usr/bin:/bin', 'HOME': str(home), **environment})


def solver_checkout(tmp_path):
    root = checkout(tmp_path)
    provision(root)
    (root/'tools').mkdir()
    (root/'tools/publish_boundary.py').write_text('pass\n')
    (root/'shared/solvers').mkdir()
    (root/'shared/solvers/Cargo.toml').touch()
    log = tmp_path/'cargo.log'
    path = Path(pinned_tools(tmp_path))
    (path/'cargo').write_text(
        '#!/bin/sh\nif [ "$1" = --version ]; then echo "cargo 1.95.0"; exit 0; fi\n'
        f'if [ "$PWD" = "{root}/shared/solvers" ]; then\n'
        f'printf "%s|%s|%s\\n" "$*" "$MERRILLFRONT_SOLVER_BIN" "$LD_LIBRARY_PATH" >> "{log}"\n'
        'fi\n')
    return root, path, log


def test_native_gate_uses_an_explicit_executable(tmp_path, native_gate):
    root, path, log = solver_checkout(tmp_path)
    tool(path, 'mf-milp', 'invented solver')
    binary = path/'mf-milp'
    result = run_native(native_gate, root, str(path), tmp_path/'home',
                        MERRILLFRONT_SOLVER_BIN=str(binary))
    assert result.returncode == 0, result.stderr
    assert log.read_text().splitlines() == [f'fmt --check|{binary}|']


def test_native_gate_can_build_the_locked_crate(tmp_path, native_gate):
    root, path, log = solver_checkout(tmp_path)
    result = run_native(native_gate, root, str(path), tmp_path/'home')
    assert result.returncode == 0, result.stderr
    target = root/'shared/solvers/target'
    binary = target/'release/mf-milp'
    assert log.read_text().splitlines() == [
        f'fmt --check|{binary}|',
        f'test --locked --release --target-dir {target}|{binary}|',
        f'build --locked --release --target-dir {target}|{binary}|',
    ]


def test_scip_only_adds_a_validation_stage(tmp_path, native_gate):
    root, path, log = solver_checkout(tmp_path)
    normal = run_native(native_gate, root, str(path), tmp_path/'home')
    assert normal.returncode == 0, normal.stderr
    stages = log.read_text().splitlines()
    log.unlink()
    scip = tmp_path/'scip'
    validation = run_native(native_gate, root, str(path), tmp_path/'home', SCIPOPTDIR=str(scip))
    assert validation.returncode == 0, validation.stderr
    validated = log.read_text().splitlines()
    assert validated[:-1] == stages
    command, solver, libraries = validated[-1].split('|')
    assert command.startswith('test --locked ') and command.endswith('--features scip-validation')
    assert libraries == str(scip/'lib')
    assert solver == str(root/'shared/solvers/target/release/mf-milp')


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


def test_a_failing_step_does_not_hide_the_steps_after_it(tmp_path, native_gate):
    root = checkout(tmp_path)
    provision(root)
    (root/'tools').mkdir()
    (root/'tools/check.py').write_bytes(CHECK.read_bytes())
    (root/'tools/publish_boundary.py').write_text('raise SystemExit("invented boundary failure")\n')
    for component in ('shared', 'broker'):
        (root/component/'.venv/bin/python').write_text(
            f'#!/bin/sh\necho ran >> {tmp_path}/{component}.ran\nexit 1\n')
    path = pinned_tools(tmp_path)
    (Path(path)/'lake').write_text('#!/bin/sh\nif [ "$1" = --version ]; then echo "Lake (Lean version 4.36.0)"; exit 0; fi\n'
                                   f'echo "$PWD $*" > {tmp_path}/lake.ran\nexit 1\n')
    result = run_native(native_gate, root, path, tmp_path/'home')
    assert result.returncode == 1
    test_directories = {p.parent.relative_to(CHECK.parents[1]/'shared').parts[:2]
                        for p in (CHECK.parents[1]/'shared/tools').rglob('test_*.py')}
    assert (tmp_path/'shared.ran').read_text().count('ran') == 1 + len(test_directories)
    assert all(f' -q {"/".join(directory)}' in result.stdout for directory in test_directories)
    assert (tmp_path/'broker.ran').is_file()
    assert (tmp_path/'lake.ran').read_text().strip() == f"{root/'shared/spec'} --wfail build"
    assert result.stderr.count('FAILED:') == 4 + len(test_directories)


def test_compatibility_entry_bootstraps_the_locked_native_runner(tmp_path, native_gate):
    root = checkout(tmp_path)
    provision(root)
    (root/'tools').mkdir()
    (root/'tools/check.py').write_bytes(CHECK.read_bytes())
    (root/'tools/publish_boundary.py').write_text('pass\n')
    target = root/'shared/target/workspace-check/debug'
    target.mkdir(parents=True)
    path = Path(pinned_tools(tmp_path))
    log = tmp_path/'bootstrap.log'
    (path/'cargo').write_text(
        '#!/bin/sh\nif [ "$1" = --version ]; then echo "cargo 1.95.0"; exit 0; fi\n'
        'if [ "$1 $2 $3" != "build --locked --offline" ]; then exit 0; fi\n'
        f'printf "%s\\n" "$*" > "{log}"\n'
        f'cp "{native_gate}" "{target}/mf-workspace-check"\n')
    result = subprocess.run([sys.executable, root/'tools/check.py'], capture_output=True, text=True,
                            env={'PATH': str(path) + ':/usr/bin:/bin', 'HOME': str(tmp_path/'home')})
    assert result.returncode == 0, result.stderr
    assert log.read_text().startswith('build --locked --offline --quiet --manifest-path ')
    assert 'Checking:' in result.stdout


def test_native_environment_excludes_private_inputs_and_credentials(tmp_path, native_gate):
    root, path, log = solver_checkout(tmp_path)
    (root/'tools/publish_boundary.py').write_text(
        'import os\n'
        'assert os.environ["CARGO_NET_OFFLINE"] == "true"\n'
        'assert "MERRILLFRONT_PLAN" not in os.environ\n'
        'assert "IBKR_FLEX_TOKEN" not in os.environ\n'
        'assert "AWS_SECRET_ACCESS_KEY" not in os.environ\n'
        'assert "PYTHONPATH" not in os.environ\n')
    environment = {'MERRILLFRONT_PLAN': '/invented/plan.yaml', 'IBKR_FLEX_TOKEN': 'invented',
                   'AWS_SECRET_ACCESS_KEY': 'invented', 'PYTHONPATH': '/invented/modules'}
    result = run_native(native_gate, root, str(path), tmp_path/'home', **environment)
    assert result.returncode == 0, result.stderr
    previous_log = log.read_text()
    denied = run_native(native_gate, root, str(path), tmp_path/'home', IBKR_PRIVATE_VALIDATION='1')
    assert denied.returncode == check.BLOCKED and 'private validation' in denied.stderr
    assert log.read_text() == previous_log


def test_native_gate_names_prerequisite_fixes_before_running_any_check(tmp_path, native_gate):
    root = checkout(tmp_path)
    home = tmp_path/'home'
    path = pinned_tools(tmp_path, cargo='cargo 1.85.0 (invented)')
    result = run_native(native_gate, root, path, home)
    assert result.returncode == check.BLOCKED
    assert not result.stdout
    assert 'fix: uv sync --locked --project shared' in result.stderr
    assert 'fix: uv sync --locked --project broker' in result.stderr
    assert 'fix: rustup toolchain install 1.95 --component rustfmt,clippy' in result.stderr
