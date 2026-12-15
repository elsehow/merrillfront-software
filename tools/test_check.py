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


def test_native_gate_uses_an_explicit_executable(tmp_path):
    shared = tmp_path/'shared'
    solver = shared/'solvers'
    solver.mkdir(parents=True)
    (solver/'Cargo.toml').touch()
    tool(tmp_path/'bin', 'mf-milp', 'invented solver')
    binary = tmp_path/'bin/mf-milp'
    env = {'MERRILLFRONT_SOLVER_BIN': str(binary)}
    assert check.solver_stages(shared, env) == [(solver, ['cargo', 'fmt', '--check'])]
    assert env['MERRILLFRONT_SOLVER_BIN'] == str(binary)


def test_native_gate_can_build_the_locked_crate(tmp_path):
    shared = tmp_path/'shared'
    solver = shared/'solvers'
    solver.mkdir(parents=True)
    (solver/'Cargo.toml').touch()
    env = {}
    stages = check.solver_stages(shared, env)
    assert [command[:2] for _, command in stages] == [
        ['cargo', 'fmt'], ['cargo', 'test'], ['cargo', 'build'],
    ]
    assert all('--locked' in command for _, command in stages[1:])
    assert env['MERRILLFRONT_SOLVER_BIN'] == str(solver/'target/release/mf-milp')


def test_scip_only_adds_a_validation_stage(tmp_path):
    shared = tmp_path/'shared'
    solver = shared/'solvers'
    solver.mkdir(parents=True)
    (solver/'Cargo.toml').touch()
    normal = {}
    stages = check.solver_stages(shared, normal)
    env = {'SCIPOPTDIR': str(tmp_path/'scip')}
    validation = check.solver_stages(shared, env)
    assert validation[:-1] == stages
    _, command = validation[-1]
    assert command[:3] == ['cargo', 'test', '--locked']
    assert command[-2:] == ['--features', 'scip-validation']
    assert check.stage_environment(command, env)['LD_LIBRARY_PATH'] == str(tmp_path/'scip/lib')
    assert all('LD_LIBRARY_PATH' not in check.stage_environment(c, env) for _, c in stages)
    assert env['MERRILLFRONT_SOLVER_BIN'] == normal['MERRILLFRONT_SOLVER_BIN']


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
    path = pinned_tools(tmp_path)
    (Path(path)/'lake').write_text('#!/bin/sh\nif [ "$1" = --version ]; then echo "Lake (Lean version 4.36.0)"; exit 0; fi\n'
                                   f'echo "$PWD $*" > {tmp_path}/lake.ran\nexit 1\n')
    result = subprocess.run([sys.executable, str(root/'tools/check.py')], capture_output=True, text=True,
                            env={'PATH': path + ':/usr/bin:/bin', 'HOME': str(tmp_path/'home')})
    assert result.returncode == 1
    assert (tmp_path/'shared.ran').read_text().count('ran') == 2
    assert (tmp_path/'broker.ran').is_file()
    assert (tmp_path/'lake.ran').read_text().strip() == f"{root/'shared/spec'} --wfail build"
    assert result.stderr.count('FAILED:') == 5
