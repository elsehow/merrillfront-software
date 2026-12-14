"""Check both locked components using only synthetic development inputs."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
TOOL_PATH_RECORD = Path.home()/'.local/merrillfront-tools/path.txt'
BLOCKED = 2


def tool_path(record, ambient):
    """The bootstrap's recorded tool directories win over the caller's shell."""
    if record.is_file():
        return record.read_text().strip() + os.pathsep + ambient
    return ambient


def version(command, path, cwd):
    executable = shutil.which(command[0], path=path)
    if executable is None:
        return None
    result = subprocess.run([executable, *command[1:]], cwd=cwd, env={**os.environ, 'PATH': path},
                            capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else ''


def missing_prerequisites(root, path, record=TOOL_PATH_RECORD):
    """Pair everything the gate needs but cannot find with the command that supplies it."""
    shared = root/'shared'
    def on_path(directory):
        return f'add {directory} to {record} (colon-separated; tools/bootstrap_linux.py writes it on a new VM)'
    missing = []
    for component in ('shared', 'broker'):
        if not (root/component/'.venv/bin/python').is_file():
            missing.append((f'{component}/.venv', f'uv sync --locked --project {component}'))
    channel = tomllib.loads((shared/'rust-toolchain.toml').read_text())['toolchain']['channel']
    cargo = version(['cargo', '--version'], path, shared)
    if cargo is None:
        missing.append(('cargo', 'install rustup, then ' + on_path('~/.cargo/bin')))
    elif not cargo.startswith(f'cargo {channel}.'):
        missing.append((f'Rust {channel} (found {cargo or "no usable toolchain"})',
                        f'rustup toolchain install {channel} --component rustfmt,clippy'))
    spec = shared/'spec'
    lean_pin = (spec/'lean-toolchain').read_text().strip()
    lake = version(['lake', '--version'], path, spec) or ''
    if f"(Lean version {lean_pin.split(':v')[-1]})" not in lake:
        missing.append((f'Lake for {lean_pin}', f'install elan, run elan toolchain install {lean_pin}, then ' + on_path('~/.elan/bin')))
    return missing


def main():
    path = tool_path(TOOL_PATH_RECORD, os.environ.get('PATH', os.defpath))
    missing = missing_prerequisites(ROOT, path)
    if missing:
        print('The development gate cannot start, so nothing was checked:', file=sys.stderr)
        for what, fix in missing:
            print(f'  missing: {what}\n      fix: {fix}', file=sys.stderr)
        return BLOCKED
    env = {**os.environ, 'PATH': path}
    shared, broker = ROOT/'shared', ROOT/'broker'
    steps = [
        (ROOT, [sys.executable, str(ROOT/'tools/publish_boundary.py')]),
        (ROOT, [str(shared/'.venv/bin/python'), '-m', 'pytest', '--import-mode=importlib', '-q', str(ROOT/'tools')]),
        (shared/'spec', ['lake', '--wfail', 'build']),
        (ROOT, [str(shared/'.venv/bin/python'), str(shared/'tools/development_gate.py')]),
        (ROOT, [str(broker/'.venv/bin/python'), str(broker/'tools/development_gate.py'),
                '--shared-root', str(shared), '--binaries', str(shared/'target/debug'),
                '--shared-python', str(shared/'.venv/bin/python')]),
    ]
    failed = [' '.join(command) for cwd, command in steps
              if subprocess.run(command, cwd=cwd, env=env).returncode]
    for step in failed:
        print('FAILED:', step, file=sys.stderr, flush=True)
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
