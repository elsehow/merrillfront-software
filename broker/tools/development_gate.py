"""Run broker tests with explicitly selected shared software and invented inputs."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def environment(inherited):
    """Only the listed variables enter the tests. Environment hygiene, not an OS sandbox."""
    if inherited.get('IBKR_PRIVATE_VALIDATION') == '1':
        raise ValueError('Development gate cannot run private validation')
    env = {key: inherited[key] for key in ('PATH', 'HOME', 'TMPDIR', 'LANG') if key in inherited}
    if solver := inherited.get('MERRILLFRONT_SOLVER_BIN'):
        env['MERRILLFRONT_SOLVER_BIN'] = solver
        if libraries := inherited.get('LD_LIBRARY_PATH'):
            env['LD_LIBRARY_PATH'] = libraries
    env.update(PYTHONDONTWRITEBYTECODE='1', RAYON_NUM_THREADS='2',
               OPENBLAS_NUM_THREADS='2', OMP_NUM_THREADS='2')
    return env


def run(shared_root, binaries, shared_python):
    for path in (shared_root, binaries, shared_python):
        if not path.is_absolute() or not path.exists():
            raise ValueError('Shared software locations must be existing absolute paths')
    env = environment(os.environ)
    with tempfile.TemporaryDirectory(prefix='ibkr-development-') as temporary:
        destination = Path(temporary) / 'demo'
        subprocess.run([
            str(shared_python), str(shared_root / 'tools/demo/create.py'),
            '--destination', str(destination), '--app-root', str(shared_root),
            '--binaries', str(binaries), '--python', str(shared_python),
            '--broker-root', str(ROOT), '--broker-python', sys.executable,
        ], cwd=temporary, env=env, check=True)
        env.update(json.loads((destination / 'runtime.json').read_text())['environment'])
        # Creation describes invented accounting inputs; it never runs a study.
        subprocess.run([sys.executable, '-m', 'pytest', '--no-cov', '-q'],
                       cwd=ROOT, env=env, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('shared-root', 'binaries', 'shared-python'):
        parser.add_argument('--' + key, type=Path, required=True)
    args = parser.parse_args()
    run(args.shared_root, args.binaries, args.shared_python)
