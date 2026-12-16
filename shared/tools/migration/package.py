"""Build a destination-native installation from two reviewed source exports.

Run in an OS-confined build environment without household files or credentials.
This command supplies a clean child environment but is not itself a sandbox.
It never starts a private runtime or selects a release. Failed builds remain
unsealed for diagnosis; a sealed installation must never be rebuilt in place.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tools.migration import release

DATA_KEYS = ('MERRILLFRONT_LICENSED_GFD_DIR', 'MERRILLFRONT_MARKET_DATA_DIR',
             'MERRILLFRONT_HOUSING_DATA_DIR')


def reviewed_tree(root):
    """No unlisted files, links or history may hitchhike on an export."""
    root = release.absolute_root(root)
    receipt = json.loads((root/'export-receipt.json').read_text())
    if (receipt.get('kind') != 'reviewed_software_export'
            or receipt.get('git_history_included') is not False
            or not receipt.get('review_sha256') or not receipt.get('files')):
        raise ValueError('A reviewed source export is required')
    actual, directories = set(), set()
    for path in root.rglob('*'):
        if path.is_symlink():
            raise ValueError('Source exports cannot contain symlinks')
        if path.is_file():
            actual.add(path.relative_to(root).as_posix())
        elif path.is_dir():
            directories.add(path.relative_to(root).as_posix())
        else:
            raise ValueError('Source exports contain only ordinary files and directories')
    if actual != set(receipt['files']) | {'export-receipt.json'}:
        raise ValueError('Source export contains missing or unreviewed files')
    expected_directories = {parent.as_posix() for name in receipt['files']
                            for parent in Path(name).parents if parent != Path('.')}
    if directories != expected_directories:
        raise ValueError('Source export contains unreviewed directories')
    for name, row in receipt['files'].items():
        path = root/name
        if (Path(name).is_absolute() or '..' in Path(name).parts
                or not path.resolve().is_relative_to(root)
                or release.file_digest(path) != row['sha256']):
            raise ValueError('Source export differs from reviewed bytes')
    return receipt


def runtime_tree(root):
    """Only a standalone Python distribution with internal links is accepted."""
    root = release.absolute_root(root)
    release.inventory(root)
    python = root/'bin/python3'
    if not python.is_file() or not os.access(python, os.X_OK):
        raise ValueError('Python distribution lacks bin/python3')
    return python


def clean_environment(work, path, data):
    env = dict(PATH=path, LANG='en_US.UTF-8', HOME=str(work/'build-home'),
               TMPDIR=str(work/'tmp'), UV_CACHE_DIR=str(work/'uv-cache'),
               UV_PYTHON_DOWNLOADS='never', UV_LINK_MODE='copy', CARGO_BUILD_JOBS='2',
               CARGO_INCREMENTAL='0', CARGO_PROFILE_DEV_DEBUG='0',
               CARGO_PROFILE_DEV_OPT_LEVEL='2', RAYON_NUM_THREADS='2',
               PYTHONDONTWRITEBYTECODE='1')
    # Compilers and registries are explicit build dependencies. No default
    # credential helpers, forwarded agents or repository environment survive.
    env.update(data)
    return env


def solver_files(binary, libraries):
    paths = {'mf-milp': Path(binary)}
    for path in map(Path, libraries):
        if path.name.lower().startswith('libscip'):
            raise ValueError('SCIP is a validation dependency and cannot be packaged')
        if (not path.name.startswith('lib')
                or not ('.so' in path.name or path.suffix == '.dylib')
                or path.name in paths):
            raise ValueError('Specify each solver shared library by a unique filename')
        paths[path.name] = path
    if any(not path.is_absolute() or not path.is_file() for path in paths.values()):
        raise ValueError('Use absolute paths to the built solver executable and its shared libraries')
    if not os.access(paths['mf-milp'], os.X_OK):
        raise ValueError('The solver executable must have execute permission')
    return paths


def check_solver(binary, path):
    source = binary.parents[1]/'shared/solvers'
    result = subprocess.run([str(binary), '--build-inputs'], env={'PATH': path},
                            capture_output=True, text=True, check=True, timeout=10)
    expected = {name: (source/name).read_text() for name in
                ('Cargo.toml', 'Cargo.lock', 'src/main.rs', 'src/solver.rs')}
    if dict(json.loads(result.stdout)) != expected:
        raise ValueError('Prebuilt solver differs from the reviewed solver sources or lockfile')
    problem = {'variables': [{'lower': 0, 'upper': 1, 'integer': True, 'objective': 3}],
               'sense': 'maximize', 'time_limit_seconds': 2}
    result = subprocess.run([str(binary)], input=json.dumps(problem), env={'PATH': path},
                            capture_output=True, text=True, check=True, timeout=10)
    claims = json.loads(result.stdout)
    highs = claims.get('highs')
    if (set(claims) != {'highs'} or not isinstance(highs, dict)
            or highs.get('status') != 'optimal' or highs.get('values') != [1]
            or highs.get('objective') != 3 or highs.get('bound') != 3):
        raise ValueError('Installed solver failed its HiGHS-only check')


def build(shared, broker, python_runtime, destination, work, *, profile,
          tool_path, cargo_home, rustup_home, private_data=None, offline=False,
          uv_cache=None, solver_binary=None, solver_libraries=()):
    shared, broker = map(release.absolute_root, (shared, broker))
    reviewed_tree(shared); reviewed_tree(broker)
    native_rebalance = (shared/'solvers/Cargo.toml').is_file()
    native_import = release.has_native_broker_import(shared)
    if native_rebalance and solver_binary is None:
        raise ValueError('This reviewed export requires the built mf-milp executable')
    if not native_rebalance and (solver_binary is not None or solver_libraries):
        raise ValueError('The reviewed export does not contain the native solver source')
    solver_install = solver_files(solver_binary, solver_libraries) if native_rebalance else {}
    python_runtime = release.absolute_root(python_runtime)
    runtime_tree(python_runtime)
    destination, work = map(Path, (destination, work))
    for path in (destination, work):
        if (not path.is_absolute() or path.exists() or path.is_symlink()
                or path.resolve() != path):
            raise ValueError('Build and installation directories must be new canonical absolute paths')
        if any(path.is_relative_to(p) for p in (shared, broker, python_runtime)):
            raise ValueError('Build output must be outside its source inputs')
    if destination.is_relative_to(work) or work.is_relative_to(destination):
        raise ValueError('Build scratch and final installation must be separate')
    if profile not in ('demo', 'private'):
        raise ValueError('Choose demo or private explicitly')
    data = private_data or {}
    if (profile == 'demo' and data) or (profile == 'private' and set(data) != set(DATA_KEYS)):
        raise ValueError('Private builds require three explicit external datasets; demo accepts none')
    for path in data.values():
        release.absolute_root(path)
    for path in (cargo_home, rustup_home):
        release.absolute_root(path)
    if uv_cache is not None:
        release.absolute_root(uv_cache)
    # Even read-only registry configuration can invoke credentials or commands.
    if any((Path(cargo_home)/name).exists() for name in
           ('credentials', 'credentials.toml', 'config', 'config.toml')):
        raise ValueError('Use a build-only Cargo home without credentials/config')
    destination.mkdir(mode=0o700); work.mkdir(mode=0o700)
    for name in ('build-home', 'tmp'):
        (work/name).mkdir(mode=0o700)
    env = clean_environment(work, tool_path, {k:str(v) for k,v in data.items()})
    if uv_cache is not None:
        env['UV_CACHE_DIR'] = str(uv_cache)
    env.update(CARGO_HOME=str(cargo_home), RUSTUP_HOME=str(rustup_home),
               CARGO_TARGET_DIR=str(work/'target'))
    records = []

    def run(command, cwd):
        print('Building:', ' '.join(map(str, command)), flush=True)
        subprocess.run(list(map(str, command)), cwd=cwd, env=env, check=True)
        records.append(list(map(str, command)))

    shutil.copytree(python_runtime, destination/'python', symlinks=True)
    python = destination/'python/bin/python3'
    # Refuse moved distributions that still depend on their former location.
    check = subprocess.check_output([str(python), '-I', '-c',
        'import json,sys; print(json.dumps([sys.version_info[:3],sys.prefix]))'],
        env=env, text=True)
    version, prefix = json.loads(check)
    expected = (shared/'.python-version').read_text().strip()
    if '.'.join(map(str, version)) != expected or Path(prefix) != destination/'python':
        raise ValueError('Packaged Python version or prefix differs from the pinned standalone runtime')
    if (broker/'.python-version').read_text().strip() != expected:
        raise ValueError('Consumer Python versions differ')

    for name, source in [('shared', shared), ('broker', broker)]:
        shutil.copytree(source, destination/name)
        reviewed_tree(destination/name)
        # Build dependencies stay in scratch; only locked runtime packages enter
        # the installation. UV's project setting is explicit, not cwd discovery.
        run(['uv', 'sync', '--locked', '--no-dev', '--no-editable',
             *(['--offline'] if offline else []), '--python', python], destination/name)
    source_build = work/'shared'
    shutil.copytree(shared, source_build)
    reviewed_tree(source_build)
    native_binaries = (*release.NATIVE_BINARIES, 'mf-broker-import') if native_import else release.NATIVE_BINARIES
    run(['cargo', 'build', '--locked', *(['--offline'] if offline else []), '-p', 'cli',
         *(['-p', 'mf-broker-import'] if native_import else []),
         *(['--features', 'market/synthetic-data,home-cost/synthetic-data'] if profile == 'demo' else []),
         *(arg for name in native_binaries for arg in ('--bin', name))], source_build)
    (destination/'bin').mkdir()
    for name in native_binaries:
        shutil.copy2(work/'target/debug'/name, destination/'bin'/name)
    if native_rebalance:
        run(['cargo', 'build', '--locked', *(['--offline'] if offline else []), '-p', 'rebalance',
             *(['-p', 'market', '--features', 'market/synthetic-data'] if profile == 'demo' else []),
             '--bin', 'finplan-rebalance'], source_build)
        shutil.copy2(work/'target/debug/finplan-rebalance', destination/'bin/finplan-rebalance')
        for name, source in solver_install.items():
            shutil.copy2(source, destination/'bin'/name)
        check_solver(destination/'bin/mf-milp', tool_path)
    # Build identity is explicit; logs and input paths remain private for private builds.
    (destination/'build.json').write_text(json.dumps(dict(
        schema_version=1, profile=profile, commands=records,
        solver_files={name: release.file_digest(destination/'bin'/name) for name in solver_install},
        python_version=expected,
        builder_sha256=release.file_digest(Path(__file__)),
        private_data_embedded=profile == 'private'), indent=2)+'\n')
    return release.seal(destination, profile)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('shared', 'broker', 'python-runtime', 'destination', 'work', 'cargo-home', 'rustup-home'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--tool-path', required=True)
    parser.add_argument('--profile', choices=('demo', 'private'), required=True)
    parser.add_argument('--offline', action='store_true')
    parser.add_argument('--uv-cache', type=Path, help='Explicit dependency-only cache for offline builds')
    parser.add_argument('--private-data', type=Path,
                        help='Private JSON mapping of the three external dataset environment keys')
    parser.add_argument('--solver-bin', type=Path, help='Built destination-platform mf-milp executable')
    parser.add_argument('--solver-library', type=Path, action='append', default=[],
                        help='Shared library to install beside mf-milp, repeat as needed')
    args = parser.parse_args()
    data = json.loads(args.private_data.read_text()) if args.private_data else None
    sha = build(args.shared, args.broker, args.python_runtime, args.destination,
                args.work, profile=args.profile, tool_path=args.tool_path,
                cargo_home=args.cargo_home, rustup_home=args.rustup_home,
                private_data=data, offline=args.offline,
                uv_cache=args.uv_cache, solver_binary=args.solver_bin,
                solver_libraries=args.solver_library)
    print(json.dumps(dict(installation_sha256=sha, selected=False, started=False)))


if __name__ == '__main__':
    main()
