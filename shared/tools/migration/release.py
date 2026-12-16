"""Seal and verify a destination-native installation; select it locally.

This is an integrity mechanism, not source review or private-input validation.
The private operator supplies the reviewed manifest digest and an exact runtime
configuration. Selection never starts processes, copies household state, or
changes frozen evidence. An older selection must be revalidated before rollback.
"""
from pathlib import Path
import argparse
import fcntl
import hashlib
import json
import os
import platform
import subprocess
import tempfile

MANIFEST = 'installation.json'
COMPONENTS = ('shared', 'broker')
NATIVE_BINARIES = ('finplan', 'finplan-tax', 'finplan-tpaw-preview')
FORBIDDEN = {'.git', '.env', '.aws', '.ssh', '.codex', '.agents', '.tk', '.beads'}


def has_native_broker_import(shared):
    return (shared/'crates/broker-import/Cargo.toml').is_file()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'))+'\n').encode()


def file_digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def absolute_root(value):
    path = Path(value)
    if not path.is_absolute() or path.is_symlink() or path.resolve() != path:
        raise ValueError('Use a canonical absolute directory, without symlink parents')
    if not path.is_dir():
        raise ValueError('Installation directory is missing')
    return path


def inventory(root):
    """Include dependencies and links; reject external interpreter dependencies."""
    rows = {}
    for path in sorted(root.rglob('*')):
        name = path.relative_to(root).as_posix()
        if name == MANIFEST:
            continue
        if any(p in FORBIDDEN or p.startswith('.env.') for p in path.relative_to(root).parts):
            raise ValueError('Installation contains forbidden private/history paths')
        if path.is_symlink():
            target = path.resolve(strict=True)
            if not target.is_relative_to(root):
                raise ValueError('Installation has an external dependency: '+name)
            rows[name] = {'kind': 'symlink', 'target': os.readlink(path)}
        elif path.is_file():
            rows[name] = {'kind': 'file', 'sha256': file_digest(path),
                          'mode': path.stat().st_mode & 0o777}
        elif path.is_dir():
            rows[name] = {'kind': 'directory', 'mode': path.stat().st_mode & 0o777}
        else:
            raise ValueError('Installation contains a non-file resource: '+name)
    return rows


def source_receipts(root):
    sources = {}
    for component in COMPONENTS:
        receipt = root/component/'export-receipt.json'
        data = json.loads(receipt.read_bytes())
        if (data.get('kind') != 'reviewed_software_export'
                or data.get('git_history_included') is not False
                or not data.get('files') or not data.get('review_sha256')):
            raise ValueError('A reviewed source export is required for each component')
        for name, row in data['files'].items():
            path = root/component/name
            if (Path(name).is_absolute() or '..' in Path(name).parts
                    or path.is_symlink() or not path.resolve().is_relative_to(root/component)
                    or file_digest(path) != row['sha256']):
                raise ValueError('Installed source differs from its reviewed export')
        sources[component] = file_digest(receipt)
    return sources


def seal(root, profile):
    """Call only after a private-free, native-platform build at its final path."""
    root = absolute_root(root)
    if profile not in ('demo', 'private'):
        raise ValueError('Choose an explicit data profile')
    if (root/MANIFEST).exists():
        raise ValueError('Never reseal an installation in place')
    sources = source_receipts(root)
    # No inferred dependency paths: interpreters must be packaged inside the root.
    required = [*(f'bin/{name}' for name in NATIVE_BINARIES),
                'shared/.venv/bin/python', 'broker/.venv/bin/python']
    if has_native_broker_import(root/'shared'):
        required.append('bin/mf-broker-import')
    if (root/'shared/solvers/Cargo.toml').is_file():
        required.extend(['bin/finplan-rebalance', 'bin/mf-milp'])
    for name in required:
        if not (root/name).is_file():
            raise ValueError('Missing installed runtime component: '+name)
        if '/bin/' in '/'+name and not os.access(root/name, os.X_OK):
            raise ValueError('Installed executable lacks execute permission: '+name)
    inventory(root)  # refuse escaping links before changing permissions
    result = subprocess.run([str(root/'bin/finplan'), 'runtime-info'],
                            env={'PATH': os.defpath}, capture_output=True,
                            text=True, check=True, timeout=10)
    native_profile = json.loads(result.stdout)
    synthetic = profile == 'demo'
    if (native_profile.get('synthetic_data') is not synthetic
            or native_profile.get('synthetic_housing_data') is not synthetic):
        raise ValueError('Native binary does not match the declared data profile')
    for path in sorted(root.rglob('*'), reverse=True):
        if not path.is_symlink():
            path.chmod(0o555 if path.is_dir() or path.stat().st_mode & 0o111 else 0o444)
    manifest = {'schema_version': 1, 'kind': 'sealed_native_installation',
                'root': str(root), 'platform': platform.system(),
                'machine': platform.machine(), 'profile': profile,
                'native_profile': native_profile,
                'distribution': 'private-only' if profile == 'private' else 'reviewed-development',
                'sources': sources, 'files': inventory(root)}
    data = encoded(manifest)
    with (root/MANIFEST).open('xb') as stream:
        stream.write(data)
    (root/MANIFEST).chmod(0o444)
    root.chmod(0o555)
    return digest(data)


def verify(root, expected_digest):
    root = absolute_root(root)
    data = (root/MANIFEST).read_bytes()
    if digest(data) != expected_digest:
        raise ValueError('Installation manifest differs from the selected digest')
    manifest = json.loads(data)
    if (manifest.get('schema_version') != 1
            or manifest.get('kind') != 'sealed_native_installation'
            or manifest.get('root') != str(root)
            or manifest.get('platform') != platform.system()
            or manifest.get('machine') != platform.machine()):
        raise ValueError('Installation path or native platform differs')
    if root.stat().st_mode & 0o222 or (root/MANIFEST).stat().st_mode & 0o222:
        raise ValueError('Installation must be read-only')
    if inventory(root) != manifest['files'] or source_receipts(root) != manifest['sources']:
        raise ValueError('Installation contents changed')
    return manifest


def select(root, expected_digest, runtime_config, validation, registry, expected_current):
    """Private-side selection after separate validation. No process is started.

    The validation record is a private operator attestation, not cryptographic
    proof. Bind its exact bytes in the local selection history. It must cover the
    complete input closure, consumer compatibility and a native preflight.
    """
    manifest = verify(root, expected_digest)
    root = Path(root)
    runtime_config = Path(runtime_config).resolve(strict=True)
    validation = Path(validation).resolve(strict=True)
    registry = Path(registry).absolute()
    if any(p.is_relative_to(root) for p in (runtime_config, validation, registry)):
        raise ValueError('Configuration, validation and selection stay outside installation')
    record = json.loads(validation.read_bytes())
    required = {'facts', 'input_closure', 'shared_consumers', 'native_preflight'}
    if (record.get('schema_version') != 1
            or record.get('installation_sha256') != expected_digest
            or record.get('runtime_sha256') != file_digest(runtime_config)
            or not record.get('inputs')
            or set(record.get('checks', {})) != required
            or any(record['checks'][key] is not True for key in required)):
        raise ValueError('Exact private validation is required before selection or rollback')
    for name, expected in record['inputs'].items():
        path = Path(name)
        if not path.is_absolute() or file_digest(path) != expected:
            raise ValueError('Validated private input changed')
    config = json.loads(runtime_config.read_bytes())
    env = config.get('environment', {})
    bindings = {'MERRILLFRONT_APP_ROOT': root/'shared',
                'IBKR_TRANSITION_APP_ROOT': root/'broker',
                'MERRILLFRONT_BIN_DIR': root/'bin',
                'MERRILLFRONT_PYTHON': root/'shared/.venv/bin/python',
                'IBKR_TRANSITION_PYTHON': root/'broker/.venv/bin/python'}
    if (config.get('schema_version') != 1
            or any(env.get(k) != str(v) for k, v in bindings.items())
            or env.get('MERRILLFRONT_MODE') != manifest['profile']):
        raise ValueError('Runtime configuration does not select this installation')
    plan = Path(env.get('MERRILLFRONT_PLAN', ''))
    state = Path(env.get('MERRILLFRONT_STATE_DIR', ''))
    if (not plan.is_absolute() or str(plan) not in record['inputs']
            or not state.is_absolute() or state.resolve().is_relative_to(root)
            or plan.resolve().is_relative_to(state.resolve())
            or state.resolve().is_relative_to(plan.parent.resolve())):
        raise ValueError('Select a validated plan and separate external writable state')
    # A caller must explicitly acknowledge the existing selection. Lock the
    # compare-and-swap so parallel promotions cannot overwrite one another.
    registry.mkdir(parents=True, exist_ok=True, mode=0o700)
    with (registry/'selection.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        current = registry/'current.json'
        previous = file_digest(current) if current.exists() else None
        if previous != expected_current:
            raise ValueError('Selection changed; review the current installation first')
        selection = {'schema_version': 1, 'installation': str(root),
                     'installation_sha256': expected_digest,
                     'runtime': str(runtime_config), 'runtime_sha256': file_digest(runtime_config),
                     'validation_sha256': file_digest(validation), 'previous': previous,
                     'started': False}
        data = encoded(selection)
        history = registry/'history'; history.mkdir(exist_ok=True, mode=0o700)
        if current.exists():
            saved = history/(previous+'.json')
            if saved.exists() and saved.read_bytes() != current.read_bytes():
                raise ValueError('Selection history integrity failure')
            if not saved.exists():
                with saved.open('xb') as stream:
                    stream.write(current.read_bytes())
        with tempfile.NamedTemporaryFile(dir=registry, delete=False) as temp:
            temp.write(data); temp.flush(); os.fsync(temp.fileno())
            temporary = Path(temp.name)
        os.replace(temporary, current)
        return digest(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    sealing = sub.add_parser('seal')
    sealing.add_argument('--root', type=Path, required=True)
    sealing.add_argument('--profile', choices=['demo', 'private'], required=True)
    verification = sub.add_parser('verify')
    verification.add_argument('--root', type=Path, required=True)
    verification.add_argument('--sha256', required=True)
    selection = sub.add_parser('select')
    for name in ('root', 'runtime-config', 'validation', 'registry'):
        selection.add_argument('--'+name, type=Path, required=True)
    selection.add_argument('--sha256', required=True)
    selection.add_argument('--expected-current', required=True, help='Current selection digest, or none')
    args = parser.parse_args()
    if args.command == 'seal':
        print(seal(args.root, args.profile))
    elif args.command == 'verify':
        verify(args.root, args.sha256)
        print('Verified installation')
    else:
        print(select(args.root, args.sha256, args.runtime_config, args.validation,
                     args.registry, None if args.expected_current == 'none' else args.expected_current))


if __name__ == '__main__':
    main()
