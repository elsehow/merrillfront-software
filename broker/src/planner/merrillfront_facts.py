"""Transport to the installed Merrillfront broker readers."""
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
from .runtime import resources, executable, location


def script_path():
    return resources() / 'tools/facts/flex.py'


def importer_path():
    if not os.environ.get('MERRILLFRONT_BIN_DIR'):
        return None
    binary = location('MERRILLFRONT_BIN_DIR') / 'mf-broker-import'
    return binary if binary.is_file() else None


def read_native(*arguments):
    binary = importer_path()
    if binary is None:
        return None
    try:
        response = subprocess.run([binary, *arguments], text=True, capture_output=True,
                                  timeout=30, check=True)
        return json.loads(response.stdout)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = getattr(error, 'stderr', None) or str(error)
        raise ValueError(f'Merrillfront report verification failed: {detail.strip()}') from error


def verify_report(manifest):
    manifest = Path(manifest).resolve()
    native = read_native('flex', 'verify', manifest)
    if native is not None:
        return native
    script = script_path().resolve()
    audit = json.loads(manifest.read_text())
    paths = [manifest, script, script.with_name('activity.py')]
    for entry in audit['files'].values():
        path = (manifest.parent / entry['path']).resolve()
        if path.parent != manifest.parent:
            raise ValueError('Report input escaped its bundle')
        paths.append(path)
    digest = hashlib.sha256()
    for path in paths:
        digest.update(str(path).encode())
        digest.update(path.read_bytes())
    # Byte hashes, not mtimes: edits with preserved timestamps invalidate cache.
    return json.loads(_verified(str(script), str(manifest), digest.hexdigest()))


@lru_cache(maxsize=8)
def _verified(script, manifest, revision):
    return _run(script, 'verify', manifest)


def check_report(source):
    """Validate a downloaded XML without publishing or switching the plan."""
    source = Path(source).resolve()
    native = read_native('flex', 'check', source)
    return native if native is not None else json.loads(_run(str(script_path()), 'check', str(source)))


def _run(script, command, source):
    try:
        response = subprocess.run([str(executable('MERRILLFRONT_PYTHON')), script, command, source],
                                  text=True, capture_output=True, timeout=30, check=True)
        report = json.loads(response.stdout)
        if report.get('schema_version') != 2 or report.get('source_format') != 'ibkr-flex-xml':
            raise ValueError('Unsupported shared report response')
        return response.stdout
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = getattr(error, 'stderr', None) or str(error)
        raise ValueError(f'Merrillfront report verification failed: {detail.strip()}') from error
