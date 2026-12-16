"""Transport for the installed offline Rust readers."""
import json
import os
from pathlib import Path
from subprocess import SubprocessError, run


def binary(*, required=False):
    location = os.environ.get('MERRILLFRONT_BIN_DIR')
    if location:
        directory = Path(location)
        if not directory.is_absolute():
            raise ValueError('Configure MERRILLFRONT_BIN_DIR with an absolute path')
        executable = directory / 'mf-broker-import'
        if executable.is_file():
            return executable
    elif required:
        root = Path(__file__).resolve().parents[2]
        for directory in (root.parent / 'bin', root / 'target' / 'debug', root / 'target' / 'release'):
            executable = directory / 'mf-broker-import'
            if executable.is_file():
                return executable
    if required:
        raise ValueError('Set MERRILLFRONT_BIN_DIR to the directory containing mf-broker-import')


def read(*arguments, input_bytes=None, required=False):
    executable = binary(required=required)
    if executable is None:
        return None
    try:
        response = run([executable, *arguments], input=input_bytes,
                       capture_output=True, timeout=30, check=True)
        return json.loads(response.stdout)
    except (OSError, SubprocessError, ValueError) as error:
        stderr = getattr(error, 'stderr', None)
        detail = stderr.decode(errors='replace').strip() if stderr else str(error)
        raise ValueError(detail) from error


def _original_bytes(raw):
    if not isinstance(raw, bytes) or len(raw) > 32 * 1024 * 1024:
        raise ValueError('Bounded original provider bytes required')
    return raw


def read_reference(command, raw, *arguments):
    return read('reference', command, '-', *arguments,
                input_bytes=_original_bytes(raw), required=True)


def read_reference_pair(command, first, second, *arguments):
    first, second = _original_bytes(first), _original_bytes(second)
    packet = len(first).to_bytes(4, 'big') + first + second
    return read('reference', command, '-', *arguments, input_bytes=packet, required=True)
