"""Transport for the installed offline Rust readers."""
import json
import os
from pathlib import Path
from subprocess import SubprocessError, run


def binary():
    location = os.environ.get('MERRILLFRONT_BIN_DIR')
    if not location:
        return None
    directory = Path(location)
    if not directory.is_absolute():
        raise ValueError('Configure MERRILLFRONT_BIN_DIR with an absolute path')
    executable = directory / 'mf-broker-import'
    return executable if executable.is_file() else None


def read(*arguments, input_bytes=None):
    executable = binary()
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
