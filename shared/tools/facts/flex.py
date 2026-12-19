"""Validate and replay IBKR Activity Flex reports with the offline importer."""

from pathlib import Path

if __package__:
    from .native_readers import read
else:
    from native_readers import read


def _read(command, *paths, directory=None):
    return read('flex', command, *paths, directory=directory)


def write_bundle(source: Path, output: Path, *, directory=None):
    if not output.parent.is_dir():
        _read('check', source, directory=directory)
        output.parent.mkdir(parents=True, exist_ok=True)
    return Path(_read('write', source, output, directory=directory)['manifest'])


def verify_bundle(manifest: Path, *, directory=None):
    return _read('verify', manifest, directory=directory)
