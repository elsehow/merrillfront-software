"""Private content-addressed audit artifacts. Never tracked in Git."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile

from tools.runtime import state_dir


def root():
    return state_dir()/'trades'


def retain_json(kind, value):
    raw = json.dumps(value, sort_keys=True, allow_nan=False, indent=2).encode()
    revision = hashlib.sha256(raw).hexdigest()
    root().mkdir(parents=True, exist_ok=True, mode=0o700)
    directory = root()/kind
    directory.mkdir(parents=True, exist_ok=True)
    path = directory/f'{revision}.json'
    if not path.exists():
        fd, temporary = tempfile.mkstemp(dir=directory, prefix='.writing-')
        try:
            with os.fdopen(fd, 'wb') as out:
                out.write(raw)
            # Atomic creation without overwriting an immutable record.
            try:
                os.link(temporary, path)
            except FileExistsError:
                pass
        finally:
            os.unlink(temporary)
    if path.read_bytes() != raw:
        raise ValueError('Retained trade artifact does not match its content identity')
    return revision


def retain_run(source):
    files = {str(p.relative_to(source)):hashlib.sha256(p.read_bytes()).hexdigest()
             for p in sorted(source.rglob('*')) if p.is_file()}
    revision = hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()
    root().mkdir(parents=True, exist_ok=True, mode=0o700)
    parent = root()/'runs'
    parent.mkdir(parents=True, exist_ok=True)
    target = parent/revision
    if not target.exists():
        temporary = Path(tempfile.mkdtemp(dir=parent, prefix='.writing-'))
        try:
            shutil.copytree(source, temporary, dirs_exist_ok=True)
            (temporary/'manifest.json').write_text(json.dumps(files, sort_keys=True, indent=2))
            try:
                temporary.rename(target)
            except FileExistsError:
                pass
        finally:
            if temporary.exists():
                shutil.rmtree(temporary)
    verify_run(revision)
    return revision


def verify_run(revision):
    if len(revision) != 64 or any(c not in '0123456789abcdef' for c in revision):
        raise ValueError('Invalid retained run identity')
    target = root()/'runs'/revision
    manifest = json.loads((target/'manifest.json').read_text())
    if hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest() != revision:
        raise ValueError('Retained manifest was changed')
    for relative, digest in manifest.items():
        path = target/relative
        if not path.resolve().is_relative_to(target.resolve()) or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError('Retained snapshot or native scores were changed')
    return target
