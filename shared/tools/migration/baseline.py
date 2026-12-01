"""Capture a local PRIVATE migration archive; never a development export.

Archives both tracked and ignored evidence. Rebuildable dependency/build folders
are omitted. Every retained regular file is hashed, copied, and checked again.
Symlinks are recorded without following them. No credentials or contents printed.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys

OMIT = {'target', 'node_modules', '.venv', '__pycache__', '.pytest_cache',
        '.mypy_cache', '.ruff_cache', '.DS_Store'}


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def inventory(root):
    for directory, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d not in OMIT)
        for name in sorted(files + [d for d in dirs if (Path(directory)/d).is_symlink()]):
            path = Path(directory)/name
            if name in OMIT:
                continue
            relative = str(path.relative_to(root))
            metadata = path.lstat()
            if stat.S_ISLNK(metadata.st_mode):
                yield relative, dict(kind='symlink', target=os.readlink(path))
            elif stat.S_ISREG(metadata.st_mode):
                yield relative, dict(kind='file', bytes=metadata.st_size,
                                     mode=stat.S_IMODE(metadata.st_mode), sha256=sha(path))
            elif stat.S_ISSOCK(metadata.st_mode):
                yield relative, dict(kind='runtime_socket_not_archived')
            else:
                raise ValueError(f'Unsupported filesystem entry: {relative}')


def category(relative):
    """Conservative triage, never an export authorization."""
    p = Path(relative)
    if p.parts[0] == '.git':
        return 'private_git_history'
    if p.parts[0] in {'config', 'data', '.tk', '.beads', 'docs', 'notes'} or relative.startswith(('web/public/', 'tools/bo/studies/')):
        return 'private_or_review_required'
    if p.name.startswith('.') or p.suffix in {'.log', '.xml', '.xlsx', '.pdf', '.png', '.jpg'}:
        return 'private_or_review_required'
    return 'software_candidate_requires_review'


def git(root, *args):
    return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()


def capture(root, destination):
    root, destination = root.resolve(strict=True), destination.resolve()
    if destination.is_relative_to(root):
        raise ValueError('Private archive must be outside the source checkout')
    destination.mkdir(mode=0o700, parents=True, exist_ok=False)
    objects = destination/'objects'
    objects.mkdir(mode=0o700)
    files = {}
    for name, expected in inventory(root):
        src = root/name
        if expected['kind'] == 'file':
            dst = objects/expected['sha256']
            if dst.exists():
                files[name] = dict(expected, category=category(name))
                continue
            if sys.platform == 'darwin':
                # APFS copy-on-write clone: distinct inode; later source writes
                # do not alter the archive. This is NOT an off-device backup.
                subprocess.run(['/bin/cp', '-cp', str(src), str(dst)], check=True)
            else:
                shutil.copy2(src, dst)
            if sha(dst) != expected['sha256'] or sha(src) != expected['sha256']:
                raise ValueError(f'Source changed during capture: {name}')
        files[name] = dict(expected, category=category(name))
    manifest = dict(schema_version=1, kind='private_migration_archive',
                    source=str(root), head=git(root, 'rev-parse', 'HEAD'),
                    branch=git(root, 'branch', '--show-current'),
                    status=git(root, 'status', '--porcelain=v1', '--untracked-files=all'),
                    omitted_rebuildable_names=sorted(OMIT), files=files,
                    export_authorized=False, off_device_backup=False)
    (destination/'manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    return manifest


def verify(destination):
    manifest = json.loads((destination/'manifest.json').read_text())
    for entry in manifest['files'].values():
        if entry['kind'] == 'file' and sha(destination/'objects'/entry['sha256']) != entry['sha256']:
            raise ValueError('Private archive does not match its manifest')
    return len(manifest['files'])


def restore(destination, target, names=None):
    """Restore into a NEW directory; never overlay a live checkout."""
    manifest = json.loads((destination/'manifest.json').read_text())
    target.mkdir(mode=0o700, parents=True, exist_ok=False)
    selected = manifest['files'] if names is None else {n:manifest['files'][n] for n in names}
    for name, entry in selected.items():
        relative = Path(name)
        if relative.is_absolute() or '..' in relative.parts:
            raise ValueError('Unsafe archive member')
        if entry['kind'] == 'runtime_socket_not_archived':
            continue
        path = target/relative
        path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        if not path.parent.resolve().is_relative_to(target.resolve()):
            raise ValueError('Archive member escapes restore root')
        if entry['kind'] == 'symlink':
            path.symlink_to(entry['target'])
        else:
            blob = destination/'objects'/entry['sha256']
            if sha(blob) != entry['sha256']:
                raise ValueError('Private archive does not match its manifest')
            shutil.copyfile(blob,path)
            path.chmod(entry['mode'])
            if sha(path) != entry['sha256']:
                raise ValueError('Restored bytes differ from archive')
    return len(selected)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='command', required=True)
    c = sub.add_parser('capture'); c.add_argument('source',type=Path); c.add_argument('destination',type=Path)
    v = sub.add_parser('verify'); v.add_argument('destination',type=Path)
    a = p.parse_args()
    if a.command == 'capture':
        m = capture(a.source,a.destination)
        print(json.dumps(dict(captured_files=len(m['files']), logical_bytes=sum(v.get('bytes',0) for v in m['files'].values()), export_authorized=False)))
    else:
        print(json.dumps(dict(verified_files=verify(a.destination), export_authorized=False)))


if __name__ == '__main__':
    main()
