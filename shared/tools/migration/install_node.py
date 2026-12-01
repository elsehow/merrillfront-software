"""Install the pinned official Node runtime into an explicit development folder.

No shell startup files, global installations, credentials or project uploads.
This is a dependency installer, not the remote-agent confinement boundary.
"""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[2]


def target():
    system = {'Darwin':'darwin', 'Linux':'linux'}.get(platform.system())
    machine = {'arm64':'arm64','aarch64':'arm64','x86_64':'x64'}.get(platform.machine())
    if system is None or machine is None:
        raise ValueError('Unsupported development platform')
    return system+'-'+machine


def specification(architecture):
    spec = json.loads(Path(__file__).with_name('node_toolchain.json').read_text())
    if spec['version'] != (ROOT/'.node-version').read_text().strip():
        raise ValueError('Node version and checksum declaration differ')
    if architecture not in spec['sha256']:
        raise ValueError('No reviewed Node checksum for this platform')
    filename = f'node-v{spec["version"]}-{architecture}.tar.gz'
    return spec['version'], filename, spec['sha256'][architecture]


def extract(archive, destination, expected, prefix):
    with archive.open('rb') as stream:
        actual = hashlib.file_digest(stream, 'sha256').hexdigest()
    if actual != expected:
        raise ValueError('Node archive checksum differs from the pinned official digest')
    with tarfile.open(archive) as source:
        members = source.getmembers()
        if any(not member.name.startswith(prefix+'/') and member.name != prefix for member in members):
            raise ValueError('Unexpected Node archive root')
        source.extractall(destination, members=members, filter='data')
    return destination/prefix


def install(destination):
    destination = Path(destination).absolute()
    if destination.exists() or destination.is_symlink() or destination.resolve().is_relative_to(ROOT):
        raise ValueError('Use a new dependency directory outside installed application resources')
    version, filename, expected = specification(target())
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.node-install-',dir=destination.parent) as temporary:
        root = Path(temporary)
        archive = root/filename
        with urlopen(f'https://nodejs.org/dist/v{version}/{filename}',timeout=60) as response:
            with archive.open('xb') as output:
                shutil.copyfileobj(response, output)
        extracted = extract(archive, root, expected, filename.removesuffix('.tar.gz'))
        actual = subprocess.check_output([str(extracted/'bin/node'),'--version'],text=True).strip()
        if actual != 'v'+version:
            raise ValueError('Extracted Node version differs from the pin')
        if destination.exists() or destination.is_symlink():
            raise ValueError('Dependency destination appeared during installation')
        extracted.rename(destination)
    return destination/'bin'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--destination',type=Path,required=True)
    args = parser.parse_args()
    print(install(args.destination))
