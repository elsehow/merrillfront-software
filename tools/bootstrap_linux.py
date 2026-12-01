"""Install pinned developer tools as an unprivileged user on a clean Linux VM.

Requires system build tools, SSL development headers, Python 3 and Git. Never
runs with sudo, connects private services, configures Git credentials or starts
simulations. OS account/cgroup/network setup is a separate operator action.
"""
import hashlib
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
PINS = {
    'x86_64': {
        'uv': '0a1ab27383c28ef1c041f85cbbc609d8e3752dfb4b238d2ad97b208a52232baf',
        'rustup': '20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c',
    },
    'aarch64': {
        'uv': '416984484783a357170c43f98e7d2d203f1fb595d6b3b95131513c53e50986ef',
        'rustup': 'e3853c5a252fca15252d07cb23a1bdd9377a8c6f3efa01531109281ae47f841c',
    },
}


def download(url, path, expected):
    with urlopen(url, timeout=60) as response, path.open('xb') as output:
        shutil.copyfileobj(response, output)
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError('Official dependency checksum differs: '+path.name)


def main():
    machine = platform.machine()
    if os.geteuid() == 0 or platform.system() != 'Linux' or machine not in PINS:
        raise ValueError('Use an unprivileged Linux x86_64/aarch64 development account')
    home = Path.home()
    if any(os.environ.get(k) for k in ('SSH_AUTH_SOCK','GITHUB_TOKEN','GH_TOKEN','AWS_SECRET_ACCESS_KEY')):
        raise ValueError('Do not bootstrap with forwarded agents or provider credentials')
    tool_root = home/'.local/merrillfront-tools'
    if tool_root.exists():
        raise ValueError('Tool directory already exists; do not overwrite it')
    tool_root.mkdir(parents=True)
    env = {k:os.environ[k] for k in ('HOME','PATH','LANG','TERM') if k in os.environ}
    env.update(CARGO_BUILD_JOBS='2', CARGO_INCREMENTAL='0', RAYON_NUM_THREADS='2',
               RUST_TEST_THREADS='2', UV_PYTHON_DOWNLOADS='automatic')
    with tempfile.TemporaryDirectory(prefix='merrillfront-bootstrap-') as tmp:
        temporary = Path(tmp)
        uv_archive = temporary/'uv.tar.gz'
        download(f'https://github.com/astral-sh/uv/releases/download/0.9.21/uv-{machine}-unknown-linux-gnu.tar.gz',
                 uv_archive, PINS[machine]['uv'])
        with tarfile.open(uv_archive) as archive:
            for member in archive.getmembers():
                path = Path(member.name)
                if (path.is_absolute() or '..' in path.parts or not (member.isdir() or member.isfile())
                        or not path.parts or path.parts[0] != f'uv-{machine}-unknown-linux-gnu'):
                    raise ValueError('Unexpected uv archive member')
            archive.extractall(tool_root)
        uv = tool_root/f'uv-{machine}-unknown-linux-gnu/uv'
        rustup = temporary/'rustup-init'
        download(f'https://static.rust-lang.org/rustup/archive/1.28.2/{machine}-unknown-linux-gnu/rustup-init',
                 rustup, PINS[machine]['rustup'])
        rustup.chmod(0o700)
        subprocess.run([str(rustup), '-y', '--no-modify-path', '--profile', 'minimal',
                        '--default-toolchain', '1.95', '--component', 'rustfmt,clippy'], env=env, check=True)
        subprocess.run([str(uv), 'python', 'install', '3.12.12'], env=env, check=True)
        python = subprocess.check_output([str(uv), 'python', 'find', '3.12.12'], env=env, text=True).strip()
        subprocess.run([python, str(ROOT/'shared/tools/migration/install_node.py'),
                        '--destination', str(tool_root/'node')], env=env, check=True)
        path = ':'.join([str(tool_root/'node/bin'), str(uv.parent), str(home/'.cargo/bin'), '/usr/local/bin','/usr/bin','/bin'])
        env['PATH'] = path
        for component, frontend in [('shared','web'),('broker','.')]:
            subprocess.run([str(uv), 'sync', '--locked', '--python', python],
                           cwd=ROOT/component, env=env, check=True)
            subprocess.run(['npm', 'ci'], cwd=ROOT/component/frontend, env=env, check=True)
    # No mutation of shell startup files. The user/runner explicitly selects PATH.
    (tool_root/'path.txt').write_text(path+'\n')
    print('Tools installed; PATH is recorded in '+str(tool_root/'path.txt'))
    print('No gates, simulations, preview, repository push or release selection was started.')


if __name__ == '__main__':
    main()
