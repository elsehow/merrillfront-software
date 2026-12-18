"""Operator rehearsal of a sealed, invented-input installation. No private reads."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--installation', type=Path, required=True)
parser.add_argument('--destination', type=Path, required=True)
parser.add_argument('--world-base', type=int, required=True)
parser.add_argument('--installer', type=Path,
                    default=Path(__file__).resolve().parents[1]/'shared/target/debug/mf-install')
args = parser.parse_args()
install = args.installation.resolve()
out = args.destination.resolve()
def verify(root, digest):
    subprocess.run([args.installer.resolve(strict=True), 'verify', '--root', root, '--sha256', digest],
                   check=True, stdout=subprocess.DEVNULL)


def file_digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


sha = file_digest(install/'installation.json')
verify(install, sha)
sys.path.insert(0, str(install/'shared'))
from tools.demo.create import create
from tools.runtime_launch import configure
from tools.trades import allocation
assert not out.exists(), 'Never overwrite a previous rehearsal'
create(out, app_root=install/'shared', binaries=install/'bin',
       python=install/'shared/.venv/bin/python', broker_root=install/'broker',
       broker_python=install/'broker/.venv/bin/python', world_base=args.world_base)
locations, env = configure(out/'runtime.json')
os.environ.clear(); os.environ.update(env)
Path(env['HOME']).mkdir(parents=True, exist_ok=True)
def record(name, data):
    (out/(name+'.json')).write_text(json.dumps(data, indent=2)+'\n')
start = time.monotonic()
study = allocation.execute(locations.plan, {'action':'planning-inputs'})
record('study', study)
selection = allocation.execute(locations.plan, dict(action='target', context_id=study['context_id'],
    selected=['earlierkids1'], selection_version=1))
record('selection-result', selection)
verify(install, sha)
receipt = dict(installation_sha256=sha, synthetic=True, installation_unchanged=True,
               worlds_generated=study['worlds_generated'], seconds=time.monotonic()-start)
record('rehearsal-receipt', receipt)
print('Sealed native demo planning inputs and selection passed', flush=True)
