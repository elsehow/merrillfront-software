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
saved = json.loads((allocation.root(locations.plan)/'selection.json').read_text())
prepared = allocation.execute(locations.plan, dict(action='native-search-prepare',
    context_id=study['context_id'], selection_id=allocation.selection_id(saved)))
record('prepared-result', prepared)
assert prepared['ready'] and prepared['worlds_generated'] == 0, prepared.get('blockers')
budget = prepared['maximum_path_evaluations']
assert set(budget) == {'scout', 'maximum_exploration', 'maximum_confirmation'}
assert all(type(value) is int and value >= 0 for value in budget.values())
assert sum(budget.values()) <= 100, 'Unexpected demo compute budget'
print('Native preflight passed:', prepared['maximum_path_evaluations'], 'maximum path evaluations', flush=True)
verify(install, sha)
publication = allocation.execute(locations.plan, dict(action='native-search-run',
    context_id=prepared['context_id'], attempt_id=prepared['attempt_id']))
record('publication-result', publication)
print('Native publication completed', flush=True)
base = allocation.root(locations.plan)
request = dict(selected=publication['selected'], chain=publication['policy']['chains'][publication['selected'][0]])
command = [env['MERRILLFRONT_PYTHON'], str(install/'shared/tools/runs/tpaw_preview.py'),
    '--study', str(base/publication['context_id']/'study'), '--bin', str(install/'bin/finplan'),
    '--out', str(out/'check-cache'), '--native-evaluation', env['MERRILLFRONT_NATIVE_EVALUATION'],
    '--recommendation', str(base/'recommendations'/(publication['content_sha256']+'.json'))]
results = {}
cache_inventories = {}
receipt = dict(installation_sha256=sha, synthetic=True, maximum_path_evaluations=prepared['maximum_path_evaluations'], checks=[])
for phase, compute in [('pending',False), ('compute',True), ('cached',False)]:
    before=time.monotonic()
    proc=subprocess.run(command+(['--compute-native'] if compute else []), env=env,
        input=json.dumps(request), text=True, capture_output=True, timeout=1800, cwd=out)
    (out/(phase+'.stdout')).write_text(proc.stdout)
    (out/(phase+'.stderr')).write_text(proc.stderr)
    receipt['checks'].append(dict(phase=phase, returncode=proc.returncode, seconds=time.monotonic()-before))
    if phase == 'pending':
        assert proc.returncode != 0 and 'explicit calculation' in proc.stderr, proc.stderr[-1500:]
    else:
        assert proc.returncode == 0, proc.stderr[-1500:]
        results[phase]=json.loads(proc.stdout)
        cache_inventories[phase] = {str(p.relative_to(out/'check-cache')):file_digest(p)
            for p in (out/'check-cache').rglob('*') if p.is_file()}
    print('Check:', phase, proc.returncode, flush=True)
assert results['compute']['cache_hit'] is False
assert results['cached']['cache_hit'] is True
assert cache_inventories['compute'] == cache_inventories['cached'], 'Cached native evidence changed'
for result in results.values():
    # Per-mode receipt hashes include computed_lives/cache_hit, so differ on a
    # cache read. The complete native cache inventory above must remain equal.
    for key in ('cache_hit', 'content_sha256', 'source_receipts'):
        result.pop(key, None)
assert results['compute'] == results['cached'], 'Cached modeled results changed'
verify(install, sha)
receipt.update(installation_unchanged=True, check_cache_equivalent=True, seconds=time.monotonic()-start)
record('rehearsal-receipt', receipt)
print('Sealed native demo and Check cache passed', flush=True)
