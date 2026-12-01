"""Synthetic full-native opening-trade benchmark; no household inputs accepted.

Run this same file locally or over SSH. Completed jobs are verified and reused;
SIGTERM cancels the active native process and leaves completed jobs resumable.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def fixture(root):
    lots = [dict(symbol=('AAPL', 'MSFT', 'AMZN', 'GOOG')[i % 4], quantity=100, value_usd=10000,
                 basis_usd=12000 if i % 3 == 0 else 8000, basis_cad=(12000 if i % 3 == 0 else 8000)/.73,
                 acquired='2020-01-02') for i in range(120)]
    lots += [dict(symbol='VGSH', quantity=100, value_usd=10000, basis_usd=10000,
                  basis_cad=10000/.73, acquired='2020-01-02') for _ in range(20)]
    (root/'lots.csv').write_text('Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass\n'+''.join(
        f"{x['symbol']},100,{x['value_usd']},{x['basis_usd']},20200102;120000,20200102;120000,STK\n" for x in lots))
    (root/'plan.yaml').write_text('''evaluation_date: 2026-10-05
tax: proportional
members: [{name: alice, birth_year: 1980, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, lots_file: lots.csv}]
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 30000, end_year: 2085}]
  flexible: [{name: travel, amount_per_yr: 12000, end_year: 2085}]
goals:
  - id: travel
    priority: 1
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
opening_tax_year:
  as_of: 2026-10-05
  provenance: synthetic benchmark
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: synthetic}
  tax_paid_cad: {}
  remaining_income: {}
''')
    request = dict(schema_version=2, account='broker', as_of='2026-10-05', source_revision='a'*64,
                   cash_usd=0, cad_per_usd=1.5, lots=lots,
                   candidates=[dict(id='baseline', sales=[], buys=[], fees_usd=0),
                               dict(id='harvest', sales=[dict(lot=0, fraction=1)],
                                    buys=[dict(symbol='VTI', quantity=99, value_usd=9999)], fees_usd=1)])
    (root/'trades.json').write_text(json.dumps(request, sort_keys=True))
    risk = dict(schema_version=1, method='empirical-relative-gross-core-bootstrap-v2', calibrated_on='2026-10-05',
                block_months=3, months=list(map(str, range(24))),
                securities={s:[1 + (.03 if i % 2 else -.03) for i in range(24)]
                            for s in ('AAPL','MSFT','AMZN','GOOG')}, provenance=dict(synthetic=True))
    risk['securities'].update({s:[1.0]*24 for s in ('VT','VTI','SYNTH_STOCKS')})
    (root/'risk.json').write_text(json.dumps(risk, sort_keys=True))


def run(binary, output, paths, workers):
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    with (output/'.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise ValueError('Benchmark is already running in this output directory') from error
        return _run_locked(binary, output, paths, workers)


def _run_locked(binary, output, paths, workers):
    binary, output = Path(binary).resolve(), Path(output).resolve()
    data_root = Path(__file__).resolve().parents[2]/'crates/sim/data'
    runtime_files = sorted(data_root.rglob('*.toml'))
    runtime_hashes = {str(p.relative_to(data_root)):digest(p) for p in runtime_files}
    if not runtime_hashes:
        raise ValueError('Synthetic benchmark needs the vendored lifecycle tables')
    runtime_env = dict(MERRILLFRONT_MORTALITY_TABLE=str(data_root/'mortality/statcan_life_table_2026.toml'),
                       MERRILLFRONT_DISABILITY_DIR=str(data_root/'disability'),
                       MERRILLFRONT_UNEMPLOYMENT_DIR=str(data_root/'unemployment'))
    if not paths or not workers or any(n < 2 or n > 4096 for n in paths) or any(w < 1 for w in workers):
        raise ValueError('Use 2–4096 paths and positive worker counts')
    if len(set(paths)) != len(paths) or len(set(workers)) != len(workers):
        raise ValueError('Duplicate benchmark jobs')
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        staged=Path(temp); fixture(staged)
        inputs={p.name:digest(p) for p in staged.iterdir()}
        identity=dict(schema_version=1, synthetic=True, executable_sha256=digest(binary),
                      runner_sha256=digest(__file__), inputs=inputs, runtime_data=runtime_hashes,
                      paths=paths, workers=workers)
        manifest=output/'manifest.json'
        if manifest.exists() and json.loads(manifest.read_text()) != identity:
            raise ValueError('Benchmark identity changed; choose a fresh output directory')
        manifest.write_text(json.dumps(identity, indent=2))
        for p in staged.iterdir():
            dest=output/p.name
            if dest.exists() and digest(dest) != inputs[p.name]:
                raise ValueError('Benchmark input was changed')
            dest.write_bytes(p.read_bytes())
    def cancel(*_):
        raise KeyboardInterrupt
    old = signal.signal(signal.SIGTERM, cancel)
    completed=[]
    try:
        for n in paths:
            for w in workers:
                folder=output/f'{n}p-{w}w'; receipt=folder/'receipt.json'
                if receipt.exists():
                    prior=json.loads(receipt.read_text())
                    if any(digest(folder/name) != sha for name,sha in prior['files'].items()):
                        raise ValueError('Completed benchmark artifact changed')
                    completed.append(prior); continue
                folder.mkdir(exist_ok=True)
                trial=dict(strategy='fixed-e90', params=dict(gamma=4, additional_spending_tilt=0, time_preference=.01),
                           seeds=list(range(42,42+n)), tail_alpha=.1)
                (folder/'trial.json').write_text(json.dumps(trial))
                command=[str(binary),'score','--plan',str(output/'plan.yaml'),'--trial',str(folder/'trial.json'),
                         '--opening_trades',str(output/'trades.json'),'--security_risk',str(output/'risk.json'),
                         '--emit_goal_scorecard','--emit_per_path','--goal_scores_per_path_csv',str(folder/'scores.csv')]
                started=time.monotonic()
                with (folder/'score.jsonl').open('w') as out, (folder/'stderr.log').open('w') as err:
                    child=subprocess.Popen(command,stdout=out,stderr=err,start_new_session=True,
                                           env={**os.environ,**runtime_env,'RAYON_NUM_THREADS':str(w)})
                    try:
                        code=child.wait(timeout=7200)
                    except (KeyboardInterrupt, subprocess.TimeoutExpired):
                        try:
                            os.killpg(child.pid, signal.SIGTERM)
                        except ProcessLookupError:
                            pass
                        child.wait()
                        raise
                if code: raise RuntimeError(f'Native benchmark failed; see {folder}/stderr.log')
                rows=[json.loads(line) for line in (folder/'score.jsonl').read_text().splitlines()]
                if len(rows)!=3 or rows[0]['per_path']!=rows[1]['per_path']:
                    raise ValueError('Native no-op parity failed')
                for row in rows:
                    if [p['seed'] for p in row['per_path']] != trial['seeds']:
                        raise ValueError('Native seed roster mismatch')
                files={p.name:digest(p) for p in folder.iterdir() if p.is_file()}
                record=dict(paths=n, workers=w, seconds=time.monotonic()-started, files=files)
                receipt.write_text(json.dumps(record,indent=2)); completed.append(record)
                print(json.dumps({k:record[k] for k in ('paths','workers','seconds')}),flush=True)
        # Worker count must not change paired path outcomes on the same build.
        for n in paths:
            outputs=[(output/f'{n}p-{w}w'/'score.jsonl').read_text().splitlines() for w in workers]
            outcomes=[[r['per_path'] for r in map(json.loads, rows)] for rows in outputs]
            if any(x != outcomes[0] for x in outcomes[1:]):
                raise ValueError('Worker-count parity failed')
        if digest(binary) != identity['executable_sha256']:
            raise ValueError('Executable changed during benchmark')
        if any(digest(p) != runtime_hashes[str(p.relative_to(data_root))] for p in runtime_files):
            raise ValueError('Runtime data changed during benchmark')
        (output/'summary.json').write_text(json.dumps(dict(identity=identity, complete=True,
            worker_parity=True, runs=[{k:r[k] for k in ('paths','workers','seconds')} for r in completed]),indent=2))
    finally:
        signal.signal(signal.SIGTERM, old)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--binary',required=True);p.add_argument('--output',required=True)
    p.add_argument('--paths',type=int,nargs='+',default=[8,32]);p.add_argument('--workers',type=int,nargs='+',default=[1,2])
    a=p.parse_args()
    run(a.binary,a.output,a.paths,a.workers)
