"""Reproducible diagnostic of exact opening candidates on a retained household.

Uses native score/goal-diff and their accounting reports; does not rank trades,
assign utility, refresh facts, or produce executable orders. Invoke with
python -m tools.trades.audit --help from the repository root.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from .artifacts import verify_run, retain_run

ROOT = Path(__file__).resolve().parents[2]


def run(source_run, request_path, reference, candidate, paths, output, binary=None, neutralize_issuer_risk=False, workers=2):
    source = verify_run(source_run)
    request = json.loads(Path(request_path).read_text())
    original = json.loads((source / 'trades.json').read_text())
    # Counterfactuals may change only proposed actions, never the starting facts.
    if {k: v for k, v in request.items() if k != 'candidates'} != {
            k: v for k, v in original.items() if k != 'candidates'}:
        raise ValueError('Audit request changes the retained starting household')
    ids = ['hold'] + [c['id'] for c in request['candidates']]
    if reference not in ids or candidate not in ids or reference == candidate:
        raise ValueError('Choose two distinct candidates present in the request')
    if not paths or len(set(paths)) != len(paths) or any(n < 2 or n > 4096 for n in paths):
        raise ValueError('Predeclare distinct sample sizes between 2 and 4096')
    if workers < 1:
        raise ValueError('At least one worker is required')
    env = {**os.environ, 'RAYON_NUM_THREADS': str(workers)}
    binary = Path(binary or ROOT / 'target/release/finplan').resolve()
    binary_hash = hashlib.sha256(binary.read_bytes()).hexdigest()
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=False)
    shutil.copytree(source / 'snapshot', output / 'snapshot')
    for name in ('risk.json', 'descendant_default.yaml'):
        shutil.copyfile(source / name, output / name)
    if neutralize_issuer_risk:
        risk = json.loads((output/'risk.json').read_text())
        risk['securities'] = {symbol: [1.0] * len(values) for symbol, values in risk['securities'].items()}
        risk['provenance']['audit_counterfactual'] = 'All issuer relative gross returns set to one; tax/basis diagnostic, not a forecast'
        (output/'risk.json').write_text(json.dumps(risk, sort_keys=True))
    (output / 'trades.json').write_text(json.dumps(request, sort_keys=True, indent=2))
    trial = json.loads((source / 'trial.json').read_text())
    start = trial['seeds'][0]
    receipt = dict(schema_version=1, kind='diagnostic_not_order_authority', source_run=source_run,
                   executable_sha256=binary_hash, reference=reference, candidate=candidate,
                   neutralize_issuer_risk=neutralize_issuer_risk,
                   workers=workers,
                   predeclared_paths=paths, seed_start=start, runs=[],
                   interval_scope='Fixed-sample native comparisons at each declared size; no sequential stopping claim',
                   annual_tax_scope='Native report in USD excluding opening prepayments, including future withholding; not discounted utility',
                   limitations=['Historical retained facts; no quote or report refresh.',
                                'Native cash proxy and subsequent policy are unchanged.',
                                'Sample equality and scenario sensitivity are not structural certificates.'])
    (output / 'receipt.json').write_text(json.dumps(receipt, indent=2))
    for n in paths:
        folder = output / str(n)
        folder.mkdir()
        trial['seeds'] = list(range(start, start + n))
        (folder / 'trial.json').write_text(json.dumps(trial))
        command = [str(binary), 'score', '--plan', str(output / 'snapshot/household.yaml'),
                   '--trial', str(folder / 'trial.json'), '--opening_trades', str(output / 'trades.json'),
                   '--security_risk', str(output / 'risk.json'), '--emit_goal_scorecard', '--emit_per_path',
                   '--goal_scores_per_path_csv', str(folder / 'scores.csv'),
                   '--opening_audit_dir', str(folder / 'accounting'),
                   '--market_deck', 'global-developed', '--lifecycle_template', str(output / 'descendant_default.yaml')]
        started = time.monotonic()
        with (folder / 'score.jsonl').open('w') as out, (folder / 'stderr.log').open('w') as err:
            subprocess.run(command, stdout=out, stderr=err, check=True, timeout=7200, env=env)
        seconds = time.monotonic() - started
        command = [str(binary), 'goal-diff', '--plan', str(output / 'snapshot/household.yaml'),
                   '--candidate', f'{reference}={folder}/scores.{reference}.csv',
                   '--candidate', f'{candidate}={folder}/scores.{candidate}.csv',
                   '--comparison-family-pairs', str(len(ids) * (len(ids) - 1) // 2), '--compact']
        result = subprocess.run(command, capture_output=True, text=True, check=True, timeout=120)
        comparison = json.loads(result.stdout)
        if comparison['provenance']['status'] != 'verified' or comparison['n_common_seeds'] != n:
            raise ValueError('Audit comparison lacks verified shared futures')
        (folder / 'comparison.json').write_text(json.dumps(comparison, indent=2))
        receipt['runs'].append(dict(paths=n, seconds=seconds))
        (output / 'receipt.json').write_text(json.dumps(receipt, indent=2))
        print(json.dumps(receipt['runs'][-1]), flush=True)
    if hashlib.sha256(binary.read_bytes()).hexdigest() != binary_hash:
        raise ValueError('Native executable changed during the audit')
    artifact = retain_run(output)
    return dict(output=str(output), retained_run=artifact, **receipt)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-run', required=True)
    p.add_argument('--request', type=Path, required=True)
    p.add_argument('--reference', required=True)
    p.add_argument('--candidate', required=True)
    p.add_argument('--paths', nargs='+', type=int, default=[64, 256, 512])
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--neutralize-issuer-risk', action='store_true')
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    print(json.dumps(run(a.source_run, a.request, a.reference, a.candidate, a.paths, a.output,
                         neutralize_issuer_risk=a.neutralize_issuer_risk, workers=a.workers), indent=2))


if __name__ == '__main__':
    main()
