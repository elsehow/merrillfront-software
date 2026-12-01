"""One local command: native prepare/admit -> one-decision stress comparison.

This is an accounting/composition experiment, not the household MC forecast.
No study outcomes, recommendation worker, brokerage API or remote host is used.
The prepare request names one authored life; Rust owns all financial loading.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import time

from .audit_household_policy_probe import audit


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, allow_nan=False)
        stream.write('\n')


def execute(binary, arguments, destination):
    started = time.monotonic()
    print(f'probe: starting {destination.stem}', file=sys.stderr, flush=True)
    with destination.open('x') as output, destination.with_suffix('.stderr').open('x') as errors:
        result = subprocess.run([str(binary), *map(str, arguments)], stdout=output, stderr=errors)
    if result.returncode:
        raise RuntimeError(f'Native step failed ({result.returncode}); see {destination.with_suffix(".stderr")}')
    print(f'probe: completed {destination.stem} in {time.monotonic()-started:.1f}s',
          file=sys.stderr, flush=True)
    return json.loads(destination.read_text())


def _load_inputs(request, design):
    source = json.loads(request.read_text())
    if set(source) != {'lives'} or len(source['lives']) != 1:
        raise ValueError('Use one authored household life, without an opening intervention')
    life = source['lives'][0]
    plan = Path(life['plan'])
    if not plan.is_absolute() or not plan.is_file():
        raise ValueError('Prepare request must name an existing absolute plan path')
    return life, plan, json.loads(design.read_text())


def _prepare_trial(binary, request, life, output, relative_risk_aversion):
    # The native bundle/export also binds all expanded household dependencies.
    execute(binary, ['tpaw-preview', 'prepare', '--request', request], output / 'bundle.json')
    write(output / 'export-request.json', dict(
        selected=[life['id']], relative_risk_aversion=relative_risk_aversion,
        spending='tpaw', chain=[], accounted_reference=True,
    ))
    export = execute(binary, [
        'tpaw-preview', 'native-policy', '--bundle', output / 'bundle.json',
        '--request', output / 'export-request.json',
    ], output / 'export.json')
    policy, = export['policies']
    # The seed is an inert CLI placeholder: the probe constructs an authored
    # deterministic control, never passes this roster into an MC sampler.
    write(output / 'trial.json', dict(
        strategy='conditional-plan', params=policy['params'], seeds=[0], tail_alpha=0.05,
    ))


def _score_arguments(plan, output):
    return [
        'score', '--plan', plan, '--trial', output / 'trial.json',
        '--market_deck', 'global-developed-with-housing',
        '--global_safe_asset', 'nominal-bill', '--sequencer', 'tax-aware',
        '--emit_household_resources', '--emit_goal_scorecard',
        '--goal_scores_per_path_csv', output / 'unused-legacy-scores.csv',
        '--housing_policy_probe', output / 'design.json',
    ]


def _verify_inputs(inputs, stage):
    if any(digest(path) != expected for path, expected in inputs.items()):
        raise ValueError(f'Probe inputs changed during {stage}')


def _complete(result, admitted, inputs, output):
    if (result['admission'] != admitted['housing_policy_probe']
            or result['scoring_futures_generated'] != 0
            or result['execution_authority'] is not False
            or result['recommendation_eligible'] is not False):
        raise ValueError('Completed probe differs from its zero-world admission')
    write(output / 'audit.json', audit(result))
    # A receipt exists only after execution, input verification, and audit pass.
    write(output / 'receipt.json', dict(
        kind='completed_local_housing_probe',
        report_sha256=digest(output / 'report.json'), files=inputs,
        execution_authority=False, recommendation_eligible=False,
    ))
    return {key: result[key] for key in (
        'current', 'adaptive', 'unresolved_scenario_mass',
        'essential_risk_evidence', 'full_life_replays',
    )}


def run(binary, request, design, output, *, relative_risk_aversion, validate_only=False):
    if not math.isfinite(relative_risk_aversion) or relative_risk_aversion <= 0:
        raise ValueError("Relative risk aversion must be a finite positive explicit input")
    binary, request, design, output = [Path(p).resolve() for p in (binary, request, design, output)]
    life, plan, design_value = _load_inputs(request, design)
    output.mkdir(parents=True, exist_ok=False)
    inputs = {str(p): digest(p) for p in (binary, request, design)}
    write(output / 'inputs.json', dict(
        kind='local_development_probe', files=inputs,
        execution_authority=False, recommendation_eligible=False,
    ))
    _prepare_trial(binary, request, life, output, relative_risk_aversion)
    write(output / 'design.json', design_value)
    arguments = _score_arguments(plan, output)

    admitted = execute(binary, [*arguments, '--validate_only'], output / 'admission.json')
    _verify_inputs(inputs, 'admission')
    if validate_only:
        return admitted

    result = execute(binary, arguments, output / 'report.json')
    _verify_inputs(inputs, 'execution')
    return _complete(result, admitted, inputs, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', required=True)
    parser.add_argument('--prepare-request', required=True)
    parser.add_argument('--design', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--validate-only', action='store_true')
    parser.add_argument('--relative-risk-aversion', type=float, required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.binary, args.prepare_request, args.design, args.output,
                         relative_risk_aversion=args.relative_risk_aversion,
                         validate_only=args.validate_only), indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
