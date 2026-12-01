#!/usr/bin/env python3
"""Build explicit observed-essential spending cases, preserving the future plan.

The observed total is a scenario calibration, not a replacement of category
budgets or the child/housing lifecycle. All output stays outside the source plan.
"""
from __future__ import annotations
import argparse
import copy
import json
import math
from pathlib import Path
import subprocess
import yaml
from opening import PlanLoader, ROOT, rebase_references


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--observed', type=Path, required=True)
    parser.add_argument('--bin', type=Path, default=ROOT/'target/release/finplan')
    parser.add_argument('--cad-usd', type=float, default=0.73)
    parser.add_argument('--output-dir', type=Path, required=True)
    args = parser.parse_args()
    if not math.isfinite(args.cad_usd) or args.cad_usd <= 0:
        parser.error('CAD/USD must be positive and finite')
    plan = yaml.load(args.plan.read_text(), Loader=PlanLoader)
    observed = json.loads(args.observed.read_text())
    view = json.loads(subprocess.check_output([str(args.bin), 'plan-view', '--plan', str(args.plan)]))
    monthly = view['essentials']['monthly_now']
    authored = 12 * (monthly['usd'] + args.cad_usd * monthly['cad'])
    target = observed['essential_usd']
    if not math.isfinite(target) or target <= 0:
        parser.error('observed essentials must be positive and finite')
    uplift = max(0.0, target - authored)
    years = [p['end_year'] for p in plan['housing_needs']]
    args.output_dir.mkdir(parents=True, exist_ok=True)
    cases = {}
    # Do not spend simulation time re-scoring two copies of the reference plan.
    windows = [('observed_current_phase', min(years)), ('observed_persistent', max(years))] if uplift > 0 else []
    for label, end in windows:
        variant = copy.deepcopy(plan)
        variant['expenses']['essential'].append(dict(
            name='observed_essential_reconciliation', label='observed essentials sensitivity',
            description=(f'Scenario-only unexplained difference from {observed["window_start"]}–{observed["window_end"]} '
                f'annualized essentials. USD{uplift:.2f}/yr at opening, held flat real through {end}. '
                'Existing child, housing and category budgets remain; this is not another baby budget.'),
            cadence='monthly', amount_per_yr=uplift/args.cad_usd, end_year=end,
            real_growth_rate=0.0, currency='cad'))
        rebase_references(variant, args.plan, args.output_dir)
        path = args.output_dir/f'{label}.yaml'
        path.write_text(yaml.safe_dump(variant,sort_keys=False))
        if yaml.load(path.read_text(), Loader=PlanLoader) != variant:
            parser.error('YAML round-trip changed spending scenario')
        # Actually load the generated plan and check the headline after staging.
        check = json.loads(subprocess.check_output([str(args.bin),'plan-view','--plan',str(path)]))
        m = check['essentials']['monthly_now']
        rate = 12*(m['usd']+args.cad_usd*m['cad'])
        if abs(rate-max(authored,target)) > 0.01:
            parser.error('scenario did not attain its declared essential run-rate')
        cases[label] = dict(plan=str(path.resolve()), end_year=end, current_essential_usd=rate)
    result = dict(authored_current_essential_usd=authored, observed_annualized_usd=target,
        added_real_usd_per_year=uplift, cad_usd=args.cad_usd,
        scenarios=cases, skipped_reason='Authored essentials already meet or exceed the observed rate.' if not windows else None,
        interpretation='No probabilities. Current-phase-only and persistent reconciliation stresses; retain protected plan budgets even if they exceed the observed total.')
    (args.output_dir/'audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
