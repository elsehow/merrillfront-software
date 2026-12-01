#!/usr/bin/env python3
"""Freeze One Tool life inputs, run a declared grid, publish finplan evidence.

No network calls. Run simulations on the remote study box in detached tmux.
The manifest and trials are immutable; missing jobs are resumable, partial jobs
are errors. Confirmation candidates are frozen before any holdout is opened.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import itertools
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'tools/facts'))
from opening import PlanLoader, rebase_references
from tools import runtime
import yaml

FLAGS = ['--sequencer', 'tax-aware', '--market_deck', 'global-developed-with-housing',
         '--global_equity', 'cap-weight', '--global_safe_asset', 'real-tips',
         '--global_block_size', '120', '--discretionary_spending_ceiling', '0',
         '--withdrawal_sourcing', 'estrada_t1', '--descendant_depth', '0']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, data):
    with path.open('x') as handle:
        json.dump(data, handle, indent=2)
        handle.write('\n')


def draft():
    return json.loads(runtime.private_file('MERRILLFRONT_CAPACITY_RECIPE').read_text())


def life_model():
    model = json.loads(runtime.private_file('MERRILLFRONT_LIFE_MODEL').read_text())
    required = {'salary_stream','salary_end_min','salary_end_max','cost_calendar_end',
                'housing_move_year','rent_location','purchase_location','family_spending','limitations'}
    if set(model) != required or not model['salary_stream']:
        raise ValueError('Incomplete explicit life model')
    scaling = model['family_spending']
    if scaling['adults'] <= 0 or scaling['leave_age'] < 1:
        raise ValueError('Family scaling needs positive adult count and leaving age')
    for key in ('lifestyle_age_weights','travel_age_weights'):
        bands = scaling[key]
        if (not bands or any(len(b) != 2 or b[0] <= 0 or b[1] < 0 for b in bands)
                or sorted({b[0] for b in bands}) != [b[0] for b in bands]
                or bands[-1][0] < scaling['leave_age']):
            raise ValueError('Age weights must cover the declared dependent ages')
    return model


def child_cohorts(source):
    cohorts = [source['children']['cohort']]
    for axis in source.get('uncertainty', []):
        if axis.get('target') == {'children': 'cohort'}:
            cohorts.extend(axis['alternatives'])
    return {len(c): copy.deepcopy(c) for c in cohorts}


def draft_preview():
    return json.loads(runtime.private_file('MERRILLFRONT_PLANNING_RECIPE').read_text())


def nonempty_subsets(values):
    return [list(s) for n in range(1, len(values)+1) for s in itertools.combinations(values, n)]


def family_spending(plan, life):
    """Scale the observed two-adult basket, never the per-child template twice.

    Materialize annual amounts so growth keeps its ORIGINAL starting year.
    The source describes current travel/lifestyle as observed Lunch Money
    spending before children. Shared costs and adult-only spending stay fixed.
    These explicit preview assumptions are not changes to the canonical plan.
    """
    scaling = life_model()['family_spending']
    births = life['family']['birth_years']
    empty = life['family']['empty_nest_year']
    evaluation_year = int(str(plan['evaluation_date'])[:4])
    streams = plan['expenses']['flexible']
    goals = {g['id']: g for g in plan['goals']}
    replacements = {}
    lifestyle_family, lifestyle_empty = [], []
    for name, share in scaling['scalable_shares'].items():
        original = next(s for s in streams if s['name'] == name)
        start = original.get('start_year', evaluation_year)
        end = original['end_year'] if name == 'luxe_essentials' else empty - 1
        rows = []
        for year in range(start, end + 1):
            ages = [year-b for b in births if 0 <= year-b < scaling['leave_age']]
            if name == 'luxe_essentials':
                weights = [next(weight for end,weight in scaling['lifestyle_age_weights'] if age < end) for age in ages]
            else:
                weights = [next(weight for end,weight in scaling['travel_age_weights'] if age < end) for age in ages]
            factor = 1 + share * sum(weights) / scaling['adults']
            row = dict(original, name=f'{name}_{year}', start_year=year, end_year=year,
                amount_per_yr=original['amount_per_yr'] * (1+original.get('real_growth_rate',0))**(year-start) * factor,
                real_growth_rate=0,
                description=f'Age-scaled household budget for {year}; {len(ages)} children at home. Two-adult observed base; {share:.0%} varies with diners/travellers.')
            rows.append(row)
            if name == 'luxe_essentials':
                (lifestyle_family if year < empty else lifestyle_empty).append(row['name'])
        replacements[name] = rows
    plan['expenses']['flexible'] = [row for stream in streams for row in replacements.get(stream['name'], [stream])]
    life['recurring_line_names'] = [row['name'] for rows in replacements.values() for row in rows]
    # The children-at-home and couple phases meet without overlap or a gap.
    couple = next(s for s in plan['expenses']['flexible'] if s['name']=='empty_nest_travel')
    couple['amount_per_yr'] *= (1+couple.get('real_growth_rate',0))**(empty-couple['start_year'])
    couple['start_year'] = empty
    for goal in plan['goals']:
        for binding in goal.get('binds', []):
            if 'lines' in binding:
                binding['lines'] = [r['name'] for name in binding['lines'] for r in replacements.get(name,[{'name':name}])]
    goals['luxe']['label'] = 'Everyday lifestyle · family years'
    goals['luxe']['binds'] = [dict(lines=lifestyle_family)]
    after = copy.deepcopy(goals['luxe'])
    after.update(id='luxe_empty_nest', label='Everyday lifestyle · empty nest', binds=[dict(lines=lifestyle_empty)])
    plan['goals'].append(after)
    # Separate travel destinations; international gets first claim. Doubling
    # priorities makes room without reordering any other existing goals.
    for goal in plan['goals']:
        goal['priority'] *= 2
    for phase in plan['housing_needs']:
        if phase.get('own_priority') is not None:
            phase['own_priority'] *= 2
        for tier in phase.get('flex_tiers', []):
            tier['priority'] *= 2
    after['priority'] += 1
    international = goals['travel']
    international.update(id='travel_international', label='International family trips',
        binds=[dict(lines=[r['name'] for r in replacements['family_trip_intl_a']])])
    domestic = copy.deepcopy(international)
    domestic.update(id='travel_domestic', label='Domestic family trips', priority=international['priority']+1,
        binds=[dict(lines=[r['name'] for r in replacements['family_trip_domestic']])])
    plan['goals'].append(domestic)
    priorities = [g['priority'] for g in plan['goals']]
    if len(priorities) != len(set(priorities)):
        raise ValueError('family goal priorities must remain distinct')
    # Preserve child identity for native child-year reporting. Each line is
    # still materialized once; the goal waterfall shares the same total budget.
    for name in ['early_childhood', 'schooling']:
        goal = goals[name]
        goal['binds'] = [dict(per_child_claimant_line=line)
            for binding in goal['binds'] for line in binding['per_child_lines']]
    life['family_spending_assumptions'] = list(scaling['assumptions'])


def stage_life(source, life, cohort, children_per_bedroom, move_year=None, housing_outcomes=None):
    model = life_model()
    plan = copy.deepcopy(source)
    plan['children']['cohort'] = copy.deepcopy(cohort)
    count = len(cohort)
    bedrooms = 1 + (count + children_per_bedroom - 1) // children_per_bedroom
    # Preserve the source's move date; size that move for the declared family.
    # The source model explicitly specifies the age when child support ends.
    birth_years = [c['birth_year'] for c in cohort]
    empty_nest_year = max(birth_years) + model['family_spending']['leave_age']
    salaries = [line for line in plan['income'] if line['name'] == model['salary_stream']]
    if len(salaries) != 1 or not model['salary_end_min'] <= life['salary_end_year'] <= model['salary_end_max']:
        raise ValueError('life needs a salary end year within the explicit model range')
    salaries[0]['end_year'] = life['salary_end_year']
    # Uncertainty metadata describes the canonical viewer, not this explicitly
    # selected life. It must not silently expand a second scenario space.
    plan.pop('uncertainty', None)
    plan.pop('plan_view_axes', None)
    family = next(p for p in plan['housing_needs'] if p['phase'] == 'family')
    tiers = family.pop('flex_tiers')
    if move_year is not None:
        family['start_year'] = move_year
        next(p for p in plan['housing_needs'] if p['phase']=='current')['end_year'] = move_year-1
    family['spec']['beds'] = bedrooms
    family['end_year'] = empty_nest_year - 1
    next(p for p in plan['housing_needs'] if p['phase'] == 'empty_nest')['start_year'] = empty_nest_year
    move_year = family['start_year']
    home = life['home']
    if home == 'rent':
        family['rent_only'] = True
        family.pop('own_priority', None)
        description = f"Rent a {bedrooms}-bedroom {model['rent_location']} condo from {move_year}; downsize in {empty_nest_year}"
        home_bedrooms = bedrooms
        protected = []
    elif home in ('condo', 'house'):
        tier = copy.deepcopy(tiers[0 if home == 'condo' else 2])
        # This life chooses ONE quality, with a 2029 purchase commitment.
        # Higher canonical housing aspirations are different lives, not bills.
        home_bedrooms = bedrooms if home == 'condo' else max(3, bedrooms)
        for spec in ['rent_spec', 'buy_spec']:
            tier[spec]['beds'] = home_bedrooms
        tier['window_start_year'] = tier['window_end_year'] = move_year
        family['flex_tiers'] = [tier]
        family['own_priority'] = 12
        description = f"Buy a {home_bedrooms}-bedroom {model['purchase_location']} " + ('condo' if home == 'condo' else 'detached home') + f' in {move_year}; downsize to renting in {empty_nest_year}'
        protected = ['family_own']
    else:
        raise ValueError('unknown home choice')
    if housing_outcomes:
        # Retain a small, priced ladder, rather than an unpriced percentile dial.
        # Enough bedrooms for the declared family, then the saved p50/p80 homes.
        if housing_outcomes in ('needs_then_quality','nice_then_office'):
            candidates = copy.deepcopy(tiers[:2] if bedrooms <= 3 else tiers[2:4])
            for tier in candidates:
                tier['rent_spec']['beds'] = tier['buy_spec']['beds'] = bedrooms
        elif housing_outcomes == 'saved_ladder':
            candidates = [copy.deepcopy(t) for t in tiers if t['rent_spec']['beds'] >= bedrooms]
        else:
            raise ValueError('unknown housing outcome ladder')
        if housing_outcomes == 'nice_then_office':
            # Preserve p80 before considering an extra room; the office is
            # junior to every saved goal and the empty-nest housing upgrade.
            office = copy.deepcopy(tiers[1 if bedrooms == 2 else 3 if bedrooms == 3 else 4])
            for key in ['rent_spec','buy_spec']:
                office[key]['beds'] = bedrooms + 1
                if office[key]['niceness_percentile'] < 75:
                    raise ValueError('office stretch must preserve at least p75 niceness')
            office['priority'] = 1 + max([g['priority'] for g in plan['goals']] +
                [t['priority'] for t in tiers] + [t['priority'] for p in plan['housing_needs'] for t in p.get('flex_tiers',[])])
            candidates.append(office)
        for tier in candidates:
            tier['window_start_year'] = tier['window_end_year'] = family['start_year']
        family['flex_tiers'] = candidates
        home_bedrooms = max(t['buy_spec']['beds'] for t in candidates)
        description = f"{'Buy' if home != 'rent' else 'Rent'} a family home from {family['start_year']}; {bedrooms} bedrooms needed; downsize in {empty_nest_year}"
    limitations = [model['limitations']['additional_children']] if count > 1 else []
    if bedrooms >= 4:
        limitations.append(model['limitations']['large_condo'])
    life = dict(life, housing_description=description, protected_goals=protected,
        input_limitations=limitations, housing_outcomes=housing_outcomes,
        group_id=life['id'], family=dict(child_count=count, birth_years=birth_years,
            children_per_bedroom=children_per_bedroom, floor_bedrooms=bedrooms,
            home_bedrooms=home_bedrooms, move_year=move_year, empty_nest_year=empty_nest_year))
    life['id'] = f"{life['id']}kids{count}"
    return plan, life


def prepare(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be empty; create a new study instead of replacing evidence')
    recipe = json.loads(args.recipe.read_text()) if args.recipe else draft()
    model = life_model()
    if set(recipe) - {'gift_timing', 'family_spending', 'housing_move_year', 'housing_outcomes'} != {'preferences_confirmed','max_cut_probability','gifts','spending_start_year','spending_end_year','child_counts','children_per_bedroom','stock_percentages','extra_monthly_cad','search_seeds','validation_seeds','lives'}:
        raise ValueError('recipe keys must match the draft schema')
    if recipe.get('gift_timing') not in (None, 'youngest_30_equal'):
        raise ValueError('unsupported gift timing')
    if recipe.get('family_spending') not in (None, 'age_scaled'):
        raise ValueError('unsupported family spending')
    if recipe.get('housing_move_year') not in (None, model['housing_move_year']):
        raise ValueError('preview housing move must match the explicit life model')
    if recipe.get('housing_outcomes') not in (None, 'needs_then_quality', 'nice_then_office', 'saved_ladder'):
        raise ValueError('unknown housing outcome ladder')
    if recipe['gifts'] not in ('base', 'full'):
        raise ValueError('gifts must select base or full source-template streams')
    source = yaml.load(args.plan.read_text(), Loader=PlanLoader)
    cohorts = child_cohorts(source)
    counts = recipe['child_counts']
    if not counts or len(set(counts)) != len(counts) or any(c not in cohorts or c < 1 for c in counts):
        raise ValueError('child counts need explicit birth cohorts from the source plan')
    if recipe['children_per_bedroom'] not in [1, 2]:
        raise ValueError('children_per_bedroom must be one or two')
    rebase_references(source, args.plan, out)
    (out / 'source.yaml').write_text(yaml.safe_dump(source, sort_keys=False))
    write(out / 'recipe.json', recipe)
    (out / 'calibration.toml').write_bytes(runtime.calibration())
    (out / 'lifecycle.yaml').write_bytes(runtime.private_file('MERRILLFRONT_DESCENDANT_TEMPLATE').read_bytes())
    base = copy.deepcopy(source)
    # Extend the source cost calendar when it ends before the modeled horizon.
    # A steady lifetime allowance needs the accompanying lifestyle throughout
    # that same horizon; keep deliberately time-limited travel and child costs.
    for streams in base['expenses'].values():
        for line in streams:
            if line.get('end_year') == model['cost_calendar_end']:
                line['end_year'] = recipe['spending_end_year']
    for phase in base['housing_needs']:
        if phase['phase'] == 'empty_nest':
            phase['end_year'] = recipe['spending_end_year']
    if recipe['gifts'] == 'base':
        template = yaml.load((out / base['children']['template']).read_text(), Loader=PlanLoader)
        template['streams'] = [s for s in template['streams'] if s['name'] != 'gift_stretch_premium']
        (out / 'children-base-gifts.yaml').write_text(yaml.safe_dump(template, sort_keys=False))
        base['children']['template'] = 'children-base-gifts.yaml'
        base['goals'] = [g for g in base['goals'] if g['id'] != 'child_gift_stretch']
    gift_streams = []
    if recipe.get('gift_timing') == 'youngest_30_equal':
        template = yaml.load((out / base['children']['template']).read_text(), Loader=PlanLoader)
        names = {'gift_base_premium', 'gift_stretch_premium'}
        gift_streams = [s for s in template['streams'] if s['name'] in names]
        if not gift_streams or any(s['tier'] != 'flexible' or s['start_age'] != 30 or s['end_age'] != 30 for s in gift_streams):
            raise ValueError('shared gift needs the source age-30 flexible gift streams')
        template['streams'] = [s for s in template['streams'] if s['name'] not in names]
        (out / 'children-shared-gift.yaml').write_text(yaml.safe_dump(template, sort_keys=False))
        base['children']['template'] = 'children-shared-gift.yaml'
    lives, cases = [], []
    for raw_life, count in itertools.product(recipe['lives'], counts):
        life_plan, life = stage_life(base, raw_life, cohorts[count], recipe['children_per_bedroom'], recipe.get('housing_move_year'), recipe.get('housing_outcomes'))
        if recipe.get('family_spending') == 'age_scaled':
            family_spending(life_plan, life)
        if gift_streams:
            year = max(c['birth_year'] for c in cohorts[count]) + 30
            life['shared_gift_year'] = year
            # Explicit child lines retain their canonical goal bindings, but
            # share one year. Remove them from the age-relative template above
            # so materialization cannot also emit the former staggered gifts.
            for child, stream in itertools.product(range(1,count+1), gift_streams):
                line = {k:copy.deepcopy(v) for k,v in stream.items() if k not in ('tier','start_age','end_age')}
                line.update(name=f'child{child}_{stream["name"]}', start_year=year, end_year=year,
                    description='Equal share of one family gift when the youngest child turns 30.')
                life_plan['expenses']['flexible'].append(line)
        if not life['id'].isalnum():
            raise ValueError('life ids must be alphanumeric')
        lives.append(life)
        for extra in recipe['extra_monthly_cad']:
            plan = copy.deepcopy(life_plan)
            plan['expenses']['flexible'].append(dict(name='one_tool_extra', label='Extra everyday spending',
                amount_per_yr=extra * 12, currency='cad', cadence='monthly', real_growth_rate=0.0,
                start_year=recipe['spending_start_year'], end_year=recipe['spending_end_year']))
            plan['goals'].append(dict(id='one_tool_extra', priority=1000, jnd=0.01,
                unit=dict(kind='fraction_of_cost_funded'), binds=[dict(lines=['one_tool_extra'])]))
            name = f"{life['id']}-{extra}.yaml"
            (out / name).write_text(yaml.safe_dump(plan, sort_keys=False))
            for assumption in ['reference', 'equity_real_2pct']:
                for stock in recipe['stock_percentages']:
                    for phase in ['search', 'validation']:
                        directory = Path(phase) / f"{life['id']}-{assumption}-{stock}-{extra}"
                        (out / directory).mkdir(parents=True)
                        params = dict(stock_fraction=stock / 100, housing={} if life['home'] == 'rent' else dict(buy_rung=1))
                        write(out / directory / 'trial.json', dict(strategy='fixed-plan-h', params=params,
                            seeds=recipe[f'{phase}_seeds'], tail_alpha=0.1))
                        cases.append(dict(life=life['id'], assumption=assumption, stock_percent=stock,
                            extra_monthly_cad=extra, phase=phase, plan=name, directory=str(directory)))
    gift = recipe['gifts']
    selections = [[l['id'] for l in lives if l['group_id'] in groups and l['family']['child_count'] in family_counts]
        for groups in nonempty_subsets([l['id'] for l in recipe['lives']])
        for family_counts in nonempty_subsets(counts)]
    m = dict(schema_version=2, selection_sets=selections, as_of=str(source['evaluation_date']),
        source_plan='source.yaml', source_plan_sha256=sha(out/'source.yaml'),
        source_revision=getattr(args, 'source_revision', None) or sha(Path(__file__)),
        spending_description='Steady additional monthly consumption from January ' + str(recipe['spending_start_year']) + ', in evaluation-date CAD; continues while an adult is alive through ' + str(recipe['spending_end_year']),
        commitment_description=f'All staged essential and flexible spending during adult lifetimes, including planned lifestyle, child support, {gift} source-template gifts per child and the selected housing commitment. ' + ('One family gift is split equally when the youngest child turns 30; the preview models it as a single January transfer in that calendar year. ' if gift_streams else '') + f'Gifts guaranteed after both adults die require an additional estate constraint. Housing assumes {recipe["children_per_bedroom"]} child(ren) per bedroom plus one adult bedroom; a detached home has at least three bedrooms. The {recipe.get('housing_move_year', model['housing_move_year'])} move is sized for the declared family and downsizing follows the youngest child reaching {model['family_spending']['leave_age']}. Ongoing expenses and empty-nest housing extend beyond the source calendar cutoff of {model['cost_calendar_end']} to the spending horizon. The preview retains a priced housing ladder when housing outcomes are enabled; legacy capacity studies keep one selected rung. The canonical plan is unchanged.',
        preferences_confirmed=recipe['preferences_confirmed'], max_cut_probability=recipe['max_cut_probability'],
        cut_dust_usd=0.01, lives=lives, assumptions=['reference', 'equity_real_2pct'], cases=cases,
        **{k:recipe[k] for k in ['spending_start_year', 'spending_end_year', 'stock_percentages', 'extra_monthly_cad', 'search_seeds', 'validation_seeds']},
        files={str(p.relative_to(out)):sha(p) for p in sorted(out.rglob('*')) if p.is_file()})
    write(out/'manifest.json', m)
    print(json.dumps(dict(study=str(out), cases=len(cases), preferences_confirmed=m['preferences_confirmed'])))


def verify(out, m):
    out = out.resolve()
    for name, digest in m['files'].items():
        p = (out/name).resolve()
        if not p.is_relative_to(out) or sha(p) != digest:
            raise ValueError(f'frozen input changed: {name}')


def reduce(out, binary):
    return json.loads(subprocess.check_output([str(binary), 'capacity', str(out/'manifest.json')]))


def run(args):
    out, binary = args.out.resolve(), args.bin.resolve()
    m = json.loads((out/'manifest.json').read_text())
    verify(out, m)
    exploratory = getattr(args, 'exploratory', False)
    if exploratory and args.phase != 'search':
        raise ValueError('exploratory execution is search only; confirmation needs household criteria')
    if not m['preferences_confirmed'] and not args.smoke and not exploratory:
        raise ValueError('confirm the life/spending contract and probability limit before the full study')
    receipt = dict(manifest_sha256=sha(out/'manifest.json'), executable_sha256=sha(binary))
    start = out/'started.json'
    if start.exists():
        if json.loads(start.read_text()) != receipt:
            raise ValueError('resuming requires the identical engine and manifest')
    else:
        write(start, receipt)
    jobs = [c for c in m['cases'] if c['phase'] == args.phase]
    if args.phase == 'validation':
        freeze = out/'confirmation.json'
        if not freeze.exists():
            search = reduce(out, binary)
            search_jobs = [c for c in m['cases'] if c['phase'] == 'search']
            if any(not (out/c['directory']/'scores.csv.provenance.json').exists() for c in search_jobs):
                raise ValueError('complete the declared search before freezing confirmation')
            finalists = [s['search_candidate'] for s in search['selections'] if s['search_candidate'] is not None]
            write(freeze, dict(**receipt, search_artifact_sha256=hashlib.sha256(json.dumps(search, sort_keys=True).encode()).hexdigest(),
                search_receipts={c['directory']:sha(out/c['directory']/'scores.csv.provenance.json') for c in search_jobs},
                pairs=sorted({(c['stock_percent'], c['extra_monthly_cad']) for c in finalists})))
        frozen = json.loads(freeze.read_text())
        if any(frozen[k] != v for k,v in receipt.items()):
            raise ValueError('confirmation receipt changed')
        jobs = [c for c in jobs if [c['stock_percent'], c['extra_monthly_cad']] in frozen['pairs']]
    if args.smoke:
        if args.phase != 'search' or len(m['search_seeds']) > 2:
            raise ValueError('smoke requires a separate study with at most two search seeds')
        jobs = jobs[:1]
    for c in jobs:
        directory = out/c['directory']
        if (directory/'scores.csv.provenance.json').exists():
            continue
        if (directory/'running.json').exists():
            raise ValueError(f'partial or active job; inspect before retrying: {directory}')
        write(directory/'running.json', receipt)
        flags = FLAGS + ['--calibration_toml',str(out/'calibration.toml'), '--lifecycle_template',str(out/'lifecycle.yaml')] + (['--equity_real_drift', '0.02'] if c['assumption'] == 'equity_real_2pct' else [])
        command = [str(binary), 'score', '--plan', str(out/c['plan']), '--trial', str(directory/'trial.json'),
            *flags, '--emit_goal_scorecard', '--trace_csv', str(directory/'trace.csv'), '--goal_scores_per_path_csv', str(directory/'scores.csv')]
        with (directory/'score.json').open('x') as stdout, (directory/'run.log').open('x') as stderr:
            subprocess.run(command, cwd=ROOT, stdout=stdout, stderr=stderr, check=True)
        print(f"completed {c['directory']}", flush=True)
    artifact = reduce(out, binary)
    temporary = out/'capacity.next.json'
    temporary.write_text(json.dumps(artifact, indent=2)+'\n')
    temporary.replace(out/'capacity.json')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True)
    p = sub.add_parser('draft')
    p.set_defaults(action=lambda _: print(json.dumps(draft(), indent=2)))
    p = sub.add_parser('prepare')
    p.add_argument('--plan', type=Path, required=True)
    p.add_argument('--recipe', type=Path)
    p.add_argument('--source-revision', help='Input source revision when staging an exported checkout without Git metadata')
    p.add_argument('--out', type=Path, required=True)
    p.set_defaults(action=prepare)
    p = sub.add_parser('run')
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--bin', type=Path, required=True)
    p.add_argument('--phase', choices=['search', 'validation'], required=True)
    p.add_argument('--smoke', action='store_true')
    p.add_argument('--exploratory', action='store_true',
        help='run search diagnostics without household risk criteria; never selects a recommendation')
    p.set_defaults(action=run)
    args = parser.parse_args()
    args.action(args)


if __name__ == '__main__':
    main()
