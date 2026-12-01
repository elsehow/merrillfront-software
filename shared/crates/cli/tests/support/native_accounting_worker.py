"""Real native job pipeline for the bounded Rust integration fixture."""
import json
from copy import deepcopy
from pathlib import Path
import subprocess
import sys

from tools.trades import native_accounting, native_accounting_prepare, native_jobs, native_coordinator, native_scenarios
from tools.comparison.contract import pair
from tools.comparison.study import read_sealed
from tools.runs import native_check, native_policy_cache

# Retain the production invocation path, with a shorter test-only process limit.
real_run = subprocess.run
def bounded_run(*args, **kwargs):
    kwargs['timeout'] = min(kwargs.get('timeout', 90), 90)
    return real_run(*args, **kwargs)
subprocess.run = bounded_run

fixture = json.loads(Path('fixture.json').read_text())
params = fixture['params']
inputs = dict(schema_version=1, kind='selected_life_joint_inputs', selected=['synthetic'],
    jobs=[dict(life='synthetic', plan=fixture['plan'], plan_fingerprint=params['own_source']['fingerprint'],
        trial=dict(strategy='conditional-plan', params=params),
        conditional_policies=dict(schema_version=1, policies=[dict(id=arm, params=params)
            for arm in ['hold', 'baseline', 'trade']]))],
    request=fixture['request'], reference='baseline',
    recommendation_eligible=False, execution_authority=False)
inputs['inputs_id'] = native_jobs.digest(inputs)
unbound_inputs = deepcopy(inputs)
source = Path('accounting.json').resolve()
original_source = dict(schema_version=1,
    plan=dict(path=str(Path(fixture['plan']).resolve()),sha256=native_jobs.native_audit.sha(fixture['plan'])),
    evidence=dict(path=str(source),sha256=native_jobs.native_audit.sha(source)))
inputs, preparation = native_accounting_prepare.cached(inputs, sys.argv[1], original_source,
    Path('prepared-accounting'))
assert preparation['worlds_generated'] == 0 and not preparation['recommendation_eligible']
assert not list(Path('prepared-accounting').rglob('scores*.csv'))
source = Path(inputs['jobs'][0]['opening_accounting']['path'])
settings = dict(market_deck='global-developed-with-housing', global_safe_asset='nominal-bill',
    sequencer='proportional', lifecycle_template=None, security_risk=None, tail_alpha=.1)
root = Path('worker')
binding = native_jobs.preflight(inputs, sys.argv[1], settings, [991, 992, 993, 994], root,
    phase='synthetic', excluded_worlds=[], batch_size=2)
assert binding['batches'] == [[991, 992], [993, 994]]
assert not list(root.rglob('scores*.csv'))  # Admission generated no worlds.
# Source admission is not tax validation. Exercise the real coordinator's
# publication gate against native rows, rather than a mocked capability flag.
blockers = native_coordinator.blockers(dict(cases={'1.0':dict(directory=str(root.resolve()))}))
assert 'requires_bound_named_fund_market' in blockers, blockers
assert 'not_actual_bond_fund_holdings' in blockers, blockers
assert not (root/'started.json').exists()
for job in binding['jobs']:
    for row in native_jobs.rows(root/job['folder']/'validation.jsonl'):
        history = row['provenance']['household']['opening_accounting']['acquisition_history']
        assert history['replacement_capacity_seeded'] is False and history['tax_eligibility_evaluated'] is False
        assert history['replacement_capacity_established'] is False
        assert history['runtime_original_history_carried'] is True
        assert history['accounts']['broker']['bound_positions'] == 1
        assert history['accounts']['broker']['reported_purchases'] == 1
        assert history['accounts']['broker']['unobserved_days_after_report'] == 3
        assert 'inventory' not in history['accounts']['broker']  # Avoid per-path transaction duplication.
        review = row['provenance']['decision']['opening_trade']['original_acquisition_review']
        assert review['original_history_installed'] is True
        assert review['reported_accounts'] == 1
        assert review['replacement_capacity_established'] is False
        assert review['household_history_complete'] is False
        assert review['tax_eligibility_evaluated'] is False
if fixture.get('preflight_only'):
    native_jobs.bound(root)
    original = Path('accounting.json').read_bytes()
    changed = json.loads(original)
    changed['acquisition_history']['broker']['coverage']['through_date'] = '2026-10-03'
    Path('accounting.json').write_text(json.dumps(changed))
    try:
        native_jobs.bound(root)
    except ValueError as error:
        assert 'changed after binding' in str(error)
    else:
        raise AssertionError('Original acquisition-history changes must revoke prepared jobs')
    assert not list(root.rglob('scores*.csv'))
    print('Original acquisition evidence admitted and revoked without scoring worlds')
    sys.exit(0)
result = native_jobs.run(root)
assert result['recommendation_eligible'] is False and result['execution_authority'] is False
for batch in (root/'life-000').glob('batch-*'):
    rows = {row['opening_trade']['id']: row for row in native_jobs.rows(batch/'score.jsonl')}
    for key in ['household_resources', 'per_path', 'goal_scorecard', 'execution_tax_status']:
        assert rows['hold'][key] == rows['baseline'][key], f'no-op changed {key}'
    for row in rows.values():
        for status in row['execution_tax_status']:
            assert status['canadian_finalization']['mode'] == 'window_evidence_only'
            assert status['unresolved_inherited_losses'] == []
record = result['outcomes']['synthetic']['trade']
packet = read_sealed(root/record['path'])
assert packet['content_sha256'] == record['content_sha256']
assert packet['sample_status'] == 'synthetic'
baseline, trade, goals = pair(packet, 'baseline', 'trade')
assert len(baseline) == len(trade) == 4 and goals == ['travel']
assert baseline != trade
native_jobs.bound(root)  # Completed native files retain their admitted sources.
try:
    native_jobs.run(root)
except FileExistsError:
    pass
else:
    raise AssertionError('completed worker calculation restarted')

# Same executable baskets, conditional policy and futures; only explicitly
# hypothetical historical currency costs change. The production comparator
# owns CE/goal evidence and provisional selection in every scenario.
variants = {}
for name, cost in [('lower', '1600'), ('nominal', '2000'), ('upper', '2400')]:
    evidence = json.loads(source.read_text())
    evidence['usd_currency_cost_cad']['alice'] = cost
    evidence['provenance'] = f'Synthetic {name} historical currency cost'
    path = Path(f'scenario-{name}.json').resolve()
    path.write_text(json.dumps(evidence))
    variants[name] = native_accounting.bind(unbound_inputs, {
        'synthetic': dict(path=str(path), sha256=native_jobs.native_audit.sha(path))})
family_root = Path('currency-scenarios')
family_design = native_scenarios.prepare(variants, sys.argv[1], settings, [995,996], [1000],
    family_root, nominal='nominal', path_budget=18, phase='synthetic')
assert family_design['path_evaluations'] == 18
assert not list(family_root.rglob('scores*.csv'))
family_result = native_scenarios.run(family_root)
assert set(family_result['cases']) == set(variants)
assert not family_result['independent_confirmation'] and not family_result['recommendation_eligible']
assert not family_result['execution_authority']
for case in family_result['cases'].values():
    comparison = case['comparisons']['synthetic']['trade']
    assert comparison['kind'] == 'native_resource_pair_comparison'
    assert comparison['reference'] == 'baseline' and comparison['candidate'] == 'trade'
native_scenarios.check(family_root)

# Exercise the actual Check -> cache -> single-opening native worker -> audit
# path with both spending rules. All futures remain development-only fixtures.
exports = {}
for mode in native_check.MODES:
    policy = deepcopy(params)
    policy['spending'] = mode
    exports[mode] = dict(schema_version=1, kind='conditional_native_policy_inputs',
        recommendation_eligible=False, bundle_sha256='synthetic-bundle', policies=[dict(
            life='synthetic', plan=fixture['plan'], plan_fingerprint=params['own_source']['fingerprint'],
            strategy='conditional-plan', params=policy)])
opening_request = deepcopy(fixture['request'])
opening_request['candidates'] = []
opening = native_jobs.current_holdings(opening_request)
snapshot = Path('current-holdings.json').resolve()
snapshot.write_text(native_jobs.canonical(opening_request))
evaluation = dict(settings=settings, worlds=[991,992], phase='synthetic', excluded_worlds=[],
    opening_accounting_source=original_source,
    current_holdings=dict(path=str(snapshot), sha256=native_jobs.native_audit.sha(snapshot)))
metadata = dict(as_of=fixture['request']['as_of'], cad_usd=1./1.5,
    lives=[dict(id='synthetic', title='Synthetic short household', fingerprint=params['own_source']['fingerprint'])])
def check(compute=False):
    return native_check.evaluate(exports, metadata, sys.argv[1], evaluation, Path('check-cache'),
        context_id='synthetic', chain=[], allow_compute=compute)
try:
    check()
except native_policy_cache.CalculationRequired:
    pass
else:
    raise AssertionError('Check silently computed missing trajectories')
assert not list(Path('check-cache').rglob('started.json'))
computed = check(True)
assert computed['paths_per_case'] == 2 and not computed['cache_hit']
assert computed['recommendation_id'] is None
assert computed['holdings_snapshot_sha256'] == opening['snapshot_sha256']
assert [a['id'] for a in computed['alternatives']] == list(native_check.MODES)
assert len(list(Path('check-cache').rglob('started.json'))) == 2
cached = check()
assert cached['cache_hit'] and cached['source_receipts'] != computed['source_receipts']
# Cache receipts report compute/reuse status; all measurements must stay exact.
assert cached['alternatives'] == computed['alternatives']
assert len(list(Path('check-cache').rglob('started.json'))) == 2
# Check's current-holdings continuation must be the same household model as
# Optimize's native no-op baseline on these identical development futures.
tpaw_cache = native_policy_cache.evaluate(exports['tpaw'], sys.argv[1], settings, [991,992],
    Path('check-cache'), phase='synthetic', excluded_worlds=[], opening=opening,
    opening_accounting_source=evaluation['opening_accounting_source'])
assert tpaw_cache['cache_hit']
held = next(native_policy_cache.observations(tpaw_cache))
paired = {p['world_id']:p for p in baseline}
for path in held['paths']:
    status = path['execution_tax_status']
    assert status['seed'] == path['world_id']
    assert status['canadian_finalization']['mode'] == 'window_evidence_only'
    assert status['unresolved_inherited_losses'] == []
    for key in ['spending_pv_usd','estate_pv_usd','essential_shortfall_usd','goal_scores','goal_funded_usd']:
        assert path[key] == paired[path['world_id']][key], f'Check/Optimize current holdings differ: {key}'
snapshot.write_text(snapshot.read_text()+'\n')
try:
    check()
except ValueError as error:
    assert 'changed after binding' in str(error)
else:
    raise AssertionError('Check reused an altered current-holdings snapshot')
snapshot.write_text(native_jobs.canonical(opening_request))
# Derived bytes can remain unchanged while the original supplied tax-cost
# evidence or referenced holdings change. Both Optimize admission and Check's
# completed cache must revoke before generating any more worlds.
derived_bytes = source.read_bytes()
for parent in (Path('accounting.json'), Path(fixture['plan']).parent/'lots.csv'):
    original = parent.read_bytes()
    parent.write_bytes(original+b'\n')
    try:
        native_jobs.bound(root)
    except ValueError:
        pass
    else:
        raise AssertionError('changed parent accounting input retained admission')
    try:
        check()
    except ValueError as error:
        assert 'changed after binding' in str(error)
    else:
        raise AssertionError('Check reused derived evidence after its source changed')
    assert source.read_bytes() == derived_bytes
    parent.write_bytes(original)
assert len(list(Path('check-cache').rglob('started.json'))) == 2
source.write_text(source.read_text()+'\n')
try:
    native_jobs.bound(root)
except ValueError:
    pass
else:
    raise AssertionError('changed accounting source retained admission')
# Check prepared its own current-holdings request. Damage to Optimize's
# derived output must not revoke Check while their original sources still match.
assert check()['cache_hit']
check_source = Path(tpaw_cache['opening_accounting']['synthetic']['path'])
assert check_source != source
check_source.write_text(check_source.read_text()+'\n')
try:
    check()
except ValueError as error:
    assert 'changed after binding' in str(error)
else:
    raise AssertionError('Check reused a cache with changed accounting evidence')
