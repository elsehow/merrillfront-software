"""Zero-world synthetic policy-family admission across the two applications."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from . import allocation, joint, native_jobs


def exercise(binary, broker_root, root):
    sys.path.insert(0, str(broker_root))
    from src.planner.joint_proposals import allocation_inputs

    def write(name, value):
        path = root/name
        path.write_text(json.dumps(value))
        return str(path)

    def cli(*args):
        process = subprocess.run([str(binary), *args], capture_output=True, text=True,
                                 cwd=root, timeout=1800)
        if process.returncode:
            raise AssertionError(process.stderr)
        return json.loads(process.stdout)

    plan = root/'plan.yaml'
    (root/'lots.csv').write_text('Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass\nVTI,1000,1000000,1000000,20200102;120000,20200102;120000,STK\n')
    plan.write_text('''evaluation_date: 2026-01-01
tax: proportional
members: [{name: alice, birth_year: 1940, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, lots_file: lots.csv}]
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 12000, end_year: 2050}]
  flexible: [{name: travel, amount_per_yr: 1200, end_year: 2050}]
goals:
  - {id: travel, priority: 1, jnd: 0.05, unit: {kind: fraction_of_cost_funded}, binds: [{lines: [travel]}]}
opening_tax_year:
  as_of: 2026-01-01
  provenance: synthetic fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: fixture}
  tax_paid_cad: {}
  remaining_income: {}
''')
    prepared = cli('tpaw-preview','prepare','--request',write('prepare.json',dict(lives=[dict(
        id='synthetic',title='Synthetic',plan=str(plan),child_count=0,salary_end_year=2026,
        home='rent',housing_description='Synthetic rent')])))
    bundle = write('bundle.json',prepared)
    planning = cli('tpaw-preview','planning-inputs','--bundle',bundle,'--request',
        write('planning-inputs-request.json',dict(selected=['synthetic'],
            relative_risk_aversion=.79,accounted_reference=True)))
    assert planning['kind'] == 'conditional_planning_inputs'
    assert planning['worlds_generated'] == 0 and planning['recommendation_eligible'] is False
    assert planning['forecast_budget_scope'] == (
        'scheduled_policy_inputs_only_not_simulated_outcomes_or_captured_accounting_reference')
    assert planning['current_liquid_stock_percent'] == 100.
    assert len(planning['policies']) == 1
    assert planning['policies'][0]['life'] == 'synthetic'
    assert planning['policies'][0]['opening_forecast_budget']['scheduled_targets_funded']
    write('planning-inputs.json', planning)
    study = dict(context_id=allocation.digest({'fixture':'synthetic-policy-space'}),shares={'60':60.,'80':80.,'now':100.},
        current_stock_percent=planning['current_liquid_stock_percent'],relative_risk_aversion=.79,
        accounts=planning['accounts'], portfolio=planning['portfolio'],
        forks=dict(root=dict(parent=None,lives=['synthetic'],source='synthetic',year=2027),
                   later=dict(parent='root',lives=['synthetic'],source='synthetic',year=2030)))
    account = next(a for a in prepared['accounts'] if a['name']=='broker')
    snapshot = dict(valuation=dict(account='broker',**{k:account[k] for k in ('equity_usd','bond_usd','cash_usd')}),
        cash_minimum_usd=0,equity_weights=dict(US=1.,Developed_Intl=0.,Emerging=0.))
    seed = allocation.initial_search_reference(study, snapshot, dict(
        context_id=study['context_id'], selected=['synthetic'], generation=0))
    incumbent = seed['conditional_policy']
    assert seed['household_stock_percent'] == 100
    assert seed['acceptable_allocations']['status'] == 'unevaluated_reference'
    family = allocation.policy_neighbors(study,incumbent)
    assert len(family) == 5 and 'results' not in study
    receipt = allocation.policy_search_receipt(study, snapshot, seed)
    assert receipt['acceptable_allocations']['status'] == 'unevaluated_policy_neighborhood'
    assert receipt['policy_search']['global_optimum_claim'] is False
    assert {row['label']:row['policy'] for row in receipt['acceptable_allocations']['candidates']} == family
    weights, reference, excluded = allocation_inputs(receipt,lambda value:value)
    assert reference == incumbent['root_label'] and not excluded and set(weights)==set(family)
    same_opening = [key for key,value in weights.items() if value == weights[reference]]
    assert len(same_opening)==3
    handoffs = {}
    for key,policy in family.items():
        exported = cli('tpaw-preview','native-policy','--bundle',bundle,'--request',
            write(key+'.json',dict(selected=['synthetic'],relative_risk_aversion=.79,
                accounted_reference=True,chain=policy['chains']['synthetic'])))
        handoff = dict(schema_version=1,kind='selected_native_policy_inputs',context_id=study['context_id'],
            policy=deepcopy(policy),exports=[exported],recommendation_eligible=False)
        handoff['handoff_id'] = allocation.digest(handoff)
        handoffs[key] = handoff
    arms = {('baseline' if key==reference else f'candidate_{index}'):key
            for index,key in enumerate(family)}
    request = dict(schema_version=2,account='broker',as_of='2026-01-01',source_revision=study['context_id'],
        cash_usd=0,cad_per_usd=1/prepared['cad_usd'],
        lots=[dict(symbol='VTI',quantity=1000,value_usd=1000000,basis_usd=1000000,
                   basis_cad=1000000/prepared['cad_usd'],acquired='2020-01-02')],
        candidates=[dict(id=arm,sales=[],buys=[],fees_usd=0) for arm in arms])
    inputs = joint.bind(handoffs,request,dict(hold=reference,**arms),'baseline')
    settings = dict(market_deck='global-developed-with-housing',global_safe_asset='nominal-bill',
        sequencer='proportional',lifecycle_template=None,security_risk=None,tail_alpha=.1)
    binding = native_jobs.preflight(inputs,binary,settings,[33217,33218],root/'admission',
        phase='synthetic',excluded_worlds=[])
    # This admits policies/opening inputs, not finalized executable orders.
    # No broker proposal envelope or trade-feasibility authority is invented.
    assert binding['executable_validation'] is None
    _, retained, actual = native_jobs.bound(root/'admission')
    assert retained == binding and actual == inputs
    assert len(binding['jobs']) == 1 and len(binding['jobs'][0]['designs']) == 4
    assert not (root/'admission'/'started.json').exists()
    result = dict(kind='synthetic_policy_family_admission',policies=len(family),
        planning_inputs='native_scheduled_forecast_no_simulated_outcomes',
        initial_reference='unevaluated_holdings_seed',
        same_opening_policies=len(same_opening),worlds_generated=0,
        binding_sha256=binding['content_sha256'],broker_trade_feasibility_validated=False,
        recommendation_eligible=False,execution_authority=False)
    write('result.json',result)
    return result


if __name__=='__main__':
    binary,broker,root = map(lambda p:Path(p).resolve(),sys.argv[1:])
    root.mkdir(parents=True,exist_ok=False)
    print(json.dumps(exercise(binary,broker,root)))
