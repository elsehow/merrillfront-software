"""Synthetic CLI integration fixture; no household inputs or reserved futures."""
from copy import deepcopy
from datetime import date, timedelta
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from . import native_choice, native_jobs, native_market
from .identity import digest
from tools.runs import native_check, native_policy_cache


def exercise(binary, root):
    def write(name, value):
        path = root/name
        path.write_text(json.dumps(value))
        return str(path)

    def cli(*args):
        result = subprocess.run([binary, *args], cwd=root, capture_output=True, text=True, timeout=1800)
        if result.returncode:
            raise AssertionError(result.stderr)
        return json.loads(result.stdout)

    quotes = write('observed.json', [dict(date=str(date(1999,12,30)+timedelta(days=i)),
        close=100+i*.01, distribution=.1 if i==34 else 0, capital_gain_distribution=0)
        for i in range(95)])
    equity = write('equity.json', [dict(month=f'2000-{m:02}', nominal_total_return=r)
        for m,r in enumerate((.01,-.04,.02),1)])
    manifest = write('manifest.json', dict(schema_version=1,
        base=dict(housing_calendar=True, equity='cap_weight', safe_asset='nominal_bill'),
        start='2000-01', end='2000-03', block_size=2,
        equity_proxy=dict(source=dict(path=equity, sha256=native_market.sha(equity),
            label='Synthetic all-world equity proxy'),
            dividend_assumption='retain_base_dividend_and_withholding_legs'),
        funds=dict(TEST=dict(kind='observed', source=dict(path=quotes,
            sha256=native_market.sha(quotes), label='Synthetic daily fixture'))),
        accounts=dict(broker=dict(kind='bond_fund', fund='TEST', income='ordinary_dividend_us'),
            **{'Example bond plan':dict(kind='bond_fund', fund='TEST', income='ordinary_dividend_us'),
               'Example balanced plan':dict(kind='reinvesting_fund', fund='TEST')}),
        purchase_policies=dict(broker=dict(
            equity=dict(VTI=dict(fraction=1., opening_price_usd=1000.)),
            bond=dict(VGSH=dict(fraction=1., opening_price_usd=50.))))))
    plan = root/'plan.yaml'
    (root/'lots.csv').write_text('Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass\nVTI,1000,1000000,1000000,20200102;120000,20200102;120000,STK\n')
    plan.write_text('''evaluation_date: 2026-01-01
tax: proportional
members: [{name: alice, birth_year: 1940, sex: female}]
accounts:
  - {name: broker, owner: alice, type: taxable, lots_file: lots.csv}
  - name: Example bond plan
    owner: alice
    type: 457b
    balance: 1000
    equity_fraction: 0
    retirement_facts: {confirmed_on: 2026-01-01, provenance: household_attestation, employment_ended: true}
  - name: Example credit plan
    owner: alice
    type: 457b
    balance: 1000
    equity_fraction: 0
    retirement_facts: {confirmed_on: 2026-01-01, provenance: household_attestation, account_type_confirmed: false, annual_nominal_credit: 0.04, employment_ended: true}
  - name: Example balanced plan
    owner: alice
    type: 457b
    balance: 1000
    equity_fraction: 0.8
    retirement_facts: {confirmed_on: 2026-01-01, provenance: household_attestation, employment_ended: true}
  - name: Example refund contract
    owner: alice
    type: ucrp
    balance: 1000
    equity_fraction: 0
    retirement_facts:
      confirmed_on: 2026-01-01
      provenance: household_attestation
      employment_ended: true
      ucrp: {pension_vested: false, benefit: refund_of_accumulations, annual_nominal_interest: 0.04, withdrawal_policy: when_needed, withdrawal_tax: ordinary_income}
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 12000, end_year: 2050}]
  flexible: [{name: travel, amount_per_yr: 1200, end_year: 2050}]
goals:
  - id: travel
    priority: 1
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
opening_tax_year:
  as_of: 2026-01-01
  provenance: synthetic fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: fixture}
  tax_paid_cad: {}
  remaining_income: {}
''')
    prepared = cli('tpaw-preview', 'prepare', '--request', write('prepare.json', dict(lives=[dict(
        id='synthetic', title='Synthetic', plan=str(plan), child_count=0, salary_end_year=2026,
        home='rent', housing_description='Synthetic rent')])) )
    bundle = write('bundle.json', prepared)
    exports = {}
    for spending in ('planned_spending', 'tpaw'):
        exports[spending] = cli('tpaw-preview', 'native-policy', '--bundle', bundle,
            '--request', write(spending+'.json', dict(selected=['synthetic'], relative_risk_aversion=.79,
                accounted_reference=True, spending=spending, market_inputs=manifest)))
    exported = exports['planned_spending']
    market = native_market.exported(exported)
    assert market == native_market.exported(exports['tpaw'])
    assert market['calibration_validated'] is False
    assert market['deck']['equity_proxy']['label'] == 'Synthetic all-world equity proxy'
    assert market['sources']['equity_proxy']['sha256'] == native_market.sha(equity)
    assert market['purchase_policies']['broker']['equity']['VTI']['opening_price_usd'] == 1000.
    assert market['purchase_policies']['broker']['bond']['VGSH']['fraction'] == 1.
    # TEST is synthetic history for every routed fund, not a real account
    # calibration. Named contracts mirror the supported account combinations.
    accounts = {a['name']:a for a in exported['policies'][0]['account_continuation']}
    assert accounts['Example credit plan']['annual_nominal_credit'] == .04
    assert accounts['Example credit plan']['access']['available_from'] is None
    assert accounts['Example refund contract']['annual_nominal_credit'] == .04
    assert market['accounts']['Example balanced plan']['kind'] == 'reinvesting_fund'
    assert 'Example credit plan' not in market['accounts'] and 'Example refund contract' not in market['accounts']
    settings = dict(market_inputs=manifest, sequencer='proportional', lifecycle_template=None,
                    security_risk=None, tail_alpha=.1)
    inputs = native_jobs.policy_inputs(exported)
    binding = native_jobs.preflight(inputs, binary, settings, [33217,33218], root/'worker',
                                   phase='synthetic', excluded_worlds=[])
    assert all(binding['sources'][p] == h for p,h in native_market.files(market).items())
    native_jobs.run(root/'worker')
    native_jobs.completed_policy(root/'worker')
    # Plan and Check consume this identical native policy, with Check's second
    # spending rule explicitly exported against the same market source.
    policy = exported['policies'][0]
    display = dict(as_of='2026-01-01', cad_usd=prepared['cad_usd'],
                   lives=[dict(id='synthetic', title='Synthetic', fingerprint=policy['plan_fingerprint'])])
    evaluation = dict(settings=settings, worlds=[33217,33218], phase='synthetic', excluded_worlds=[])
    cache = root/'cache'
    import shutil
    shutil.copytree(root/'worker', cache/binding['content_sha256'])
    checked = native_check.evaluate(exports, display, binary, evaluation, cache,
        context_id='synthetic', chain=[], allow_compute=True)
    again = native_check.evaluate(exports, display, binary, evaluation, cache,
        context_id='synthetic', chain=[])
    assert again['cache_hit'] and again['alternatives'] == checked['alternatives']
    assert all(c['paths_per_case'] == 2 for c in [checked, again])
    # Identical actions and continuation must have identical paired consequences.
    context = 'a'*64
    request = dict(schema_version=2, account='broker', as_of='2026-01-01', source_revision=context,
        cash_usd=0, cad_per_usd=1/prepared['cad_usd'],
        lots=[dict(symbol='VTI', quantity=1000, value_usd=1000000, basis_usd=1000000,
                   basis_cad=1000000/prepared['cad_usd'], acquired='2020-01-02')],
        candidates=[dict(id='baseline', sales=[], buys=[], fees_usd=0),
                    dict(id='replica', sales=[], buys=[], fees_usd=0)])
    job = deepcopy(inputs['jobs'][0])
    job['conditional_policies'] = dict(schema_version=1, policies=[dict(id=arm,
        params=deepcopy(policy['params'])) for arm in ('hold','baseline','replica')])
    joint_inputs = dict(schema_version=1, kind='selected_life_joint_inputs',
        context_id=context, selected=['synthetic'], bundle_sha256=exported['bundle_sha256'],
        reference='baseline', request=request, arm_roots=dict(hold='root', baseline='root', replica='root'),
        jobs=[job], market_inputs=market, personal_life_probabilities=None,
        recommendation_eligible=False, execution_authority=False)
    joint_inputs['inputs_id'] = digest(joint_inputs)
    native_jobs.preflight(joint_inputs, binary, settings, [33217,33218], root/'joint',
                          phase='synthetic', excluded_worlds=[])
    native_jobs.run(root/'joint')
    *_, comparisons = native_choice.compare_run(root/'joint')
    comparison = comparisons['synthetic']['replica']
    assert comparison['market_inputs'] == market
    assert comparison['execution_authority'] is False
    assert comparison['comparison']['delta_ce_usd'] == 0
    # Even an economically neutral raw-file edit revokes cached evidence.
    Path(equity).write_text(Path(equity).read_text()+'\n')
    try:
        native_policy_cache.evaluate(exported, binary, settings, [33217,33218], cache,
                                     phase='synthetic', excluded_worlds=[])
    except ValueError:
        pass
    else:
        raise AssertionError('Changed equity proxy source reused native evidence')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='merrillfront-synthetic-market-') as directory:
        exercise(str(Path(sys.argv[1]).resolve()), Path(directory).resolve())
