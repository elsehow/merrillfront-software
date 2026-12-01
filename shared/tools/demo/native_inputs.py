"""Declared invented evidence for the native demo, never inferred private facts.

Only the demo factory calls this helper. Source compilation, report reconciliation,
accounting admission, bootstrap, search and publication use production machinery.
"""
from datetime import date, timedelta
import hashlib
import json
import os
from pathlib import Path
import subprocess

from tools.comparison.contract import seal


def create(inputs, plan, manifest, binary, lifecycle, *, world_base=510000):
    if type(world_base) is not int or not 0 <= world_base <= 2**31-101:
        raise ValueError('Demo world base must be a nonnegative bounded integer')
    from tools.facts.acquisition_history import extract
    def write(name, value):
        path = inputs/name
        path.write_text(json.dumps(value, indent=2)+'\n')
        return str(path)
    def sha(path):
        return hashlib.sha256(Path(path).read_bytes()).hexdigest()
    env = {k:v for k,v in os.environ.items() if not k.startswith(('MERRILLFRONT_','IBKR_','LM_'))}
    env['MERRILLFRONT_MODE'] = 'demo'
    env['RAYON_NUM_THREADS'] = '2'
    result = subprocess.run([str(binary), 'describe-plan', '--plan', str(plan),
        '--accounting-inventory', '--lifecycle-template', str(lifecycle)], env=env,
        cwd=inputs, capture_output=True, text=True, check=True, timeout=60)
    inventory = json.loads(result.stdout)['opening_accounting_inventory']
    as_of = '2026-10-02'
    def prop(symbol, scale='1'):
        return dict(identity='invented:'+symbol, shares_per_native_unit=scale)
    purchases = dict(equity=dict(VTI=dict(fraction=1.,opening_price_usd=100.)),
                     bond=dict(VGSH=dict(fraction=1.,opening_price_usd=50.)))
    properties = {s:prop(s) for s in ('EXAMPLE','VTI','VGSH')}
    broker = inventory['accounts']['Demo brokerage']
    lots = [dict({k:lot[k] for k in ('row','symbol','quantity','us_per_unit','cad_per_unit','reported_source')},
                 property=properties[lot['symbol']]) for lot in broker['lots'] if lot['reported_source']]
    roth = inventory['accounts']['Demo Roth']
    observed = dict(owner='example_partner',currency='Usd',
        provenance='Entirely invented demo custody',
        basis=dict(kind='modeled_estimate', assumption='Invented 80/20 broad equity and bond fund sleeves'),
        lots=[dict({k:lot[k] for k in ('row','symbol','quantity','market_unit_price','reported_source')},
                   property=prop('VTI','0.01') if lot['symbol']=='SYNTH_STOCKS' else prop('VGSH','0.02'))
              for lot in roth['lots']],
        purchases=purchases, purchase_properties={s:properties[s] for s in ('VTI','VGSH')})
    evidence = dict(schema_version=1,as_of=as_of,
        household_inputs_sha256=inventory['household_inputs_sha256'],
        provenance='Entirely invented development ledger; no household source read',
        securities={'Demo brokerage':dict(lots=lots,purchases=purchases,
            purchase_properties={s:properties[s] for s in ('VTI','VGSH')})},
        observed_securities={'Demo Roth':observed},
        broker_cash={'Demo brokerage':dict(reported_at=as_of,
            positions_sha256=broker['source_files']['lots_file']['sha256'],cad_to_usd='.7',
            cad=dict(owner='example_adult',reported_at=as_of,provenance='Invented CAD opening',
                     units_cad='10',cost_usd='7',basis_method='consistent_pro_rata_bank_accounts',
                     treatment='section988_investment'))},
        currency_treatment='individual_capital_usd', usd_currency_cost_cad={'example_adult':'43000'},
        minimum_cash_usd='50',cash_reserve=dict(broker_account='Demo brokerage',target_from_plan=True),
        acquisition_history={'Demo brokerage':extract(manifest)},
        acquisition_declarations=[dict(claim='no_acquisitions',account='Demo Roth',
            properties=[v['identity'] for v in properties.values()],
            **{'from':'2026-09-01','through':as_of},source=dict(kind='household_statement',
                statement='Invented scenario: no acquisitions in this interval.',recorded_on=as_of))],
        canadian_policy=dict(schema_version=1,method='affiliated-carried-weights-assumed-window-close-v1',
            assumed_no_usable_basis_accounts=['Demo Roth'],
            scopes=[dict(source_member='example_adult',property=v['identity'],
                affiliated_taxable_accounts=['Demo brokerage'],affiliated_observed_accounts=['Demo Roth'],
                **{'from':'2026-01-01','through':'2200-12-31'},
                treatment='ordinary_individual_taxable_capital',
                excluded_identical_property_and_rights_absent=True,statutory_exceptions_absent=True)
                for v in properties.values()]))
    accounting = write('opening-accounting.json',evidence)
    # Three toy months exercise dated-fund joins, including a distribution.
    quotes = write('invented-fund-history.json', [dict(date=str(date(1999,12,30)+timedelta(days=i)),
        close=50+i*.01, distribution=.1 if i==34 else 0,capital_gain_distribution=0)
        for i in range(95)])
    equity = write('invented-equity-history.json', [dict(month=f'2000-{m:02}',nominal_total_return=r)
        for m,r in enumerate((.01,-.04,.02),1)])
    market = write('invented-market.json',dict(schema_version=1,
        base=dict(housing_calendar=True,equity='cap_weight',safe_asset='nominal_bill'),
        start='2000-01',end='2000-03',block_size=2,bond_coverage='require_named',
        equity_proxy=dict(source=dict(path=equity,sha256=sha(equity),label='Invented global equity returns'),
                          dividend_assumption='retain_base_dividend_and_withholding_legs'),
        funds=dict(DEMO_BOND=dict(kind='observed',source=dict(path=quotes,sha256=sha(quotes),label='Invented bond fund'))),
        accounts={name:dict(kind='bond_fund',fund='DEMO_BOND',income='ordinary_dividend_us')
                  for name in ('Demo brokerage','Demo Roth')},
        purchase_policies={name:purchases for name in ('Demo brokerage','Demo Roth')}))
    risks={}
    for scale in (.5,1.,2.):
        risks[str(scale)] = write(f'invented-risk-{scale}.json',dict(schema_version=1,
            method='empirical-relative-gross-core-bootstrap-v2',calibrated_on=as_of,block_months=3,
            months=[f'{2024+i//12}-{i%12+1:02}' for i in range(24)],
            securities=dict(VT=[1.]*24,SYNTH_STOCKS=[1.]*24,VTI=[1.]*24,
                EXAMPLE=[1.+scale*(.02 if i%2 else -.02) for i in range(24)]),
            provenance=dict(synthetic=True,residual_scale=scale,source='Invented alternating residuals')))
    # These rosters are local demo fixtures, not any private/frozen study's IDs.
    reserved = write('invented-reserved-roster.json', seal(dict(world_ids=[world_base+99,world_base+100])))
    opening = write('invented-current-holdings.json',dict(schema_version=2,
        account='Demo brokerage',as_of=as_of,source_revision=sha(manifest),
        cash_usd=100.,cad_per_usd=1/.7,
        lots=[dict(symbol='EXAMPLE',quantity=1000.,value_usd=90000.,basis_usd=100000.,
                   basis_cad=144000.,acquired='2024-01-01')],candidates=[]))
    evaluation=write('native-evaluation.json',dict(settings=dict(market_inputs=market,
        sequencer='proportional',lifecycle_template=str(lifecycle),security_risk=risks['1.0'],tail_alpha=.1),
        worlds=[world_base+91,world_base+92],phase='synthetic',excluded_worlds=[world_base+99,world_base+100],
        current_holdings=dict(path=opening,sha256=sha(opening)),
        opening_accounting_source=dict(schema_version=1,
            plan=dict(path=str(plan),sha256=sha(plan)),evidence=dict(path=accounting,sha256=sha(accounting)))))
    search=write('native-search.json',dict(schema_version=1,risk_models=risks,
        exploration=[world_base+1,world_base+2],confirmation=[world_base+11,world_base+12],reserved_rosters=[reserved],path_budget=2000))
    return dict(MERRILLFRONT_NATIVE_EVALUATION=evaluation,MERRILLFRONT_NATIVE_SEARCH=search)
