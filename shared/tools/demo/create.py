"""Create invented inputs outside the installation; never inspect a private plan."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'tools/facts'))
from tools.demo.household import create as household
from flex_fixture import fixture
from flex import write_bundle


class Settings:
    def __init__(self):
        self.values = {}

    def setenv(self, key, value):
        self.values[key] = value


def amount(value, provenance='Invented demo amount'):
    return dict(value=value, low=value, high=value, provenance=provenance)


def create(destination, *, app_root, binaries, python, broker_root, broker_python, world_base=510000):
    destination = destination.resolve()
    if destination.exists():
        raise ValueError('Demo destination must be new; never overwrite inputs or evidence')
    if destination.is_relative_to(app_root.resolve()) or destination.is_relative_to(broker_root.resolve()):
        raise ValueError('Demo inputs and state must be outside software')
    inputs = destination/'inputs'
    inputs.mkdir(parents=True)
    env = Settings()
    plan, source, recipe, model = household(inputs, env)
    # Start with the independent schema example, then add a fully replayable
    # invented broker report. No balances or relationships come from a user plan.
    def shift_calendar(node):
        if isinstance(node, dict):
            for key,value in node.items():
                if isinstance(value,int) and (key.endswith('_year') or key in ('salary_end_min','salary_end_max','cost_calendar_end')):
                    node[key] = value-8
                else:
                    shift_calendar(value)
        elif isinstance(node,list):
            for value in node: shift_calendar(value)
    for value in (source,recipe,model): shift_calendar(value)
    recipe['housing_outcomes'] = 'needs_then_quality'
    for key in ('MERRILLFRONT_PLANNING_RECIPE','MERRILLFRONT_CAPACITY_RECIPE'):
        Path(env.values[key]).write_text(json.dumps(recipe))
    source['evaluation_date'] = as_of = '2026-10-02'
    source['cash_buffer'] = dict(months=1,currency='usd')
    source['members'].append(dict(name='example_partner', birth_year=1990, sex='male'))
    model['rent_location'] = model['purchase_location'] = 'riley_park'
    def fix_specs(node):
        if isinstance(node, dict):
            if node.pop('city', None) is not None:
                node['neighbourhood'] = 'riley_park'
            for value in node.values():
                fix_specs(value)
        elif isinstance(node, list):
            for value in node:
                fix_specs(value)
    fix_specs(source)
    for phase in source['housing_needs']:
        for index, tier in enumerate(phase.get('flex_tiers', [])):
            for key in ('rent_spec', 'buy_spec'):
                tier[key]['niceness_percentile'] = 60 + index*10
    report = fixture()
    # The parser stress fixture deliberately contains ambiguous adjustments.
    # This independent demo ledger has no disposals or corporate actions.
    for section in ('Trades','CorporateActions','FIFOPerformanceSummaryInBase'):
        report.find('.//'+section).clear()
    ET.SubElement(report.find('.//FIFOPerformanceSummaryInBase'),
        'FIFOPerformanceSummaryUnderlying', accountId='fixture',symbol='EXAMPLE',assetCategory='STK',
        realizedSTProfit='0',realizedSTLoss='0',realizedLTProfit='0',realizedLTLoss='0',totalRealizedPnl='0')
    starts = {'USD':'94','CAD':'8','BASE_SUMMARY':'99.6'}
    for row in report.findall('.//CashReportCurrency'):
        row.set('startingCash', starts[row.get('currency')])
    for element in report.iter():
        if element.get('symbol') == 'VTI':
            element.set('symbol', 'EXAMPLE')
    position = report.find('.//OpenPosition')
    position.set('position', '1000'); position.set('positionValue', '90000')
    position.set('costBasisMoney', '100000'); position.set('fifoPnlUnrealized', '-10000')
    raw = inputs/'invented-report.xml'
    ET.ElementTree(report).write(raw, encoding='utf-8')
    manifest = write_bundle(raw, inputs/'report', directory=binaries.resolve())
    positions = manifest.with_name(as_of+'.positions.csv')
    basis = dict(as_of=as_of, provenance='Invented native acquisition costs',
        lots_sha256=hashlib.sha256(positions.read_bytes()).hexdigest(),
        lots=[dict(row=0, symbol='EXAMPLE', cad_per_usd=amount(1.6))])
    (inputs/'basis.yaml').write_text(yaml.safe_dump(basis))
    source['accounts'] = [
        dict(name='Demo brokerage', owner='example_adult', type='taxable',
             lots_file=str(positions.relative_to(inputs)), opening_basis_file='basis.yaml'),
        dict(name='Demo Roth', owner='example_partner', type='roth_ira', balance=40000, equity_fraction=.8,
             retirement_facts=dict(confirmed_on=as_of,provenance='household_attestation',
                                   canadian_roth_election_filed=True)),
        dict(name='Demo reserve', owner='example_adult', type='cash', balance=30000),
    ]
    source['ca_net_capital_loss_carryforward'] = dict(example_adult=0, example_partner=0)
    source['us_capital_loss_carryover'] = dict(short_term=0, long_term=0, as_of_year=2025)
    source['opening_tax_year'] = dict(as_of=as_of, provenance='Entirely invented demo ledger',
        income=[dict(member='example_adult', tax_character=character,
                     usd=amount(value, 'Invented IBKR '+label), cad=amount(value/.7))
                for character,value,label in [('stcg',0,'stcg'),('ltcg',0,'ltcg'),('ordinary_interest',5,'dividend'),('ordinary_interest',2.4,'broker interest')]],
        tax_paid_usd=amount(0), tax_paid_cad={}, remaining_income=dict(example_salary=amount(12000)))
    source['opening_tax_year']['income'].append(dict(member='example_adult',
        tax_character='employment_salary', usd=amount(36000), cad=amount(36000/.7)))
    plan.write_text(yaml.safe_dump(source, sort_keys=False))
    (inputs/'MERRILLFRONT_LIFE_MODEL.json').write_text(json.dumps(model))
    # Four independently invented life outcomes; one root policy decision.
    lives = [f'{life["id"]}kids{n}' for life in recipe['lives'] for n in recipe['child_counts']]
    space = dict(schema_version=1, relative_risk_aversion=2, shares=[40,70],
                 forks=dict(root=dict(year=2031, parent=None, lives=lives)))
    space['presentation'] = dict(
        forks=dict(root=dict(label='Future choices',question='Which paths should remain possible?')),
        lives={f'{life["id"]}kids{n}':dict(label=f'{life["title"]} · {n} child' + ('ren' if n>1 else ''),
            description=f'Invented {life["home"]} scenario with {n} dependent' + ('s' if n>1 else ''))
            for life in recipe['lives'] for n in recipe['child_counts']})
    (inputs/'policy-space.json').write_text(json.dumps(space))
    broker = inputs/'broker'; broker.mkdir()
    config = dict(default_allocation='merrillfront', allocations=dict(merrillfront={}),
        eligible_funds=['VTI','VGSH'], tax_rates=dict(short_term=.3,long_term=.15),
        facts=dict(household_plan='../plan.yaml',account='Demo brokerage'),
        min_cash_reserve=50, equity_weights=dict(US=1,Developed_Intl=0,Emerging=0),
        # Invented settings for the rebalancing rule; not an account policy.
        rule=dict(lower_trigger='.75',lower_destination='.78',upper_destination='.82',upper_trigger='.85',
                  max_gain_per_excess='.25',min_excess_share='.4',trading_cost='.002',min_order_usd=100,bond_fund='VGSH'))
    for name, value in [('config.yaml',config), ('symbol_mapping.yaml',dict(EXAMPLE=dict(US=1),VTI=dict(US=1),VGSH=dict(Bonds=1))),
                         ('equivalents.yaml',dict(equivalents={})),('tax_profile.yaml',dict(filing_status='married_filing_jointly'))]:
        (broker/name).write_text(yaml.safe_dump(value))
    quotes = inputs/'observations.json'
    quotes.write_text(json.dumps(dict(schema_version=1,invented=True,as_of=as_of,
        caches={'.price_cache.json':{'VT':['100',as_of],'EXAMPLE':['90',as_of],'VTI':['100',as_of],'VGSH':['50',as_of]},
                '.div_rate_cache.json':{'VT':'1.0','EXAMPLE':'1.0','VTI':'1.2','VGSH':'1.0'}})))
    (inputs/'spending-config.json').write_text(json.dumps(dict(window_start='2026-01-01',manual=[],accounts=[])))
    (inputs/'spending.json').write_text(json.dumps(dict(schema_version=1,invented=True,
        as_of=as_of+'T00:00:00Z',window_start='2026-01-01',window_end='2026-09-30',
        accounts=[dict(label='Invented checking',primary_currency='USD',
            categories=[dict(id=1,name='Example groceries'),dict(id=2,name='Example salary',is_income=True)],
            transactions=[dict(category_id=1,amount='3000',to_base=3000),
                          dict(category_id=2,amount='-36000',to_base=-36000)])])))
    (destination/'state').mkdir()
    (destination/'state/lm_mapping.json').write_text(json.dumps({'Example groceries':'essential',
        'Example salary':{'income':'example_salary'}}))
    env.values.update(MERRILLFRONT_MODE='demo', MERRILLFRONT_APP_ROOT=str(app_root.resolve()),
        MERRILLFRONT_BIN_DIR=str(binaries.resolve()),MERRILLFRONT_PYTHON=str(python.absolute()),
        MERRILLFRONT_PLAN=str(plan),MERRILLFRONT_STATE_DIR=str(destination/'state'),
        MERRILLFRONT_POLICY_SPACE=str(inputs/'policy-space.json'),
        MERRILLFRONT_SPENDING_CONFIG=str(inputs/'spending-config.json'),
        MERRILLFRONT_DEMO_SPENDING=str(inputs/'spending.json'),LM_CAD_USD='0.7',
        IBKR_TRANSITION_CONFIG=str(broker/'config.yaml'),IBKR_TRANSITION_APP_ROOT=str(broker_root.resolve()),
        IBKR_TRANSITION_PYTHON=str(broker_python.absolute()),IBKR_TRANSITION_STATE_DIR=str(destination/'broker-state'),
        IBKR_DEMO_OBSERVATIONS=str(quotes),RAYON_NUM_THREADS='2',MERRILLFRONT_WORKERS='1')
    from tools.demo.native_inputs import create as native_inputs
    env.values.update(native_inputs(inputs,plan,manifest,binaries.resolve()/'finplan',
                                    Path(env.values['MERRILLFRONT_DESCENDANT_TEMPLATE']),world_base=world_base))
    config_path = destination/'runtime.json' 
    config_path.write_text(json.dumps(dict(schema_version=1,environment=env.values),indent=2)+'\n')
    return config_path


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('destination','app-root','binaries','python','broker-root','broker-python'):
        parser.add_argument('--'+key, type=Path, required=True)
    parser.add_argument('--world-base',type=int,default=510000,help='Fresh declared demo roster namespace; never reuse held-out study futures')
    args=parser.parse_args()
    print(create(args.destination,app_root=args.app_root,binaries=args.binaries,python=args.python,
                 broker_root=args.broker_root,broker_python=args.broker_python,world_base=args.world_base))
