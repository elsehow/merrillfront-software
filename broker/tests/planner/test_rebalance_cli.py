"""`portfolio rebalance` end to end on invented inputs; no network, no private data.

The household plan, Flex report and quotes come from the development gate's demo
runtime. Fund compositions, issuers and the mandate below are invented here.
A passing run shows the workflow holds together, not that any model is valid.
"""
from datetime import date
import json
import os
from pathlib import Path
import shutil

from src.planner.optimizer.types import search_passed
import pytest
import yaml
from click.testing import CliRunner

from src.planner.cli import main

DAY = date(2026, 10, 2)
OWNER = 'Invented Owner'
IN_SCOPE = ('portfolio', 'compositions', 'bundle', 'identity', 'mandate', 'tax', 'market', 'policy',
            'readiness', 'proposal')


class World:
    def __init__(self, root, config, data):
        self.root, self.config, self.data, self.workspace = root, config, data, root / 'workspace'

    def run(self, *args, as_of=DAY, code=0, workspace=None):
        """Invoke the CLI as an operator would; return parsed JSON output."""
        result = CliRunner().invoke(main, [
            '--config-dir', str(self.config), 'rebalance', '--workspace', str(workspace or self.workspace),
            '--as-of', as_of.isoformat(), '--json', *map(str, args)], catch_exceptions=False)
        assert result.exit_code == code, result.output
        return json.loads(result.stdout) if result.exit_code != 2 else result.output

    def status(self, **kwargs):
        payload = self.run('status', **kwargs)
        return payload, {g['goal']: g for g in payload['goals']}

    def manifest(self, **composition):
        defaults = dict(catalog=self.data / 'catalog.json', store=self.data / 'store',
                        security_master=self.data / 'registry.json', direct_securities=self.data / 'direct.json')
        defaults.update(composition)
        (self.workspace / 'rebalance.json').write_text(json.dumps(dict(
            schema_version=1, kind='rebalance_workspace', additional_holdings=[],
            composition={k: str(v) if v else None for k, v in defaults.items()})))

    def mandate(self, **changes):
        values = {'target-fund': 'VT', 'target-basis': 'published_stock_only_v1',
                  'identity-basis': 'security_master_v1', 'equity': '.8', 'bond': '.2', 'reit': '0', 'cash': '0',
                  'max-company-drift': '.05', **changes}
        args = [x for k, v in values.items() for x in ('--' + k, v)]
        return self.run('mandate', 'confirm', *args, '--confirmed-by', OWNER, '--write')

    def reach_proposal(self, manifest=None, **mandate):
        """The whole path from an empty directory to a saved proposal."""
        self.run('init', '--write')
        self.manifest(**(manifest or {}))
        for symbol in ('VT', 'VTI'):
            self.run('compositions', 'import', '--symbol', symbol, '--file', self.data / f'{symbol}.json', '--write')
        self.mandate(**mandate)
        self.run('bundle', 'freeze', '--write')
        self.run('quotes', 'freeze', '--write')
        self.run('tax', 'confirm', '--confirmed-by', OWNER, '--write')
        self.run('policy', 'confirm', '--confirmed-by', OWNER, '--write')
        return self.run('propose', '--write')['proposal']


def composition_data(folder, *, changed_identifier=False, funds=(('VT', (50, 50)), ('VTI', (0, 100))),
                     reserves=0, weightless=()):
    """Two invented companies. By default: an Elm-only fund, a 50/50 benchmark, and
    the demo's directly held EXAMPLE stock identified as the Cedar company.
    `reserves` moves that percentage of every fund into a cash row, and
    `weightless` names funds that also publish one stock row with no weight,
    which is how real provider files look."""
    from src.planner.merrillfront_trades import module
    module('composition')
    from tools.demo.security_identity import reference
    from tools.facts.security_master import create, revise
    folder.mkdir()
    source = dict(provider='vanguard', page='https://example.invalid/invented',
                  url='https://example.invalid/invented.json', min_published_weight=.9 if reserves else 1,
                  max_turnover=.9)
    (folder / 'catalog.json').write_text(json.dumps(dict(
        schema_version=1, sources={s: source for s in dict(funds)},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40}))))
    rows = [dict(holdingName='Invented Cedar', ticker='CEDAR', cusip='123456101'),
            dict(holdingName='Invented Elm', ticker='ELM', cusip='999999999' if changed_identifier else '654321101')]
    for symbol, weights in dict(funds).items():
        scale = (100 - reserves) / 100
        holdings = {'equity': [dict(row, percentOfFunds=w * scale, marketValue=10 * w)
                               for row, w in zip(rows, weights) if w]}
        if symbol in weightless:
            holdings['equity'].append(dict(holdingName='Invented Blocked Receipt', ticker='BLOCKED', cusip='',
                                           percentOfFunds=None, marketValue=None))
        if reserves:
            holdings['shortTermReserves'] = [dict(holdingName='Invented Reserve', percentOfFunds=reserves)]
        (folder / f'{symbol}.json').write_text(json.dumps(
            {'latestEffectiveDate': DAY.isoformat(), DAY.isoformat(): holdings}))
    authorities, records, _ = reference()
    (folder / 'registry.json').write_text(json.dumps(revise(create(authorities), **records)))
    (folder / 'direct.json').write_text(json.dumps([dict(ticker='EXAMPLE', name='Invented Cedar', cusip='123456101')]))
    return folder


@pytest.fixture
def world(tmp_path, monkeypatch):
    import socket

    def forbidden(*args, **kwargs):
        raise AssertionError('The rebalance workflow attempted a network connection')
    monkeypatch.setattr(socket.socket, 'connect', forbidden)
    monkeypatch.setenv('MERRILLFRONT_MODE', 'demo')
    config = tmp_path / 'config'
    shutil.copytree(Path(os.environ['IBKR_TRANSITION_CONFIG']).parent, config)
    settings = yaml.safe_load((config / 'config.yaml').read_text())
    # A named invented target: the demo's Plan-derived allocation needs Optimize.
    settings.update(default_allocation='target', allocations={'target': {'US': .8, 'Bonds': .2}})
    settings['facts']['household_plan'] = os.environ['MERRILLFRONT_PLAN']
    (config / 'config.yaml').write_text(yaml.safe_dump(settings))
    return World(tmp_path, config, composition_data(tmp_path / 'composition'))


# Run by the shared interpreter, as the demo creator does: an invented Flex report
# with two lots of one fund (a long-term gain and a loss), its normalized bundle
# and a matching invented Canadian basis. Nothing is derived from a real account.
FUND_REPORT = """
import hashlib, sys, xml.etree.ElementTree as ET
from pathlib import Path
import yaml
root, inputs = Path(sys.argv[1]), Path(sys.argv[2])
sys.path[:0] = [str(root), str(root / 'tools/facts')]
from flex_fixture import fixture
from flex import write_bundle
report = fixture()
for section in ('Trades', 'CorporateActions', 'FIFOPerformanceSummaryInBase'):
    report.find('.//' + section).clear()
ET.SubElement(report.find('.//FIFOPerformanceSummaryInBase'), 'FIFOPerformanceSummaryUnderlying',
    accountId='fixture', symbol='VTI', assetCategory='STK', realizedSTProfit='0', realizedSTLoss='0',
    realizedLTProfit='0', realizedLTLoss='0', totalRealizedPnl='0')
for row in report.findall('.//CashReportCurrency'):
    row.set('startingCash', {'USD': '94', 'CAD': '8', 'BASE_SUMMARY': '99.6'}[row.get('currency')])
first, parent = report.find('.//OpenPosition'), report.find('.//OpenPositions')
lots = [('500', '50000', '40000', '10000', '20240101'), ('400', '40000', '44000', '-4000', '20250301')]
for index, (quantity, value, basis, gain, opened) in enumerate(lots):
    row = first if index == 0 else ET.SubElement(parent, 'OpenPosition', dict(first.attrib))
    for key, text in dict(position=quantity, markPrice='100', positionValue=value, costBasisMoney=basis,
                          fifoPnlUnrealized=gain, openDateTime=opened, holdingPeriodDateTime=opened,
                          conid='1001', description='INVENTED TOTAL MARKET ETF', subCategory='ETF',
                          listingExchange='ARCA', cusip='000000001', isin='US0000000018').items():
        row.set(key, text)
raw = inputs / 'invented-funds.xml'
ET.ElementTree(report).write(raw, encoding='utf-8')
positions = write_bundle(raw, inputs / 'report-funds').with_name('2026-10-02.positions.csv')
rate = dict(value=1.6, low=1.6, high=1.6, provenance='Invented demo amount')
(inputs / 'basis-funds.yaml').write_text(yaml.safe_dump(dict(as_of='2026-10-02',
    provenance='Invented native acquisition costs', lots_sha256=hashlib.sha256(positions.read_bytes()).hexdigest(),
    lots=[dict(row=i, symbol='VTI', cad_per_usd=rate) for i in range(len(lots))])))
"""


@pytest.fixture
def fund_world(tmp_path, monkeypatch):
    return build_fund_world(tmp_path, monkeypatch)


@pytest.fixture
def real_shaped_fund_world(tmp_path, monkeypatch):
    """The same household, with funds shaped like real provider files: 2% of each
    in reserves, and a benchmark row published without a weight."""
    return build_fund_world(tmp_path, monkeypatch, reserves=2, weightless=('VT',))


def build_fund_world(tmp_path, monkeypatch, **composition):
    """A household holding only funds, so the tax-aware objective can trim lots:
    VTI and its swap partner SCHB hold only Cedar, VXUS only Elm, VGSH is bonds."""
    import socket
    import subprocess

    def forbidden(*args, **kwargs):
        raise AssertionError('The rebalance workflow attempted a network connection')
    monkeypatch.setattr(socket.socket, 'connect', forbidden)
    monkeypatch.setenv('MERRILLFRONT_MODE', 'demo')
    inputs = tmp_path / 'inputs'
    shutil.copytree(Path(os.environ['MERRILLFRONT_PLAN']).parent, inputs)
    subprocess.run([os.environ['MERRILLFRONT_PYTHON'], '-c', FUND_REPORT, os.environ['MERRILLFRONT_APP_ROOT'],
                    str(inputs)], check=True, capture_output=True, text=True, timeout=60)
    plan = inputs / 'plan.yaml'
    text = plan.read_text()
    for old, new in (('lots_file: report/2026-10-02.positions.csv', 'lots_file: report-funds/2026-10-02.positions.csv'),
                     ('opening_basis_file: basis.yaml', 'opening_basis_file: basis-funds.yaml')):
        assert text.count(old) == 1
        text = text.replace(old, new)
    plan.write_text(text)
    monkeypatch.setenv('MERRILLFRONT_PLAN', str(plan))
    config = tmp_path / 'config'
    shutil.copytree(Path(os.environ['IBKR_TRANSITION_CONFIG']).parent, config)
    settings = yaml.safe_load((config / 'config.yaml').read_text())
    settings.update(default_allocation='target', allocations={'target': {'US': .8, 'Bonds': .2}},
                    eligible_funds=['VTI', 'SCHB', 'VXUS', 'VGSH'])
    settings['facts']['household_plan'] = str(plan)
    (config / 'config.yaml').write_text(yaml.safe_dump(settings))
    (config / 'symbol_mapping.yaml').write_text(yaml.safe_dump(
        {'VTI': {'US': 1}, 'SCHB': {'US': 1}, 'VXUS': {'US': 1}, 'VGSH': {'Bonds': 1}}))
    (config / 'equivalents.yaml').write_text(yaml.safe_dump({'equivalents': {'VTI': 'SCHB'}}))
    funds = {'VT': (50, 50), 'VTI': (100, 0), 'SCHB': (100, 0), 'VXUS': (0, 100)}
    data = composition_data(tmp_path / 'composition', funds=funds, **composition)
    (data / 'quotes.json').write_text(json.dumps({s: dict(price=p, as_of=DAY.isoformat()) for s, p in (
        ('VTI', '100'), ('SCHB', '100'), ('VXUS', '50'), ('VGSH', '50'))}))
    world = World(tmp_path, config, data)
    world.run('init', '--write')
    world.manifest(direct_securities=None)
    for symbol in funds:
        world.run('compositions', 'import', '--symbol', symbol, '--file', data / f'{symbol}.json', '--write')
    world.mandate()
    world.run('bundle', 'freeze', '--write')
    world.run('quotes', 'freeze', '--from', data / 'quotes.json', '--write')
    world.run('tax', 'confirm', '--confirmed-by', OWNER, '--write')
    return world


def test_tax_aware_objective_harvests_the_loss_lot_and_funds_every_sleeve(fund_world):
    world = fund_world
    world.run('policy', 'confirm', '--confirmed-by', OWNER, '--write')
    aware = world.run('propose', '--write')['proposal']
    assert world.status()[0]['complete']
    assert aware['objective'] == 'tax_aware' and search_passed(aware['solver_status'], aware['diagnostics']) and aware['within_band']
    sold = {s['lot_idx']: s for s in aware['sells']}
    # The whole loss lot goes first; only part of the gain lot is needed to reach the band.
    assert sold[1]['quantity'] == 400 and sold[1]['pnl'] == -4000
    assert 0 < sold[0]['quantity'] < 500
    assert aware['stats']['total_losses_harvested'] == 4000
    bought = {o['symbol']: o['shares'] for o in aware['orders']}
    assert bought.get('VXUS', 0) > 0 and bought.get('VGSH', 0) > 0  # the Elm gap and the bond sleeve
    assert aware['tax_scenarios']['ca']  # before-credit Canadian assessment travels with the proposal
    assert any(f['code'] == 'replay_matched' for f in world.run('check', 'proposal', '--replay')['findings'])
    world.run('policy', 'confirm', '--drift-band', '.02', '--confirmed-by', OWNER, '--write')
    outdated = world.run('check', 'proposal', code=1)
    assert outdated['findings'][0]['code'] == 'proposal_outdated' and 'objective' in outdated['findings'][0]['message']
    # A held fund's swap partner can be bought when a loss is harvested, so it needs a quote
    # (and a composition) even when it is not listed as an eligible purchase.
    settings = yaml.safe_load((world.config / 'config.yaml').read_text())
    settings['eligible_funds'].remove('SCHB')
    (world.config / 'config.yaml').write_text(yaml.safe_dump(settings))
    assert 'SCHB' in world.run('check', 'market')['evidence']['buy_candidates']
    assert 'SCHB' in world.run('check', 'compositions')['evidence']['required']


def test_archived_turnover_confirmation_requires_reconfirmation(world):
    from src.planner.rebalance.workspace import Workspace

    world.run('init', '--write')
    confirmation = world.run('policy', 'confirm', '--confirmed-by', OWNER)['confirmation']
    workspace = Workspace(world.workspace)
    assert workspace.current('policy') is None
    assert confirmation['objective'] == 'tax_aware'
    workspace.put('policy', confirmation)
    assert world.run('check', 'policy')['evidence']['confirmed']['objective'] == 'tax_aware'
    archived = workspace.put('policy', dict(confirmation, objective='minimum_turnover', drift_band='0.02'))
    path = workspace.record_path('policy', archived['content_sha256'])
    original = path.read_bytes()

    policy = world.run('check', 'policy', code=1)
    assert policy['status'] == 'needs_user'
    question, = policy['questions']
    assert question['id'] == 'policy_objective_unsupported'
    assert question['objective'] == 'minimum_turnover'
    assert question['drift_band'] == '0.02'
    assert question['command'] == 'portfolio rebalance policy confirm --confirmed-by NAME --write'
    assert 'No such option: --objective' in world.run('policy', 'confirm', '--objective', 'tax_aware',
                                                      '--confirmed-by', OWNER, code=2)
    refusal = json.loads(world.run('propose', '--write', code=2))
    assert 'retired minimum_turnover objective' in refusal['error'] and question['command'] in refusal['error']
    assert not refusal['written'] and workspace.current('policy') == archived

    updated = world.run('policy', 'confirm', '--drift-band', '.02', '--confirmed-by', OWNER, '--write')['confirmation']
    assert updated['objective'] == 'tax_aware' and updated['drift_band'] == archived['drift_band']
    assert updated['fingerprint'] == archived['fingerprint'] and path.read_bytes() == original
    assert world.run('check', 'policy')['evidence']['confirmed']['objective'] == 'tax_aware'


def test_real_shaped_funds_need_an_explicit_limit_and_every_ignored_share_is_logged(real_shaped_fund_world):
    world = real_shaped_fund_world
    world.run('policy', 'confirm', '--confirmed-by', OWNER, '--write')
    # Without a limit the reserves and the weightless benchmark row block, as they do today.
    strict = world.run('check', 'readiness', code=1)
    codes = {f['code'] for f in strict['findings'] if f['severity'] == 'blocker'}
    assert {'outside_published_stock_basis_usd', 'reported_nonstock_symbols', 'unweighted_stock_symbols'} <= codes
    # A limit below the funds' 2% changes nothing.
    world.mandate(**{'max-ignored-fund-weight': '.01'})
    assert world.run('check', 'readiness', code=1)['status'] == 'blocked'
    # Within the owner's limit the funds are compared stock-for-stock, and each one is named.
    world.mandate(**{'max-ignored-fund-weight': '.03', 'max-unidentified': '.1'})
    ready = world.run('check', 'readiness')
    assert 'unmatched $0 of $' in ready['summary']
    logged = {(f['scope'], f['evidence']['fund']): f['evidence'] for f in ready['findings']
              if f['code'] == 'fund_normalized'}
    assert float(logged['actual', 'VTI']['ignored_weight']) == pytest.approx(0.02)
    assert float(logged['actual', 'VTI']['ignored_usd']) == pytest.approx(1800)  # 2% of the 90,000 held
    assert logged['target', 'VT']['unweighted_stock_rows'] == '1'
    assert ready['evidence']['coverage_usd']['actual']['outside_published_stock_basis_usd'] == '0'
    proposal = world.run('propose', '--write')['proposal']
    assert search_passed(proposal['solver_status'], proposal['diagnostics']) and proposal['within_band']
    assert 'VTI' in proposal['exposure']['normalized_funds_after']['actual']
    # With a budget, drift is reported as intervals; only the widest are kept in the record.
    bounds = proposal['exposure']['uncertainty']
    assert bounds['strict_improvement_certified'] is not None and 'company_drift_intervals_usd' not in bounds
    assert set(bounds['largest_company_drift_intervals_usd']) <= set(
        proposal['exposure']['largest_company_drift_after_usd'])
    payload, goals = world.status()
    assert payload['complete'] and 'unmatched ≤0.1 · ignored ≤0.03' in goals['mandate']['summary']
    kept = [f for f in world.run('check', 'proposal')['findings'] if f['code'] == 'fund_normalized']
    assert kept and all(f['severity'] == 'caution' for f in kept)  # still visible on the saved proposal


def test_identifier_matching_needs_no_registry_and_says_what_it_does_not_establish(world):
    proposal = world.reach_proposal(manifest=dict(security_master=None),
                                    **{'identity-basis': 'identifiers_only_v1'})
    assert search_passed(proposal['solver_status'], proposal['diagnostics']) and proposal['inputs']['security_master'] is None
    identity = world.run('check', 'identity')
    assert identity['evidence']['identity_basis'] == 'identifiers_only_v1'
    assert [f['code'] for f in identity['findings']] == ['issuer_relationship_unverified']
    assert world.status()[0]['complete']
    # A directly held company with no identifier cannot be matched at all.
    (world.data / 'direct.json').write_text(json.dumps([dict(ticker='EXAMPLE', name='Invented Cedar')]))
    blocked = world.run('check', 'identity', code=1)
    assert blocked['findings'][0]['code'] == 'direct_identifier_missing'
    # The registry basis still demands a registry.
    world.mandate()
    assert world.run('check', 'identity', code=1)['findings'][0]['code'] == 'issuer_registry_missing'


def test_direct_securities_file_comes_from_the_reports_own_identifiers(fund_world):
    from src.planner.rebalance.actions import direct_rows_from_report
    positions = [dict(symbol='ACME', description='ACME CORP', cusip='004930202', isin='US0049302021',
                      subCategory='COMMON', issuerCountryCode='US'),
                 dict(symbol='VTI', description='A FUND', cusip='922908769', isin='', subCategory='ETF'),
                 dict(symbol='FUNDX', description='REGISTERED FUND', cusip='', isin='', subCategory='COMMON'),
                 dict(symbol='SOLD', description='NOT HELD', cusip='111111111', isin='', subCategory='COMMON')]
    rows = direct_rows_from_report(positions, held={'ACME', 'VTI', 'FUNDX'}, registered={'FUNDX'})
    assert rows == [dict(ticker='ACME', name='ACME CORP', cusip='004930202', isin='US0049302021', country='US')]
    # End to end on a fund-only report: nothing is held directly, and the manifest is pointed at the file.
    preview = fund_world.run('direct', 'generate')
    assert preview == dict(written=False, securities=[], without_cusip=[], path=preview['path'])
    assert not Path(preview['path']).exists()
    fund_world.run('direct', 'generate', '--write')
    assert json.loads(Path(preview['path']).read_text()) == []
    assert json.loads((fund_world.workspace / 'rebalance.json').read_text())['composition'][
        'direct_securities'] == preview['path']


def test_fresh_start_reports_every_goal_without_guessing(world):
    assert 'not a rebalance workspace' in json.loads(world.run('status', code=2))['error']  # a clear refusal
    world.run('init', '--write')
    assert (world.workspace / 'AGENTS.md').read_text().strip() and (world.workspace / 'CLAUDE.md').exists()
    payload, goals = world.status(code=1)
    assert not payload['complete'] and payload['assessed'] == len(IN_SCOPE)
    assert goals['portfolio']['status'] == 'satisfied' and goals['portfolio']['expires_on'] == '2026-10-04'
    assert goals['compositions']['findings'][0]['code'] == 'composition_store_unavailable'
    assert {goals[g]['status'] for g in ('mandate', 'tax', 'policy')} == {'needs_user'}
    assert goals['market']['findings'][-1]['code'] == 'quotes_not_frozen'
    assert {goals[g]['status'] for g in ('bundle', 'identity', 'readiness', 'proposal')} == {'waiting'}
    assert set(goals['readiness']['waiting_on']) == {'compositions', 'bundle', 'identity', 'mandate', 'tax',
                                                     'market', 'policy'}
    # External goals are listed, never passed.
    assert {goals[g]['status'] for g in ('recommendation', 'review')} == {'unassessed'}
    assert {s['actor'] for s in payload['next_actions']} == {'user', 'agent'}
    assert all(g['evaluated_on'] == DAY.isoformat() for g in goals.values())


def test_full_path_reaches_a_replayable_proposal(world):
    proposal = world.reach_proposal()
    payload, goals = world.status()
    assert payload['complete'] and payload['met'] == len(IN_SCOPE) and not payload['next_actions']
    assert search_passed(proposal['solver_status'], proposal['diagnostics']) and proposal['within_band']
    assert [s['symbol'] for s in proposal['sells']] == ['EXAMPLE']
    assert {o['symbol'] for o in proposal['orders']} == {'VTI', 'VGSH'}
    assert all(isinstance(o['shares'], int) for o in proposal['orders'])
    # No stock in this invented book waits for the long-term rate.
    assert proposal['deferred_consolidations'] == []
    # Bound to the exact inputs and to this evaluation date only.
    assert goals['proposal']['evidence']['inputs']['as_of'] == DAY.isoformat()
    assert goals['proposal']['expires_on'] == DAY.isoformat()
    assert goals['readiness']['expires_on'] == '2026-10-04'
    replay = world.run('check', 'proposal', '--replay')
    assert any(f['code'] == 'replay_matched' for f in replay['findings'])
    # Goals answer to their diagram number, and --json may follow the command.
    assert world.run('check', '11')['fingerprint'] == replay['fingerprint']
    trailing = CliRunner().invoke(main, ['--config-dir', str(world.config), 'rebalance', '--workspace',
                                         str(world.workspace), '--as-of', DAY.isoformat(), 'check', 'mandate', '--json'])
    assert json.loads(trailing.stdout)['status'] == 'satisfied'
    assert Path(proposal['directory']).name == f'{DAY}-{proposal["run_id"]}'
    configuration = json.loads((Path(proposal['directory']) / 'configuration.json').read_text())
    assert configuration['policy_confirmation']['objective'] == proposal['objective']
    assert proposal['software']['finplan'] == proposal['inputs']['engine']
    assert proposal['software']['broker_planner'] and proposal['software']['finplan_tax']
    assert proposal['stats']['company_risk_cost_after_usd'] >= 0
    # A proposal is never order authority: the existing export gates are carried, not waived.
    assert not any('Optimize' in b for b in proposal['export_blockers'])
    assert any('hypothetical' in b for b in proposal['export_blockers'])
    assert 'tax_completeness' in goals['proposal']['unassessed']
    # The saved policy packet is the same one the existing configured-policy loader accepts.
    directory = Path(proposal['directory'])
    assert {p.name for p in directory.iterdir()} == {'proposal.json', 'review.json', 'readiness.json',
                                                     'composition-policy.json', 'configuration.json', 'execution.json'}
    from dataclasses import replace
    from src.planner import clock
    from src.planner.config import load_config
    from src.planner.optimizer.composition import configured_policy
    with clock.freeze(DAY):
        cfg = replace(load_config(world.config / 'config.yaml'),
                      composition_policy_path=directory / 'composition-policy.json')
        policy = configured_policy(cfg)
    assert policy.target_fund == 'VT' and policy.max_company_drift_weight == '0.05'
    assert policy.bundle['content_sha256'] == goals['bundle']['fingerprint']


def test_saved_rebalance_restores_exact_review_and_refuses_changed_artifact(world, monkeypatch):
    from src.planner import clock
    from src.planner.rebalance.context import Context
    from src.planner.rebalance.workspace import Workspace
    from src.planner.rebalance.selected import selected_orders
    from src.planner.plan_review import review_plan

    world.reach_proposal()
    with clock.freeze(DAY):
        ctx = Context(Workspace(world.workspace), world.config, DAY)
        plan, orders = selected_orders(world.workspace, world.config, ctx.portfolio, ctx.target[1])
        assert review_plan(plan, ctx.portfolio, orders)['plan_id'] == ctx.proposal['plan_id']
        monkeypatch.setenv('IBKR_REBALANCE_WORKSPACE', str(world.workspace))
        runner = CliRunner()
        config = ['--config-dir', str(world.config)]
        preview = runner.invoke(main, [*config, '--json', 'plan'])
        assert preview.exit_code == 0, preview.exception
        assert json.loads(preview.output)['review']['plan_id'] == ctx.proposal['plan_id']
        output = world.workspace / 'unreviewed.csv'
        refused = runner.invoke(main, [*config, 'export', '--plan-id', 'old', '--output', str(output)])
        assert refused.exit_code == 1 and '--plan-id' in refused.output
        assert not output.with_suffix('.zip').exists() and not output.with_suffix('.review.json').exists()
        saved = Path(ctx.proposal['directory']) / 'execution.json'
        value = json.loads(saved.read_text())
        value['orders'][0]['shares'] += 1
        saved.write_text(json.dumps(value))
        with pytest.raises(ValueError, match='evidence changed'):
            selected_orders(world.workspace, world.config, ctx.portfolio, ctx.target[1])


def test_text_diagram_shows_progress_and_who_acts_next(world):
    world.run('init', '--write')
    result = CliRunner().invoke(main, ['--config-dir', str(world.config), 'rebalance', '--workspace',
                                       str(world.workspace), '--as-of', DAY.isoformat(), 'status'])
    assert result.exit_code == 1
    text = result.output
    assert 'Rebalance as of 2026-10-02' in text and '1 of 10 met' in text
    assert '✔  1 Portfolio' in text and '?  5 Target / mandate' in text and '· 10 Readiness' in text
    assert 'Next   you:' in text and 'agent: (7) portfolio rebalance quotes freeze --write' in text
    assert all(len(line) <= 100 for line in text.splitlines())


def test_returning_later_keeps_confirmations_and_flags_what_lapsed(world):
    first = world.reach_proposal()
    later = date(2026, 10, 6)
    payload, goals = world.status(as_of=later, code=1)
    assert [f['code'] for f in goals['portfolio']['findings']] == ['report_stale']
    assert {f['code'] for f in goals['market']['findings']} == {'quote_stale'}
    assert {goals[g]['status'] for g in ('compositions', 'bundle', 'identity', 'mandate', 'tax', 'policy')} == {'satisfied'}
    assert goals['readiness']['status'] == goals['proposal']['status'] == 'waiting'
    assert [s['actor'] for s in payload['next_actions']][:1] == ['user']
    # Composition evidence lapses on its own clock; nothing is silently carried forward.
    _, expired = world.status(as_of=date(2026, 10, 12), code=1)
    assert expired['compositions']['status'] == 'blocked' and expired['bundle']['status'] == 'waiting'
    # Looking again on the original date still finds the untouched earlier proposal.
    _, again = world.status()
    assert again['proposal']['fingerprint'] == first['content_sha256']


def test_changed_inputs_reopen_exactly_the_goals_they_affect(world):
    world.reach_proposal()
    world.mandate(**{'max-company-drift': '.06'})
    _, goals = world.status(code=1)
    assert goals['proposal']['findings'][0]['code'] == 'proposal_outdated'
    assert 'mandate' in goals['proposal']['findings'][0]['message']
    assert goals['policy']['status'] == goals['tax']['status'] == 'satisfied'
    # An edited trading policy or tax profile must be reviewed with the owner again.
    settings = yaml.safe_load((world.config / 'config.yaml').read_text())
    settings['min_cash_reserve'] = 75
    (world.config / 'config.yaml').write_text(yaml.safe_dump(settings))
    changed = world.run('tax', 'set', '--niit-threshold', '250000', '--write')
    assert changed['written'] and changed['changed']['niit_threshold'] == dict(before=None, after=250000)
    _, goals = world.status(code=1)
    assert goals['policy']['questions'][0]['id'] == 'policy_changed'
    assert goals['tax']['questions'][0]['id'] == 'tax_configuration_changed'
    assert goals['tax']['evidence']['configuration']['niit_threshold'] == '250000'
    assert goals['readiness']['status'] == 'waiting'


def test_dry_runs_write_nothing_and_bad_values_are_refused(world):
    world.run('init', '--write')
    world.manifest()
    before = sorted(p.name for p in world.workspace.iterdir())
    basis = ('--target-basis', 'published_stock_only_v1', '--identity-basis', 'security_master_v1')
    preview = world.run('mandate', 'confirm', '--target-fund', 'VT', *basis, '--equity', '.8', '--bond', '.2',
                        '--reit', '0', '--cash', '0', '--max-company-drift', '.05', '--confirmed-by', OWNER)
    assert not preview['written'] and preview['mandate']['max_unidentified_weight'] is None
    assert not world.run('tax', 'set', '--niit-threshold', '250000')['written']
    assert 'niit_threshold' not in yaml.safe_load((world.config / 'tax_profile.yaml').read_text())
    assert not world.run('quotes', 'freeze')['written']
    assert sorted(p.name for p in world.workspace.iterdir()) == before
    refused = world.run('mandate', 'confirm', '--target-fund', 'VT', *basis, '--equity', '.8', '--bond', '.3',
                        '--reit', '0', '--cash', '0', '--max-company-drift', '.05', '--confirmed-by', OWNER, code=2)
    assert 'sum to exactly 1' in json.loads(refused)['error']  # a refusal is still parseable in JSON mode
    # The target basis is the owner's choice too: it has no default.
    # The target basis and the identity basis are owner choices too: neither has a default.
    common = ('mandate', 'confirm', '--target-fund', 'VT', '--equity', '.8', '--bond', '.2', '--reit', '0',
              '--cash', '0', '--max-company-drift', '.05', '--confirmed-by', OWNER)
    assert "Missing option '--target-basis'" in world.run(*common, *basis[2:], code=2)
    assert "Missing option '--identity-basis'" in world.run(*common, *basis[:2], code=2)
    assert '877A' in world.run('tax', 'set', '--us-877a-exclusion', '100', code=2)
    stale = world.root / 'quotes.json'
    stale.write_text(json.dumps({'VTI': {'price': '100', 'as_of': '2026-09-01'}, 'VGSH': ['50', '2026-10-02']}))
    assert 'VTI: quote dated 2026-09-01' in world.run('quotes', 'freeze', '--from', stale, code=2)
    assert 'private runtime' in world.run('compositions', 'refresh', '--write', code=2)
    assert 'Not ready to propose' in world.run('propose', code=2)
    # Explicit quotes from a file are accepted in either supported shape.
    stale.write_text(json.dumps({'VTI': {'price': '100', 'as_of': '2026-10-01'}, 'VGSH': ['50', '2026-10-02']}))
    frozen = world.run('quotes', 'freeze', '--from', stale, '--write')['quotes']
    assert frozen['quotes']['VTI'] == dict(price='100', as_of='2026-10-01') and frozen['source'] == 'file:quotes.json'
    assert world.run('check', 'market')['expires_on'] == '2026-10-03'


def test_missing_benchmark_and_identity_evidence_block_with_a_next_action(world, tmp_path):
    world.run('init', '--write')
    world.manifest(direct_securities=None)
    for symbol in ('VT', 'VTI'):
        world.run('compositions', 'import', '--symbol', symbol, '--file', world.data / f'{symbol}.json', '--write')
    world.mandate(**{'target-fund': 'VXUS'})
    unregistered = world.run('check', 'compositions', code=1)
    # EXAMPLE is held but is neither a registered fund nor an identified company; VXUS has no source.
    blockers = [f for f in unregistered['findings'] if f['severity'] == 'blocker']
    assert [(f['code'], f['scope']) for f in blockers] == [
        ('exposure_source_missing', 'security:EXAMPLE'), ('source_unregistered', 'fund:VXUS')]
    assert all(f['next_action']['actor'] == 'agent' for f in blockers)
    assert 'not ready to freeze' in world.run('bundle', 'freeze', '--write', code=2)
    assert world.run('check', 'identity', code=1)['status'] == 'waiting'
    # A holding with no usable source can only be accepted explicitly, under a budget, never the benchmark.
    assert 'unidentified-stock budget' in world.run(
        'mandate', 'confirm', '--target-fund', 'VT', '--target-basis', 'published_stock_only_v1',
        '--identity-basis', 'security_master_v1', '--equity', '.8', '--bond', '.2', '--reit', '0', '--cash', '0',
        '--max-company-drift', '.05', '--accept-unsourced', 'EXAMPLE', '--confirmed-by', OWNER, code=2)
    assert 'benchmark itself' in world.run(
        'mandate', 'confirm', '--target-fund', 'VT', '--target-basis', 'published_stock_only_v1',
        '--identity-basis', 'security_master_v1', '--equity', '.8', '--bond', '.2', '--reit', '0', '--cash', '0',
        '--max-company-drift', '.05', '--max-unidentified', '.5', '--accept-unsourced', 'VT',
        '--confirmed-by', OWNER, code=2)
    accepted = world.mandate(**{'max-unidentified': '.5'}, **{'accept-unsourced': 'EXAMPLE'})
    assert accepted['mandate']['unsourced_as_unidentified'] == ['EXAMPLE']
    compositions = world.run('check', 'compositions')
    assert [(f['code'], f['scope']) for f in compositions['findings']] == [('unsourced_accepted', 'fund:EXAMPLE')]
    assert 'EXAMPLE' not in compositions['evidence']['required']
    # A fund row whose identifier no longer matches dated evidence is an explicit exception.
    other = World(tmp_path / 'other', world.config, composition_data(tmp_path / 'changed', changed_identifier=True))
    other.workspace.parent.mkdir()
    other.run('init', '--write')
    other.manifest()
    for symbol in ('VT', 'VTI'):
        other.run('compositions', 'import', '--symbol', symbol, '--file', other.data / f'{symbol}.json', '--write')
    other.mandate()
    other.run('bundle', 'freeze', '--write')
    unresolved = other.run('check', 'identity', code=1)
    assert unresolved['findings'][0]['code'] == 'identity_unresolved' and unresolved['findings'][0]['severity'] == 'blocker'
    # With an explicit budget the gap is a caution here; native readiness still decides.
    other.mandate(**{'max-unidentified': '.6'})
    assert other.run('check', 'identity')['findings'][0]['severity'] == 'caution'


def test_records_are_immutable_and_tampering_is_detected(world):
    world.reach_proposal()
    pointer = json.loads((world.workspace / 'current.json').read_text())
    path = world.workspace / 'records' / 'mandate' / (pointer['mandate'] + '.json')
    world.mandate(**{'max-company-drift': '.06'})
    assert path.exists() and len(list(path.parent.iterdir())) == 2  # the earlier record is kept
    current = world.workspace / 'records' / 'mandate' / (json.loads(
        (world.workspace / 'current.json').read_text())['mandate'] + '.json')
    record = json.loads(current.read_text())
    record['max_company_drift_weight'] = '0.5'
    current.write_text(json.dumps(record))
    checked = world.run('check', 'mandate', code=1)
    assert checked['findings'][0]['code'] == 'check_failed' and 'changed after it was written' in checked['findings'][0]['message']


def test_sleeves_must_agree_with_the_lot_optimizers_asset_class_target(world):
    world.reach_proposal()
    agreed = world.run('check', 'mandate')
    assert agreed['findings'][-1]['code'] == 'sleeves_match_asset_class_target'
    # The owner says 20% cash, but config.yaml's target still says 20% bonds.
    world.mandate(bond='0', cash='.2')
    checked = world.run('check', 'mandate', code=1)
    blocker = checked['findings'][-1]
    assert blocker['code'] == 'sleeves_differ_from_asset_class_target' and blocker['next_action']['actor'] == 'user'
    assert 'bond' in blocker['message'] and 'cash' in blocker['message']
    assert world.run('check', 'readiness', code=1)['status'] == 'waiting'


def test_other_account_holdings_are_explicit_policy_inputs(world):
    world.reach_proposal()
    manifest = json.loads((world.workspace / 'rebalance.json').read_text())
    manifest['additional_holdings'] = [dict(symbol='VTI', asset_class='Equity', value_usd='1000')]
    (world.workspace / 'rebalance.json').write_text(json.dumps(manifest))
    _, goals = world.status(code=1)
    assert goals['policy']['questions'][0]['id'] == 'policy_changed'
    assert goals['policy']['evidence']['configuration']['additional_holdings'] == manifest['additional_holdings']
    manifest['additional_holdings'] = [dict(symbol='USD', asset_class='Money', value_usd='8000')]
    (world.workspace / 'rebalance.json').write_text(json.dumps(manifest))
    assert 'Equity, Reit, Bond or Cash' in world.run('status', code=2)


def test_existing_report_import_is_a_validated_dry_run(world):
    world.run('init', '--write')
    report = Path(os.environ['MERRILLFRONT_PLAN']).parent / 'invented-report.xml'
    result = world.run('portfolio', 'import', report)
    assert not result['written'] and result['report']['status'] == 'already_active'

def test_comparison_keeps_reference_selected(fund_world):
    world = fund_world
    world.run('policy', 'confirm', '--confirmed-by', OWNER, '--write')
    reference = world.run('propose', '--write')['proposal']
    pointer = (world.workspace / 'current.json').read_bytes()
    result = world.run('compare', '--variant', 'stock-trims', '--write')
    assert result['within_band'] and result['turnover_usd'] > 0
    assert result['change']['turnover_usd'] == pytest.approx(result['turnover_usd'] - result['reference']['turnover_usd'])
    assert (world.workspace / 'current.json').read_bytes() == pointer
    saved = json.loads((Path(result['directory']) / 'proposal.json').read_text())
    assert saved['comparison']['reference_sha256'] == reference['content_sha256']
    assert saved['construction']['experiment_stock_trims']
