from copy import deepcopy
import json
from pathlib import Path

import pytest

from . import joint, native_jobs, native_market
from .test_joint import fixture as joint_fixture, reseal
from .test_native_jobs import policy_export


def fixture(tmp_path):
    sources = {}
    for name in ('manifest', 'quotes', 'yields'):
        path = (tmp_path/f'{name}.json').resolve()
        path.write_text(json.dumps(dict(synthetic=name)))
        sources[name] = dict(path=str(path), sha256=native_market.sha(path))
    return dict(kind='dated_market_inputs_v1', manifest=sources.pop('manifest'), sources=sources,
        deck=dict(kind='dated_shared_market_deck_v1', base=dict(housing_calendar=True, equity='cap_weight', safe_asset='nominal_bill'),
                  observations_sha256='d'*64, months=120, start='2000-01', end='2009-12', tax_character_validated=False),
        accounts=dict(broker=dict(kind='bond_fund', fund='TEST', income='ordinary_dividend_us')),
        block_size=12, calibration_validated=False, recommendation_authority=False)


def proxy_fixture(tmp_path):
    receipt = fixture(tmp_path)
    receipt['deck']['funds'] = [dict(return_column='FUND_AOA_RETURN', cash_columns=[],
        history_kind='reinvested_monthly_proxy_prefix')]
    receipt['sources']['AOA'] = receipt['sources']['quotes']
    receipt['sources']['AOA/prefix/global'] = receipt['sources']['yields']
    receipt['fund_proxies'] = dict(AOA=dict(kind='monthly_constant_weight_prefix',
        observed_from='2008-12', proxy_months=107,
        component_weights={'AOA/prefix/global':1.0}, additional_costs='not_applied',
        calibration_validated=False))
    return receipt


def test_prefix_keeps_all_source_dependencies_without_calibration_authority(tmp_path):
    receipt = proxy_fixture(tmp_path)
    original = deepcopy(receipt)
    assert native_market.validate(receipt, []) == original
    files = native_market.files(receipt)
    assert receipt['sources']['AOA/prefix/global']['path'] in files
    Path(receipt['sources']['AOA/prefix/global']['path']).write_text('changed component')
    with pytest.raises(ValueError, match='source changed'):
        native_market.files(receipt)


def test_prefix_scope_survives_windows_entirely_before_or_after_observed_inception(tmp_path):
    receipt = proxy_fixture(tmp_path)
    receipt['deck'].update(start='2000-01', end='2000-12', months=12)
    receipt['fund_proxies']['AOA']['proxy_months'] = 12
    native_market.validate(receipt, [])
    receipt['deck'].update(start='2009-01', end='2009-12')
    receipt['fund_proxies']['AOA']['proxy_months'] = 0
    native_market.validate(receipt, [])


@pytest.mark.parametrize('change', ['absent','boundary','count','source','weight','authority','unbound','cash'])
def test_prefix_transport_cannot_hide_proxy_scope_or_sources(tmp_path, change):
    receipt = proxy_fixture(tmp_path)
    item = receipt['fund_proxies']['AOA']
    if change == 'absent': del receipt['fund_proxies']
    elif change == 'boundary': item['observed_from'] = '2009-01'
    elif change == 'count': item['proxy_months'] = 120
    elif change == 'source': del receipt['sources']['AOA/prefix/global']
    elif change == 'weight': item['component_weights']['AOA/prefix/global'] = .8
    elif change == 'authority': item['calibration_validated'] = True
    elif change == 'unbound': receipt['deck']['funds'] = []
    elif change == 'cash': item['cash_distributions'] = 'assume_zero'
    with pytest.raises(ValueError, match='proxy declaration'):
        native_market.validate(receipt, [])


def income_prefix_fixture(tmp_path):
    receipt = proxy_fixture(tmp_path)
    receipt['deck']['funds'].append(dict(return_column='FUND_VGSH_RETURN',
        cash_columns=['FUND_VGSH_DISTRIBUTION','FUND_VGSH_CAPITAL_GAIN_DISTRIBUTION'],
        history_kind='observed_fund_with_treasury_income_prefix'))
    receipt['sources']['VGSH'] = receipt['sources']['quotes']
    receipt['sources']['VGSH/prefix/treasury'] = receipt['sources']['yields']
    receipt['fund_proxies']['VGSH'] = dict(kind='treasury_income_prefix',
        observed_from='2008-12', proxy_months=107, source='VGSH/prefix/treasury',
        spec=dict(min_months=12,max_months=36,annual_fee=0.), original_term_months=None,
        prefix_capital_distributions='no_capital_distributions_modeled',
        observed_cash_timing='ex_date_reinvestment_not_payment_date_tax_ledger',
        calibration_validated=False)
    return receipt


def test_income_prefix_survives_policy_transport_with_existing_reinvested_prefix(tmp_path):
    receipt = income_prefix_fixture(tmp_path)
    original = deepcopy(receipt)
    assert native_market.exported(export(receipt)) == original
    files = native_market.files(receipt)
    assert receipt['sources']['VGSH/prefix/treasury']['path'] in files
    assert receipt == original
    Path(receipt['sources']['VGSH']['path']).write_text('changed observed cash')
    with pytest.raises(ValueError, match='source changed'):
        native_market.files(receipt)


@pytest.mark.parametrize('change', ['absent','boundary','source','kind','cash','timing','spec','authority'])
def test_income_prefix_cannot_lose_observed_or_unmodeled_cash_scope(tmp_path, change):
    receipt = income_prefix_fixture(tmp_path)
    item = receipt['fund_proxies']['VGSH']
    if change == 'absent': del receipt['fund_proxies']['VGSH']
    elif change == 'boundary': item['observed_from'] = '2009-01'
    elif change == 'source': del receipt['sources']['VGSH/prefix/treasury']
    elif change == 'kind': item['kind'] = 'monthly_constant_weight_prefix'
    elif change == 'cash': item['prefix_capital_distributions'] = 'verified_zero'
    elif change == 'timing': item['observed_cash_timing'] = 'paid_cash'
    elif change == 'spec': item['spec'] = {}
    elif change == 'authority': item['calibration_validated'] = True
    with pytest.raises(ValueError, match='proxy declaration'):
        native_market.validate(receipt, [])


def export(receipt):
    value = policy_export()
    value['market_inputs'] = deepcopy(receipt)
    for policy in value['policies']:
        policy['params']['dated_market_forecast'] = {k:receipt['deck'][k] for k in ('base', 'observations_sha256')}
    return value


def settings(receipt):
    return dict(market_inputs=receipt['manifest']['path'], sequencer='proportional',
                lifecycle_template=None, security_risk=None, tail_alpha=.1)


def test_context_inspection_uses_native_source_receipt_without_worlds(tmp_path, monkeypatch):
    from types import SimpleNamespace
    receipt = fixture(tmp_path)
    binary = tmp_path/'finplan'; binary.write_text('synthetic engine')
    calls = []
    def invoke(args, **kwargs):
        calls.append(args)
        return SimpleNamespace(returncode=0, stdout=json.dumps(receipt))
    monkeypatch.setattr(native_market.subprocess, 'run', invoke)
    assert native_market.inspect(binary, receipt['manifest']['path']) == receipt
    assert calls == [[str(binary), 'market-inputs', '--input', receipt['manifest']['path']]]
    # A price change cannot be hidden behind an unchanged native manifest.
    Path(receipt['sources']['quotes']['path']).write_text('changed raw source')
    with pytest.raises(ValueError, match='source changed'):
        native_market.inspect(binary, receipt['manifest']['path'])


def test_context_inspection_rejects_engine_or_manifest_replacement(tmp_path, monkeypatch):
    from types import SimpleNamespace
    receipt = fixture(tmp_path)
    binary = tmp_path/'finplan'; binary.write_text('synthetic engine')
    def invoke(args, **kwargs):
        binary.write_text('replaced engine')
        return SimpleNamespace(returncode=0, stdout=json.dumps(receipt))
    monkeypatch.setattr(native_market.subprocess, 'run', invoke)
    with pytest.raises(ValueError, match='changed its engine or manifest'):
        native_market.inspect(binary, receipt['manifest']['path'])
    receipt['manifest']['sha256']='f'*64
    with pytest.raises(ValueError, match='changed its engine or manifest'):
        native_market.inspect(binary, receipt['manifest']['path'])


def test_native_export_and_command_preserve_one_market_source(tmp_path):
    market = fixture(tmp_path)
    value = export(market)
    inputs = native_jobs.policy_inputs(value)
    assert inputs['market_inputs'] == market == inputs['jobs'][0]['market_inputs']
    command = native_jobs.command('engine', inputs['jobs'][0], tmp_path, settings(market), policy_only=True)
    assert command[command.index('--market_inputs')+1] == market['manifest']['path']
    assert '--market_deck' not in command and '--global_safe_asset' not in command
    with pytest.raises(ValueError, match='complete native market'):
        native_jobs.command('engine', inputs['jobs'][0], tmp_path,
                            dict(settings(market), market_deck='v7-historical'), policy_only=True)
    for mutate in [lambda e:e.pop('market_inputs'),
                   lambda e:e['market_inputs'].update(calibration_validated=True),
                   lambda e:e['market_inputs']['deck'].update(observations_sha256='e'*64),
                   lambda e:e['policies'][0]['params'].update(market_forecast=dict(other=True))]:
        changed = deepcopy(value); mutate(changed)
        with pytest.raises(ValueError): native_jobs.policy_inputs(changed)


def test_joint_handoff_cannot_mix_source_receipts_between_lives_or_roots(tmp_path):
    market = fixture(tmp_path)
    handoffs, request, roots = joint_fixture()
    for handoff in handoffs.values():
        for exported in handoff['exports']:
            exported['market_inputs'] = deepcopy(market)
            exported['policies'][0]['params']['dated_market_forecast'] = {k:market['deck'][k] for k in ('base', 'observations_sha256')}
        reseal(handoff)
    inputs = joint.bind(handoffs, request, roots, 'baseline')
    assert all(job['market_inputs'] == inputs['market_inputs'] == market for job in inputs['jobs'])
    handoffs['80']['exports'][0]['market_inputs']['sources']['quotes']['sha256'] = 'f'*64
    reseal(handoffs['80'])
    with pytest.raises(ValueError, match='one native market receipt'):
        joint.bind(handoffs, request, roots, 'baseline')


def test_source_mutation_revokes_bound_cache_without_a_manifest_edit(tmp_path, monkeypatch):
    market = fixture(tmp_path)
    inputs = native_jobs.policy_inputs(export(market))
    engine = tmp_path/'engine'; engine.write_text('synthetic engine')
    called = []
    def invoke(args, output):
        assert '--validate_only' in args
        called.append(args)
        receipt = dict(engine=dict(executable_sha256=native_market.sha(engine)),
                       decision=inputs['jobs'][0]['trial'], binding=dict(market_inputs=market))
        output.write_text(json.dumps(dict(provenance=receipt)))
    monkeypatch.setattr(native_jobs, 'invoke', invoke)
    monkeypatch.setattr(native_jobs.native_audit, 'policy_validation', lambda *args, **kwargs: None)
    directory = tmp_path/'run'
    bound = native_jobs.preflight(inputs, engine, settings(market), [991,992], directory,
                                 phase='synthetic', excluded_worlds=[])
    expected_files = native_market.files(market)
    assert all(bound['sources'][p] == h for p,h in expected_files.items())
    native_jobs.bound(directory)
    source = Path(market['sources']['quotes']['path'])
    before = source.read_text()
    source.write_text('changed raw quotes')
    with pytest.raises(ValueError, match='changed after binding'):
        native_jobs.bound(directory)
    with pytest.raises(ValueError, match='source changed'):
        native_jobs.preflight(inputs, engine, settings(market), [991,992], tmp_path/'later',
                             phase='synthetic', excluded_worlds=[])
    assert len(called) == 1 and not (tmp_path/'later').exists()
    source.write_text(before)
    # Resealing a binding after dropping the dependency cannot make it reusable.
    bound['sources'].pop(str(source))
    (directory/'binding.json').write_text(json.dumps(native_jobs.seal(bound)))
    with pytest.raises(ValueError, match='omitted a dated market source'):
        native_jobs.bound(directory)


def test_native_validation_must_return_the_entire_declared_receipt(tmp_path):
    market = fixture(tmp_path)
    job = native_jobs.policy_inputs(export(market))['jobs'][0]
    row = dict(provenance=dict(binding=dict(market_inputs=market)))
    native_market.validation([row], job)
    for wrong in (None, dict(market, block_size=24), dict(market, accounts={})):
        with pytest.raises(ValueError, match='Native admission differs'):
            native_market.validation([dict(provenance=dict(binding=dict(market_inputs=wrong)))], job)


def test_strict_bond_coverage_survives_handoff_and_cannot_be_dropped_at_admission(tmp_path):
    market = dict(fixture(tmp_path), bond_coverage='require_named')
    inputs = native_jobs.policy_inputs(export(market))
    job = inputs['jobs'][0]
    assert inputs['market_inputs']['bond_coverage'] == job['market_inputs']['bond_coverage'] == 'require_named'
    native_market.validation([dict(provenance=dict(binding=dict(market_inputs=market)))], job)
    for coverage in (None, 'allow_base_fallback'):
        changed = deepcopy(market)
        if coverage is None:
            changed.pop('bond_coverage')
        else:
            changed['bond_coverage'] = coverage
        with pytest.raises(ValueError, match='Native admission differs'):
            native_market.validation([dict(provenance=dict(binding=dict(market_inputs=changed)))], job)
    for invalid in (None, True, 'assume_complete'):
        with pytest.raises(ValueError, match='Unsupported native dated market receipt'):
            native_jobs.policy_inputs(export(dict(market, bond_coverage=invalid)))


def test_check_refuses_different_market_receipts_before_cache_or_compute(tmp_path, monkeypatch):
    from tools.runs import native_check
    market = fixture(tmp_path)
    exports = {mode:export(market) for mode in native_check.MODES}
    for mode,value in exports.items():
        value['policies'][0]['params']['spending'] = mode
    exports['tpaw']['market_inputs']['block_size'] = 24
    def forbidden(*args, **kwargs): raise AssertionError('No cache or MC request should happen')
    monkeypatch.setattr(native_check.native_policy_cache, 'evaluate', forbidden)
    with pytest.raises(ValueError, match='differ beyond'):
        native_check.evaluate(exports, {}, 'unused', dict(settings=settings(market), worlds=[991,992],
            phase='synthetic', excluded_worlds=[]), tmp_path/'cache', context_id='c', chain=[])


def test_current_publication_requires_every_declared_raw_source(tmp_path, monkeypatch):
    from . import recommendation
    from .test_recommendation import prepared
    context,saved,_,_,_,record = prepared(tmp_path, monkeypatch)
    market = fixture(tmp_path)
    record['market_inputs'] = market
    record['native_policies']['a']['dated_market_forecast'] = {k:market['deck'][k] for k in ('base', 'observations_sha256')}
    record['accounted_references']['a']['receipt']['inputs']['policy'] = deepcopy(record['native_policies']['a'])
    def retain(value):
        value = native_jobs.seal(value)
        directory = tmp_path/'recommendations'; directory.mkdir(exist_ok=True)
        (directory/f"{value['content_sha256']}.json").write_text(json.dumps(value))
        (tmp_path/'recommendation.json').write_text(json.dumps(dict(receipt=f"{value['content_sha256']}.json")))
    retain(record)
    assert recommendation.current('plan', context, saved) is None
    record['source_files'].update(native_market.files(market))
    retain(record)
    assert recommendation.current('plan', context, saved) is not None
    Path(market['sources']['quotes']['path']).write_text('changed source')
    assert recommendation.current('plan', context, saved) is None


def test_dated_identity_does_not_certify_fund_calibration(tmp_path):
    from . import recommendation
    market = fixture(tmp_path)
    folder = tmp_path/'life'; folder.mkdir()
    row = dict(provenance=dict(binding=dict(market_inputs=market,
        investment_accounting=dict(tax_reference_validated=True, limitations=[]))))
    (folder/'validation.jsonl').write_text(json.dumps(row))
    blockers = recommendation.accounting_blockers({1.: (tmp_path, dict(jobs=[dict(folder='life')]), {}, {})})
    assert any('fund calibration' in blocker for blocker in blockers)


def test_selected_life_export_adopts_one_shared_configured_market_then_pins_it(tmp_path, monkeypatch):
    from . import allocation
    from .test_allocation import fixture as allocation_fixture, declared_policy
    study,_ = allocation_fixture()
    study.update(relative_risk_aversion=allocation.tpaw_preview.risk_aversion(), bundle_sha256='prepared')
    monkeypatch.setattr(allocation, 'load_policy_inputs', lambda _:study)
    market = fixture(tmp_path)
    calls = []
    def native_export(plan, context, request):
        calls.append(request)
        value = export(market)
        value['bundle_sha256'] = 'prepared'
        value['policies'][0]['life'] = request['selected'][0]
        return value
    monkeypatch.setattr(allocation, 'run_preview', native_export)
    handoff = allocation.declared_native_policy('plan', dict(id='context'), declared_policy(study, ['a','b'], '80'))
    assert 'market_inputs' not in calls[0]  # First native export reads the shared configuration.
    assert calls[1]['market_inputs'] == market['manifest']['path']
    assert all(item['market_inputs'] == market for item in handoff['exports'])


def test_equity_proxy_keeps_its_source_and_dividend_assumption(tmp_path):
    market = fixture(tmp_path)
    market['sources']['equity_proxy'] = dict(market['sources']['quotes'], label='Synthetic all-world')
    market['deck']['equity_proxy'] = dict(label='Synthetic all-world',
        history_kind='nominal_usd_reinvested_monthly_total_return',
        dividend_assumption='retain_base_dividend_and_withholding_legs')
    native_market.validate(market, [])
    assert native_market.files(market)
    for change in ('source', 'declaration', 'assumption', 'label'):
        wrong = deepcopy(market)
        if change == 'source': del wrong['sources']['equity_proxy']
        elif change == 'declaration': del wrong['deck']['equity_proxy']
        elif change == 'assumption': wrong['deck']['equity_proxy']['dividend_assumption'] = 'known_exact'
        else: wrong['deck']['equity_proxy']['label'] = 'Other benchmark'
        with pytest.raises(ValueError, match='equity'):
            native_market.validate(wrong, [])
