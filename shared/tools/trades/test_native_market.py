from copy import deepcopy
import json
from pathlib import Path

import pytest

from . import native_market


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


def test_income_prefix_keeps_all_source_dependencies_with_existing_reinvested_prefix(tmp_path):
    receipt = income_prefix_fixture(tmp_path)
    original = deepcopy(receipt)
    assert native_market.validate(receipt, []) == original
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


def test_bond_coverage_accepts_only_declared_modes(tmp_path):
    market = fixture(tmp_path)
    for coverage in ('allow_base_fallback', 'require_named'):
        assert native_market.validate(dict(market, bond_coverage=coverage), [])['bond_coverage'] == coverage
    for invalid in (None, True, 'assume_complete'):
        with pytest.raises(ValueError, match='Unsupported native dated market receipt'):
            native_market.validate(dict(market, bond_coverage=invalid), [])
