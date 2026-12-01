"""Invented retained native-shaped packets and mocked transport only."""
from copy import deepcopy
from datetime import date
import json
from types import SimpleNamespace
from unittest.mock import patch

import pytest

from tools.comparison.contract import seal
from tools.trades.composition import paper, prepare, project
from tools.trades.composition_report import render
from tools.trades.test_composition import bundle


def projection(inputs):
    coverage = dict(mapped_company_usd='1000', unidentified_published_stock_usd='0',
        outside_published_stock_basis_usd='0', missing_source_usd='0', legacy_unclassified_usd='0',
        arithmetic_rounding_adjustment_usd='0', unweighted_stock_symbols=[],
        estimated_identity_symbols=[], legacy_unverified_symbols=[], reported_nonstock_symbols=[])
    row = dict(actual_usd='1000', target_usd='1000', drift_usd='0', drift_weight='0')
    return dict(schema_version=2, composition_id=inputs['request']['composition_id'],
        target_fund='VT', target_basis=inputs['request']['target_basis'], target_stock_denominator='1',
        portfolio_usd='1000', complete_published_stock_coverage=True, complete_coverage=True,
        actual_coverage=coverage, target_coverage=deepcopy(coverage), equity=row,
        bonds=dict(row, actual_usd='0', target_usd='0'), cash=dict(row, actual_usd='0', target_usd='0'),
        companies={'cusip-issuer:123456': row})


def setup(tmp_path):
    frozen = bundle(tmp_path / 'store')
    args = (frozen, [dict(symbol='VT', asset_class='Equity', value_usd='1000')], [],
            dict(equity='1', bond='0', cash='0', reit='0'))
    inputs = prepare(*args, today=date(2026, 10, 5), target_basis='published_stock_only_v1', identity_basis='provider_and_estimated_v1')
    packet = seal(dict(schema_version=1, kind='native_composition_projection', inputs=inputs,
        projection=projection(inputs), engine_id='a' * 64, recommendation_eligible=False))
    return args, inputs, packet


def test_report_labels_scope_and_coverage_without_recomputing(tmp_path):
    _, _, packet = setup(tmp_path)
    report = render(packet)
    assert 'No execution capability' in report
    assert 'NOT inferred cash' in report
    assert 'NOT economic look-through' in report
    assert 'unweighted_stock_symbols: none' in report
    assert 'published_stock_only_v1' in report
    assert packet['inputs']['request_id'] in report
    changed = deepcopy(packet)
    changed['projection']['actual_coverage']['unweighted_stock_symbols'] = ['VT']
    changed['projection']['complete_published_stock_coverage'] = False
    changed = seal(changed)
    assert 'actual unweighted_stock_symbols: VT' in render(changed)
    assert 'Complete published-stock coverage: False' in render(changed)


def test_report_detects_tampering_wrong_policy_and_malformed_shapes(tmp_path):
    _, _, packet = setup(tmp_path)
    changed = deepcopy(packet)
    changed['projection']['portfolio_usd'] = '123'
    with pytest.raises(ValueError):
        render(changed)
    changed = deepcopy(packet)
    changed['inputs']['request']['target_basis'] = 'published_fund'
    changed['inputs'] = seal(changed['inputs'])
    with pytest.raises(ValueError, match='inputs'):
        render(seal(changed))
    changed = deepcopy(packet)
    changed['projection']['target_basis'] = 'published_fund'
    with pytest.raises(ValueError, match='policy differ'):
        render(seal(changed))
    for malformed in (None, [], seal({})):
        with pytest.raises(ValueError):
            render(malformed)
    with pytest.raises(ValueError, match='limit'):
        render(packet, limit=0)


def test_report_labels_identity_policy_and_rejects_estimates_in_strict_book(tmp_path):
    _, _, packet = setup(tmp_path)
    packet['inputs']['identity_basis'] = 'identifiers_only_v1'
    packet['inputs'] = seal(packet['inputs'])
    assert 'Identity basis: identifiers_only_v1' in render(seal(packet))
    packet['inputs']['request']['book']['estimated_identity_symbols'] = ['VT']
    from tools.comparison.contract import digest
    packet['inputs']['request_id'] = digest(packet['inputs']['request'])
    packet['inputs'] = seal(packet['inputs'])
    with pytest.raises(ValueError, match='Identifier-only'):
        render(seal(packet))


def test_security_master_report_binds_registry_and_resolution(tmp_path):
    from tools.demo.security_identity import reference
    from tools.facts.security_master import create, revise
    authorities, records, _ = reference()
    master = revise(create(authorities), **records)
    args, _, _ = setup(tmp_path)
    inputs = prepare(*args, today=date(2026, 10, 5), target_basis='published_stock_only_v1',
                     identity_basis='security_master_v1', security_master=master)
    view = projection(inputs)
    view['companies'] = {'company:cedar': next(iter(view['companies'].values()))}
    packet = seal(dict(schema_version=1, kind='native_composition_projection', inputs=inputs,
        projection=view, engine_id='a' * 64, recommendation_eligible=False))
    report = render(packet)
    assert 'Security master:' in report and master['content_sha256'] in report
    assert 'Identity exceptions: 0' in report
    changed = deepcopy(packet)
    changed['inputs']['identity_resolution']['master_id'] = 'f' * 64
    changed['inputs']['identity_resolution'] = seal(changed['inputs']['identity_resolution'])
    changed['inputs'] = seal(changed['inputs'])
    with pytest.raises(ValueError, match='Changed security-master resolution'):
        render(seal(changed))


def test_transport_binds_paper_policy_and_report_has_blocked_status(tmp_path):
    args, inputs, _ = setup(tmp_path)
    binary = tmp_path / 'invented-binary'
    binary.write_bytes(b'Invented executable identity')
    policy = dict(candidate_symbols=['VT'], step_usd='10', max_transfer_usd='100',
        max_one_way_turnover='0.1', min_squared_drift_improvement='0', evaluation_limit=100,
        invented_zero_tax_zero_costs=False)
    output = dict(schema_version=1, before=projection(inputs), after=None, recommendation_eligible=False, status='blocked',
        reasons=['Unsupported taxes/costs'], model='invented_marked_equity_grid_zero_friction_v1',
        candidates_evaluated=0, objective_before='0', objective_after=None, transfer=None)
    with patch('tools.trades.composition.subprocess.run', return_value=SimpleNamespace(returncode=0, stdout=json.dumps(output))):
        a = paper(*args, policy, binary=binary, today=date(2026, 10, 5), identity_basis='provider_and_estimated_v1')
        b = paper(*args, dict(policy, step_usd='20'), binary=binary, today=date(2026, 10, 5), identity_basis='provider_and_estimated_v1')
    assert a['inputs']['request_id'] != b['inputs']['request_id']
    assert 'Paper status: **blocked**' in render(a)
    assert 'Unsupported taxes/costs' in render(a)
    assert a['recommendation_eligible'] is False
    wrong = dict(output, after=dict(output['before'], target_basis='published_fund'))
    with patch('tools.trades.composition.subprocess.run', return_value=SimpleNamespace(returncode=0, stdout=json.dumps(wrong))):
        with pytest.raises(ValueError, match='incompatible'):
            paper(*args, policy, binary=binary, today=date(2026, 10, 5), identity_basis='provider_and_estimated_v1')
    with pytest.raises(ValueError, match='refresh check'):
        paper(*args, policy, binary=binary, today=date(2026, 10, 20), identity_basis='provider_and_estimated_v1')


def test_transport_rejects_wrong_native_policy_or_changed_binary(tmp_path):
    args, inputs, packet = setup(tmp_path)
    binary = tmp_path / 'invented-binary'
    binary.write_bytes(b'original')
    wrong = dict(packet['projection'], target_basis='published_fund')
    with patch('tools.trades.composition.subprocess.run', return_value=SimpleNamespace(returncode=0, stdout=json.dumps(wrong))):
        with pytest.raises(ValueError, match='incompatible'):
            project(*args, binary=binary, today=date(2026, 10, 5), target_basis='published_stock_only_v1', identity_basis='provider_and_estimated_v1')
    def changed(*_args, **_kwargs):
        binary.write_bytes(b'changed')
        return SimpleNamespace(returncode=0, stdout=json.dumps(projection(inputs)))
    with patch('tools.trades.composition.subprocess.run', side_effect=changed):
        with pytest.raises(ValueError, match='executable changed'):
            project(*args, binary=binary, today=date(2026, 10, 5), target_basis='published_stock_only_v1', identity_basis='provider_and_estimated_v1')
