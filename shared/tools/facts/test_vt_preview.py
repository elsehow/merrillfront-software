"""Presentation exports must preserve the native gate and original inputs."""
import hashlib
import json

import pytest

from tools.facts.vt_preview import FILES, view_data


def save(source, name, data):
    (source / name).write_text(json.dumps(data))


def seal(source):
    save(source, 'manifest.json', dict(evaluated_on='2026-10-28', revision='invented',
         files={name: hashlib.sha256((source / name).read_bytes()).hexdigest() for name in FILES}))


@pytest.fixture
def packet_dir(tmp_path):
    holdings = [dict(symbol='DEMO', asset_class='Equity', value_usd='100')]
    allocation = dict(equity='1', bond='0', cash='0', reit='0')
    save(tmp_path, 'invented-portfolio.json', dict(holdings=holdings, allocation=allocation,
         fixture_provenance=dict(description='Invented unit-test position')))
    save(tmp_path, 'bundle.json', dict(snapshots={}))
    save(tmp_path, 'direct-identity-review.json', dict(direct_rows=[], securities=[]))
    projection = dict(target_fund='VT', target_basis='published_stock_only_v1',
                      companies={'invented': dict(actual_usd='0', target_usd='100', drift_usd='-100')})
    for filename, basis in [('fixture-identifiers-only.json', 'identifiers_only_v1'),
                            ('fixture-estimates.json', 'provider_and_estimated_v1')]:
        save(tmp_path, filename, dict(kind='native_composition_projection',
             inputs=dict(identity_basis=basis, request=dict(holdings=holdings, allocation=allocation)),
             projection=projection, recommendation_eligible=False, content_sha256='test-only'))
    save(tmp_path, 'blocked-paper.json', dict(kind='native_composition_paper',
         recommendation_eligible=False, content_sha256='test-only',
         result=dict(status='blocked', after=None, after_holdings=None, transfer=None,
                     candidates_evaluated=0, recommendation_eligible=False,
                     before=projection, reasons=['Incomplete coverage'])))
    seal(tmp_path)
    return tmp_path


def test_preserves_native_numbers_and_blocked_state(packet_dir):
    view = view_data(packet_dir)
    assert view['holdings'][0]['value_usd'] == '100'
    assert view['views']['identifiers']['projection']['companies']['invented']['drift_usd'] == '-100'
    assert view['proposal']['status'] == 'blocked'
    assert view['proposal']['after'] is None
    assert view['proposal']['reasons'] == ['Incomplete coverage']


def test_detects_changed_source_bytes(packet_dir):
    with (packet_dir / 'fixture-estimates.json').open('a') as handle:
        handle.write(' ')
    with pytest.raises(ValueError, match='checksum mismatch'):
        view_data(packet_dir)


@pytest.mark.parametrize('change', ['holdings', 'allocation', 'basis', 'eligible'])
def test_rejects_mixed_diagnostics(packet_dir, change):
    path = packet_dir / 'fixture-estimates.json'
    packet = json.loads(path.read_text())
    if change in ('holdings', 'allocation'):
        packet['inputs']['request'][change] = []
    elif change == 'basis':
        packet['inputs']['identity_basis'] = 'identifiers_only_v1'
    else:
        packet['recommendation_eligible'] = True
    save(packet_dir, path.name, packet)
    seal(packet_dir)
    with pytest.raises(ValueError, match='Inconsistent'):
        view_data(packet_dir)


@pytest.mark.parametrize('key,value', [('status', 'success'), ('after', {}),
                                     ('after_holdings', []), ('transfer', {}),
                                     ('candidates_evaluated', 1), ('before', {})])
def test_cannot_present_a_different_proposal_as_blocked(packet_dir, key, value):
    path = packet_dir / 'blocked-paper.json'
    packet = json.loads(path.read_text())
    packet['result'][key] = value
    save(packet_dir, path.name, packet)
    seal(packet_dir)
    with pytest.raises(ValueError, match='blocked proposal'):
        view_data(packet_dir)
