"""Invented exact-identifier responses; never query a live reference service."""
from copy import deepcopy
from datetime import datetime, timezone, timedelta
import json

import pytest

from tools.demo.security_identity import DAY, mapping_response, reference
from tools.facts.security_master import Resolver, create, revise
from tools.facts.security_master_openfigi import fetch, import_response, plan, update


@pytest.fixture
def registry():
    authorities, records, _ = reference()
    return revise(create(authorities), **records)


def ingest(master, batch, raw, **kwargs):
    return import_response(master, batch, raw, observed_on=DAY, valid_until='2026-11-28',
                           authority='invented_openfigi', **kwargs)


def test_exact_mapping_is_cached_and_never_backdated(registry):
    batch = plan(registry, evaluated_on=DAY)[0]
    assert all(job['request']['idType'] == 'ID_CUSIP' for job in batch['jobs'])
    master, receipt = ingest(registry, batch, mapping_response(batch))
    assert receipt['exceptions'] == []
    resolver = Resolver(master, as_of=DAY, evaluated_on=DAY)
    result = resolver.resolve('schwab', dict(figi='BBG000000001'))
    assert result['company_id'] == 'company:cedar'
    assert plan(master, evaluated_on=DAY) == []
    assert plan(master, evaluated_on=DAY, refresh=True)
    assert plan(master, evaluated_on='2026-11-28')
    historical = Resolver(master, as_of='2026-10-27', evaluated_on=DAY)
    assert historical.resolve('schwab', dict(figi='BBG000000001'))['status'] == 'unresolved'
    assert all(claim['kind'] != 'security_company' for key, claim in master['assertions'].items()
               if key not in registry['assertions'])


def test_multiple_batches_bind_original_and_recheck_current_master(registry):
    batches = plan(registry, evaluated_on=DAY, batch_size=1)
    first, _ = ingest(registry, batches[0], mapping_response(batches[0]))
    with pytest.raises(ValueError, match='mismatched'):
        ingest(first, batches[1], mapping_response(batches[1]))
    second, _ = ingest(first, batches[1], mapping_response(batches[1]), batch_master=registry)
    assert plan(second, evaluated_on=DAY) == []
    assert ingest(second, batches[1], mapping_response(batches[1]), batch_master=registry)[0] == second


@pytest.mark.parametrize('mutation,reason', [
    ('warning', 'provider_error_warning_or_no_results'),
    ('empty', 'provider_error_warning_or_no_results'),
    ('classes', 'multiple_share_classes'),
    ('instrument', 'unsupported_or_malformed_security_result'),
    ('malformed', 'unsupported_or_malformed_security_result'),
])
def test_ambiguous_or_failed_jobs_are_retained_as_exceptions(registry, mutation, reason):
    batch = plan(registry, evaluated_on=DAY)[0]
    response = json.loads(mapping_response(batch))
    if mutation == 'warning':
        response[0] = {'warning': 'No match'}
    elif mutation == 'empty':
        response[0] = {'data': []}
    elif mutation == 'classes':
        second = dict(response[0]['data'][0], shareClassFIGI='BBG000000099')
        response[0]['data'].append(second)
    elif mutation == 'instrument':
        response[0]['data'][0]['securityType2'] = 'Preferred Stock'
    else:
        response[0]['data'][0]['figi'] = ['BBG000000001']
    master, receipt = ingest(registry, batch, json.dumps(response).encode())
    assert receipt['exceptions'][0]['reason'] == reason
    assert Resolver(master, as_of=DAY, evaluated_on=DAY).resolve('schwab', dict(figi='BBG000000001'))['status'] == 'unresolved'
    assert len(plan(master, evaluated_on=DAY)[0]['jobs']) == 1


def test_cross_security_collision_blocks_both_sides_independent_of_order(registry):
    batch = plan(registry, evaluated_on=DAY)[0]
    response = json.loads(mapping_response(batch))
    response[1]['data'][0]['figi'] = response[0]['data'][0]['figi']
    master, receipt = ingest(registry, batch, json.dumps(response).encode())
    assert len(receipt['exceptions']) == 2
    assert receipt['exceptions'][0]['reason'] == 'conflicts_with_registered_security'
    result = Resolver(master, as_of=DAY, evaluated_on=DAY).resolve('schwab', dict(figi='BBG000000001'))
    assert result['company_id'] is None and result['status'] == 'unresolved'


def test_reject_misaligned_changed_or_oversized_payload(registry):
    batch = plan(registry, evaluated_on=DAY)[0]
    with pytest.raises(ValueError, match='in order'):
        ingest(registry, batch, b'[]')
    altered = deepcopy(batch); altered['jobs'][0]['security_id'] = 'security:elm'
    with pytest.raises(ValueError, match='Changed'):
        ingest(registry, altered, mapping_response(batch))
    with pytest.raises(ValueError, match='bounded size'):
        ingest(registry, batch, b' ' * (8 * 1024 * 1024 + 1))
    with pytest.raises(ValueError, match='10 exact'):
        plan(registry, evaluated_on=DAY, batch_size=11)


def test_bounded_transport_capture_and_import_bind_exact_bytes(registry):
    batch = plan(registry, evaluated_on=DAY)[0]
    now = datetime(2026, 10, 28, 12, tzinfo=timezone.utc)
    requests = []
    def transport(body):
        requests.append(json.loads(body))
        return 200, {}, mapping_response(batch)
    raw, capture = fetch(registry, batch, now=now, transport=transport)
    assert len(requests) == 1
    assert requests[0] == [job['request'] for job in batch['jobs']]
    assert 'security_id' not in requests[0][0]
    master, _ = ingest(registry, batch, raw, capture=capture)
    assert master != registry
    with pytest.raises(ValueError, match='mismatched reference capture'):
        ingest(registry, batch, raw + b' ', capture=capture)
    with pytest.raises(ValueError, match='cooldown'):
        fetch(registry, batch, now=now, transport=transport, prior_receipt=capture)
    assert len(requests) == 1


def test_rate_limit_failure_and_timeout_never_import_or_busy_retry(registry):
    batch = plan(registry, evaluated_on=DAY)[0]
    now = datetime(2026, 10, 28, 12, tzinfo=timezone.utc)
    raw, capture = fetch(registry, batch, now=now,
        transport=lambda _: (429, {'Retry-After': '120'}, mapping_response(batch)))
    assert datetime.fromisoformat(capture['not_before']) == now + timedelta(seconds=120)
    with pytest.raises(ValueError, match='Failed'):
        ingest(registry, batch, raw, capture=capture)
    def timeout(_):
        raise TimeoutError('invented timeout')
    raw, capture = fetch(registry, batch, now=now, transport=timeout)
    assert raw == b'' and capture['status'] is None and capture['failure'] == 'TimeoutError'
    assert datetime.fromisoformat(capture['not_before']) > now


def test_automatic_update_reuses_cache_and_failures_keep_prior_master(registry):
    now = datetime(2026, 10, 28, 12, tzinfo=timezone.utc)
    batch = plan(registry, evaluated_on=DAY)[0]
    calls = []
    def transport(body):
        calls.append(body)
        return 200, {}, mapping_response(batch)
    master, artifacts, _ = update(registry, now=now, authority='invented_openfigi', transport=transport)
    assert artifacts['status'] == 'imported' and len(calls) == 1
    reused, artifacts, raw = update(master, now=now, authority='invented_openfigi', transport=transport)
    assert reused == master and artifacts['status'] == 'cached' and raw == b'' and len(calls) == 1
    retained, artifacts, _ = update(registry, now=now, authority='invented_openfigi',
        transport=lambda _: (503, {}, b'service unavailable'))
    assert retained == registry and artifacts['status'] == 'failed'
    retained, later, _ = update(registry, now=now, authority='invented_openfigi',
        transport=transport, prior_receipt=artifacts['capture'])
    assert retained == registry and later['status'] == 'cooldown' and len(calls) == 1
    retained, malformed, _ = update(registry, now=now, authority='invented_openfigi',
        transport=lambda _: (200, {}, b'not json'))
    assert retained == registry and malformed['status'] == 'failed' and 'import_failure' in malformed


def test_no_eligible_jobs_is_not_mislabeled_as_cached(registry):
    def no_network(_):
        pytest.fail('Expired issuer/reference evidence must not be queried')
    retained, artifacts, _ = update(registry, now=datetime(2026, 12, 2, tzinfo=timezone.utc),
        authority='invented_openfigi', transport=no_network)
    assert retained == registry and artifacts['status'] == 'needs_reference_review'
    assert sorted(artifacts['securities_without_current_mapping']) == ['security:cedar', 'security:elm']
