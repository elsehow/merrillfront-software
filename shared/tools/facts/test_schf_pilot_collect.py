"""Bounded collection, integrity and offline reuse with invented responses."""
import json

import pytest

from tools.facts.schf_pilot_collect import collect


def plan(n=11):
    return dict(kind='schf_public_identifier_pilot_plan', queries=[
        dict(request=dict(idType='ID_SEDOL', idValue=f'{i:07d}')) for i in range(n)])


@pytest.mark.parametrize('kind',['schf_public_identifier_pilot_plan','public_security_identifier_plan'])
def test_collector_batches_then_replays_without_network(tmp_path,kind):
    requests, waits = [], []
    def transport(body):
        requests.append(json.loads(body))
        return 200, {}, json.dumps([{'warning': 'Invented no match'} for _ in requests[-1]]).encode()
    query_plan=dict(plan(),kind=kind)
    first = collect(tmp_path, query_plan, transport=transport, wait=waits.append, emit=lambda _: None)
    assert [len(batch) for batch in requests] == [10, 1]
    assert first['new_jobs'] == 11 and waits
    def forbidden(_):
        pytest.fail('A complete cached replay must send no requests')
    second = collect(tmp_path, query_plan, transport=forbidden, wait=waits.append, emit=lambda _: None)
    assert second['new_jobs'] == 0 and second['cached_jobs'] == 11 and second['new_captures'] == 0


def test_rate_limit_failure_stops_after_bounded_attempts(tmp_path):
    calls, waits = [], []
    def transport(body):
        calls.append(body)
        return 429, {'Retry-After': '120'}, b'[]'
    with pytest.raises(ValueError, match='three failed attempts'):
        collect(tmp_path, plan(1), transport=transport, wait=waits.append, emit=lambda _: None)
    assert len(calls) == 3 and max(waits) <= 30 and sum(waits) > 200
    assert len(list((tmp_path / 'captures').glob('*.receipt.json'))) == 3


def test_no_arbitrary_fields_or_endpoints_leave_process(tmp_path):
    bad = plan(1)
    bad['queries'][0]['request']['portfolio_usd'] = '1000'
    with pytest.raises(ValueError, match='Only public security'):
        collect(tmp_path, bad, transport=lambda _: pytest.fail('must not send'), emit=lambda _: None)
